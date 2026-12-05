module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Alpay, Paula Cerejeiras, Uwe Kähler,
   "Generalized Grassmann algebras and applications to stochastic processes", arXiv:2103.11449,
   https://arxiv.org/abs/2103.11449, DOI: https://doi.org/10.1002/mma.7781. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2103_11449.VageInequality

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytic Functional Calculus, Invertibility, and Berezin Integration on $\mathfrak{S}_{-1}$

Power bounds, analytic functional calculus, invertibility characterization, multiplication
operators, and Berezin integration for Section 3.1 (Corollaries ``, ``,
``, and invertibility) and Section 3.2 (`` through
Lemma ``) of Daniel Alpay, Paula Cerejeiras, and Uwe Kähler,
*Generalized Grassmann algebras and applications to stochastic processes*, `arXiv:2103.11449`.

## Main declarations

- `weightedPow`, `embedStepCLM_weightedPow`, `norm_weightedPow_le`: Corollary ``,
  $\|f^n\|_{\mathcal{H}_{-(p+2)}} \le C_2^{n-1} \|f\|_{\mathcal{H}_{-p}}^n$ for $n \ge 1$.
- `summable_norm_powerSeries_step`, `hasSum_powerSeries_kondratievDual_of_step`:
  Corollary `` for power series $F(\lambda) = \sum \alpha_n \lambda^n$.
- `exists_step_and_hasSum_powerSeries_kondratievDual`, `summable_powerSeries_kondratievDual`,
  `counterexample_body_red_sq_condition`: repaired Corollary `` under
  $|f_{\mathbf{0}}| < R / C_2$, together with a concrete counterexample to the squared-modulus
  condition $|f_{\mathbf{0}}|^2 < R / C_2$.
- `isUnit_iff_coeff_zero_ne_zero`, `isUnit_iff_coeff_zero_ne_zero_expBase3`:
  invertibility characterization in $\mathfrak{S}_{-1}$ ($f$ is a unit iff $f_{\mathbf{0}} \ne 0$).
- `leftMulOp`, `basisMulOp`, `basisMulAdjointOp`, `adjoint_basisMulOp`, `berezinIntegralFock`,
  `berezinIntegral`, `berezinIntegralExp`, `leftMulAdjointSeq`, `leftMulAdjointSeq_one`,
  `weightedHilbertZeroEquivFock`, `inner_leftMulOp_one_eq`, `paperInner_leftMulOp_one_eq`:
  Section 3.2 multiplication operators, Hilbert adjoints, Berezin integration, and
  Lemma ``.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2103_11449

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### Step-level powers and Corollary `` -/

/-- Step-level power $f^n \in \mathcal{H}_{-(p+2)}(\mathbf{c})$ for
$f \in \mathcal{H}_{-p}(\mathbf{c})$ and $n \in \mathbb{N}$. -/
def weightedPow {w : KondratievWeight} {p : ℕ} (f : WeightedHilbert w (-↑p)) :
    ℕ → WeightedHilbert w (-↑(p + 2))
  | 0 => WeightedHilbert.basis 0
  | 1 => WeightedHilbert.embedLe w (by omega) f
  | n + 2 => weightedMul (by omega : p < p + 2) f (weightedPow f (n + 1))

@[simp] theorem weightedPow_zero {w : KondratievWeight} {p : ℕ} (f : WeightedHilbert w (-↑p)) :
    weightedPow f 0 = WeightedHilbert.basis 0 := by rfl

@[simp] theorem weightedPow_one {w : KondratievWeight} {p : ℕ} (f : WeightedHilbert w (-↑p)) :
    weightedPow f 1 = WeightedHilbert.embedLe w (by omega) f := by rfl

@[simp] theorem weightedPow_succ_succ {w : KondratievWeight} {p : ℕ}
    (f : WeightedHilbert w (-↑p)) (n : ℕ) :
    weightedPow f (n + 2) = weightedMul (by omega : p < p + 2) f (weightedPow f (n + 1)) := by rfl

/-- Step-level powers agree with powers in the algebra $\mathfrak{S}_{-1}$ under `embedStepCLM`. -/
theorem embedStepCLM_weightedPow {w : KondratievWeight} {p : ℕ}
    (f : WeightedHilbert w (-↑p)) (n : ℕ) :
    KondratievDual.embedStepCLM (p + 2) (weightedPow f n) =
      (KondratievDual.embedStepCLM p f) ^ n := by
  induction n with
  | zero =>
    rw [weightedPow_zero, KondratievDual.embedStepCLM_basis_zero, pow_zero]
  | succ n ih =>
    cases n with
    | zero =>
      rw [weightedPow_one, KondratievDual.embedStepCLM_embedLe (by omega : p ≤ p + 2), pow_one]
    | succ k =>
      rw [weightedPow_succ_succ, KondratievDual.embedStepCLM_weightedMul, ih, ← pow_succ']

/-- Corollary ``: for $n \ge 1$ and $f \in \mathcal{H}_{-p}(\mathbf{c})$,
$\|f^n\|_{\mathcal{H}_{-(p+2)}} \le C_2^{n-1} \|f\|_{\mathcal{H}_{-p}}^n$. -/
theorem norm_weightedPow_le {w : KondratievWeight} {p : ℕ}
    (f : WeightedHilbert w (-↑p)) {n : ℕ} (hn : 1 ≤ n) :
    ‖weightedPow f n‖ ≤ vageConst w 2 ^ (n - 1) * ‖f‖ ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one, weightedPow_one]
    exact WeightedHilbert.norm_embedLe_le (by omega) f
  | succ k hk ih =>
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    rw [show m + 1 + 1 = m + 2 by omega, weightedPow_succ_succ]
    have hv := norm_weightedMul_le (by omega : p < p + 2) f (weightedPow f (m + 1))
    have hsub : p + 2 - p = 2 := by omega
    rw [hsub] at hv
    calc
      ‖weightedMul (by omega : p < p + 2) f (weightedPow f (m + 1))‖
        ≤ vageConst w 2 * ‖f‖ * ‖weightedPow f (m + 1)‖ := hv
      _ ≤ vageConst w 2 * ‖f‖ * (vageConst w 2 ^ (m + 1 - 1) * ‖f‖ ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (vageConst_nonneg w 2) (norm_nonneg f))
      _ = vageConst w 2 ^ (m + 2 - 1) * ‖f‖ ^ (m + 2) := by
          have h1 : m + 1 - 1 = m := by omega
          have h2 : m + 2 - 1 = m + 1 := by omega
          rw [h1, h2, pow_succ', pow_succ']; ring

/-! ### Analytic functional calculus (Corollaries `` and ``) -/

/-- Corollary `` (norm summability): if $F(\lambda) = \sum_{n=0}^\infty \alpha_n
\lambda^n$ converges absolutely on $\{|\lambda| < R\}$ and $\|f\|_{\mathcal{H}_{-p}} < R / C_2$,
then $\sum_{n=0}^\infty \|\alpha_n f^n\|_{\mathcal{H}_{-(p+2)}} < \infty$. -/
theorem summable_norm_powerSeries_step {w : KondratievWeight} {p : ℕ}
    {α : ℕ → ℂ} {R : ℝ} (habs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n : ℕ ↦ ‖α n * z ^ n‖))
    (f : WeightedHilbert w (-↑p)) (hf : ‖f‖ < R / vageConst w 2) :
    Summable (fun n : ℕ ↦ ‖α n • weightedPow f n‖) := by
  have hC₂_pos : 0 < vageConst w 2 := vageConst_pos w (by decide)
  have hCf_lt : vageConst w 2 * ‖f‖ < R := by
    have h := (lt_div_iff₀ hC₂_pos).mp hf
    linarith
  let z : ℂ := ((vageConst w 2 * ‖f‖ : ℝ) : ℂ)
  have hz_norm : ‖z‖ = vageConst w 2 * ‖f‖ := by
    simp only [z, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hC₂_pos.le (norm_nonneg f))]
  have hsum_z : Summable (fun n : ℕ ↦ ‖α n * z ^ n‖) := habs z (hz_norm.symm ▸ hCf_lt)
  rw [← summable_nat_add_iff 1]
  have hsum_shift : Summable (fun n : ℕ ↦ (vageConst w 2)⁻¹ * ‖α (n + 1) * z ^ (n + 1)‖) :=
    ((summable_nat_add_iff 1).mpr hsum_z).mul_left (vageConst w 2)⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_shift
  rw [norm_smul, norm_mul, norm_pow, hz_norm, mul_pow]
  have hpow := norm_weightedPow_le f (by omega : 1 ≤ n + 1)
  simp only [Nat.add_sub_cancel] at hpow
  calc
    ‖α (n + 1)‖ * ‖weightedPow f (n + 1)‖
      ≤ ‖α (n + 1)‖ * (vageConst w 2 ^ n * ‖f‖ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (vageConst w 2)⁻¹ * (‖α (n + 1)‖ * (vageConst w 2 ^ (n + 1) * ‖f‖ ^ (n + 1))) := by
        rw [pow_succ' (vageConst w 2) n]
        field_simp [hC₂_pos.ne']

/-- Corollary `` (step convergence): under $\|f\|_{\mathcal{H}_{-p}} < R / C_2$,
the series $\sum_{n=0}^\infty \alpha_n f^n$ converges in $\mathcal{H}_{-(p+2)}(\mathbf{c})$. -/
theorem summable_powerSeries_step {w : KondratievWeight} {p : ℕ}
    {α : ℕ → ℂ} {R : ℝ} (habs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n : ℕ ↦ ‖α n * z ^ n‖))
    (f : WeightedHilbert w (-↑p)) (hf : ‖f‖ < R / vageConst w 2) :
    Summable (fun n : ℕ ↦ α n • weightedPow f n) :=
  Summable.of_norm (summable_norm_powerSeries_step habs f hf)

/-- Corollary `` (image in $\mathfrak{S}_{-1}$): if $\|f\|_{\mathcal{H}_{-p}} < R / C_2$,
the power series $\sum_{n=0}^\infty \alpha_n f^n$ converges in $\mathfrak{S}_{-1}$ to the image of
its $\mathcal{H}_{-(p+2)}$-limit. -/
theorem hasSum_powerSeries_kondratievDual_of_step {w : KondratievWeight} {p : ℕ}
    {α : ℕ → ℂ} {R : ℝ} (habs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n : ℕ ↦ ‖α n * z ^ n‖))
    (f : WeightedHilbert w (-↑p)) (hf : ‖f‖ < R / vageConst w 2) :
    HasSum (fun n : ℕ ↦ α n • (KondratievDual.embedStepCLM p f) ^ n)
      (KondratievDual.embedStepCLM (p + 2) (∑' n : ℕ, α n • weightedPow f n)) := by
  have hsum := (summable_powerSeries_step habs f hf).hasSum
  have hmap := hsum.map (KondratievDual.embedStepCLM (w := w) (p + 2))
    (KondratievDual.embedStepCLM (p + 2)).continuous
  refine hmap.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, map_smul, embedStepCLM_weightedPow]

/-- Repaired Corollary ``: if $c_{\mathbf{0}} = 1$, $c_\nu > 1$ for all
$\nu \ne \mathbf{0}$, $F(\lambda) = \sum_{n=0}^\infty \alpha_n \lambda^n$ converges absolutely on
$\{|\lambda| < R\}$, and $f \in \mathfrak{S}_{-1}$ satisfies $|f_{\mathbf{0}}| < R / C_2$, then
there exists $p \in \mathbb{N}$ and $f_p \in \mathcal{H}_{-p}(\mathbf{c})$ representing $f$ with
$\|f_p\|_{\mathcal{H}_{-p}} < R / C_2$, so $F(f)$ converges in $\mathcal{H}_{-(p+2)}(\mathbf{c})$
and in $\mathfrak{S}_{-1}$. -/
theorem exists_step_and_hasSum_powerSeries_kondratievDual {w : KondratievWeight}
    (hw0 : w.val 0 = 1) (hw1 : ∀ ν : TernaryIndex ℕ, ν ≠ 0 → 1 < w.val ν)
    {α : ℕ → ℂ} {R : ℝ} (habs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n : ℕ ↦ ‖α n * z ^ n‖))
    (f : KondratievDual w) (hf0 : ‖f.coeff 0‖ < R / vageConst w 2) :
    ∃ p : ℕ, ∃ fp : WeightedHilbert w (-↑p),
      KondratievDual.embedStepCLM p fp = f ∧
      ‖fp‖ < R / vageConst w 2 ∧
      HasSum (fun n : ℕ ↦ α n • f ^ n)
        (KondratievDual.embedStepCLM (p + 2) (∑' n : ℕ, α n • weightedPow fp n)) := by
  obtain ⟨p₀, x, rfl⟩ := f.exists_embedStepCLM_eq
  have htend := tendsto_norm_embedLe hw0 hw1 p₀ x
  have hlt : ‖x.coeff 0‖ < R / vageConst w 2 := by simpa using hf0
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hlt)).exists
  let fp : WeightedHilbert w (-↑(p₀ + k)) :=
    WeightedHilbert.embedLe w (by omega : (-↑(p₀ + k) : ℤ) ≤ -↑p₀) x
  have hfp_eq : KondratievDual.embedStepCLM (p₀ + k) fp = KondratievDual.embedStepCLM p₀ x :=
    KondratievDual.embedStepCLM_embedLe (by omega : p₀ ≤ p₀ + k) x
  refine ⟨p₀ + k, fp, hfp_eq, hk, ?_⟩
  rw [← hfp_eq]
  exact hasSum_powerSeries_kondratievDual_of_step habs fp hk

/-- Repaired Corollary `` (summability in $\mathfrak{S}_{-1}$). -/
theorem summable_powerSeries_kondratievDual {w : KondratievWeight}
    (hw0 : w.val 0 = 1) (hw1 : ∀ ν : TernaryIndex ℕ, ν ≠ 0 → 1 < w.val ν)
    {α : ℕ → ℂ} {R : ℝ} (habs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n : ℕ ↦ ‖α n * z ^ n‖))
    (f : KondratievDual w) (hf0 : ‖f.coeff 0‖ < R / vageConst w 2) :
    Summable (fun n : ℕ ↦ α n • f ^ n) := by
  obtain ⟨_, _, _, _, hsum⟩ :=
    exists_step_and_hasSum_powerSeries_kondratievDual hw0 hw1 habs f hf0
  exact hsum.summable

/-- Counterexample showing that the squared-modulus condition $|f_{\mathbf{0}}|^2 < R / C_2$ in
the proof of Corollary `` does not guarantee convergence of $F(f)$ in
$\mathfrak{S}_{-1}$: for `expBase3Weight`, $R = (2 C_2)^{-1}$, $F(\lambda) =
\sum_{n=0}^\infty (\lambda / R)^n$, and $f = R \cdot 1$, the condition
$|f_{\mathbf{0}}|^2 < R / C_2$ holds yet $\sum_{n=0}^\infty \alpha_n f^n$ diverges in
$\mathfrak{S}_{-1}$. -/
theorem counterexample_body_red_sq_condition :
    let C₂ : ℝ := vageConst expBase3Weight 2
    let R : ℝ := (2 * C₂)⁻¹
    let α : ℕ → ℂ := fun n ↦ ((R⁻¹ : ℝ) : ℂ) ^ n
    let f : KondratievDual expBase3Weight := (R : ℂ) • 1
    0 < R ∧
    (∀ z : ℂ, ‖z‖ < R → Summable (fun n : ℕ ↦ ‖α n * z ^ n‖)) ∧
    ‖f.coeff 0‖ ^ 2 < R / C₂ ∧
    ¬ Summable (fun n : ℕ ↦ α n • f ^ n) := by
  intro C₂ R α f
  have hC₂_pos : 0 < C₂ := vageConst_pos expBase3Weight (by decide)
  have hR_pos : 0 < R := by positivity
  have habs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n : ℕ ↦ ‖α n * z ^ n‖) := by
    intro z hz
    have hgeom : Summable (fun n : ℕ ↦ (R⁻¹ * ‖z‖) ^ n) :=
      summable_geometric_of_lt_one (by positivity)
        (by rw [inv_mul_lt_iff₀ hR_pos, mul_one]; exact hz)
    refine hgeom.congr fun n ↦ ?_
    simp only [α, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), mul_pow]
  have hf0_norm : ‖f.coeff 0‖ = R := by
    simp only [f, KondratievDual.coeff_smul, KondratievDual.coeff_one, oneSeq_zero, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hsq_lt : ‖f.coeff 0‖ ^ 2 < R / C₂ := by
    rw [hf0_norm]
    have h1 : R ^ 2 = (4 * C₂ ^ 2)⁻¹ := by
      simp only [R]; field_simp [hC₂_pos.ne']; ring
    have h2 : R / C₂ = (2 * C₂ ^ 2)⁻¹ := by
      simp only [R]; field_simp [hC₂_pos.ne']
    rw [h1, h2]
    exact inv_strictAnti₀ (by positivity) (by nlinarith [sq_pos_of_pos hC₂_pos])
  have hnot_sum : ¬ Summable (fun n : ℕ ↦ α n • f ^ n) := by
    intro hsum
    have hcoord : Summable (fun n : ℕ ↦ KondratievDual.coeffCLM 0 (α n • f ^ n)) :=
      hsum.map (KondratievDual.coeffCLM (w := expBase3Weight) 0)
        (KondratievDual.coeffCLM 0).continuous
    have hpow : ∀ n : ℕ, (α n • f ^ n).coeff 0 = 1 := fun n ↦ by
      have hfpow : f ^ n = ((R : ℂ) ^ n) • (1 : KondratievDual expBase3Weight) := by
        dsimp only [f]
        rw [smul_pow, one_pow]
      rw [hfpow, smul_smul, KondratievDual.coeff_smul, KondratievDual.coeff_one, oneSeq_zero,
        mul_one]
      simp only [α, ← mul_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hR_pos.ne',
        Complex.ofReal_one, one_pow]
    have hconst : Summable (fun _ : ℕ ↦ (1 : ℂ)) :=
      hcoord.congr fun n ↦ by simpa [KondratievDual.coeffCLM_apply] using hpow n
    have hzero : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 0) := hconst.tendsto_atTop_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)
  exact ⟨hR_pos, habs, hsq_lt, hnot_sum⟩

/-! ### Invertibility characterization in $\mathfrak{S}_{-1}$ -/

/-- The scalar (`0`-th) coefficient of a product in $\mathfrak{S}_{-1}$ is the product of scalar
coefficients. -/
theorem KondratievDual.coeff_mul_zero {w : KondratievWeight} (f g : KondratievDual w) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [KondratievDual.coeff_mul, ternaryConv_def, TernaryIndex.leFinset_zero,
    Finset.sum_singleton, dite_eq_left (TernaryIndex.le_refl 0), TernaryIndex.subOfLe_self,
    TernaryIndex.sigma_zero_left, one_mul]

/-- Invertibility characterization in $\mathfrak{S}_{-1}$: under $c_{\mathbf{0}} = 1$ and
$c_\nu > 1$ for all $\nu \ne \mathbf{0}$, an element $f \in \mathfrak{S}_{-1}$ is a unit if and
only if its scalar coefficient $f_{\mathbf{0}}$ is nonzero. -/
theorem isUnit_iff_coeff_zero_ne_zero {w : KondratievWeight}
    (hw0 : w.val 0 = 1) (hw1 : ∀ ν : TernaryIndex ℕ, ν ≠ 0 → 1 < w.val ν)
    (f : KondratievDual w) :
    IsUnit f ↔ f.coeff 0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := congr_arg (fun x : KondratievDual w ↦ x.coeff 0) u.mul_inv
    rw [KondratievDual.coeff_mul_zero, KondratievDual.coeff_one, oneSeq_zero] at h1
    exact left_ne_zero_of_mul_eq_one h1
  · intro hf0
    let c : ℂ := (f.coeff 0)⁻¹
    let h : KondratievDual w := 1 - c • f
    have hh0 : h.coeff 0 = 0 := by
      simp [h, c, inv_mul_cancel₀ hf0]
    have hh_norm : ‖h.coeff 0‖ < 1 / vageConst w 2 := by
      rw [hh0, norm_zero]
      exact div_pos zero_lt_one (vageConst_pos w (by decide))
    have hgeom : ∀ z : ℂ, ‖z‖ < (1 : ℝ) → Summable (fun n : ℕ ↦ ‖(1 : ℂ) * z ^ n‖) := by
      intro z hz
      simpa only [one_mul, norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
    have hsum_h : Summable (fun n : ℕ ↦ h ^ n) := by
      simpa only [one_smul] using
        summable_powerSeries_kondratievDual hw0 hw1 hgeom h hh_norm
    let g : KondratievDual w := ∑' n : ℕ, h ^ n
    have hg : HasSum (fun n : ℕ ↦ h ^ n) g := hsum_h.hasSum
    have hshift : HasSum (fun n : ℕ ↦ h ^ (n + 1)) (g - 1) := by
      have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ h ^ n)).mpr hg
      simpa [Finset.sum_range_one] using h1
    have hmul_left : h * g = g - 1 := by
      have hmap := hg.map (KondratievDual.leftMulCLM h) (KondratievDual.leftMulCLM h).continuous
      rw [KondratievDual.leftMulCLM_apply] at hmap
      have hmap' : HasSum (fun n : ℕ ↦ h ^ (n + 1)) (h * g) :=
        hmap.congr_fun fun n ↦ by
          simp only [Function.comp_apply, KondratievDual.leftMulCLM_apply, pow_succ']
      exact hmap'.unique hshift
    have hmul_right : g * h = g - 1 := by
      have hmap := hg.map (KondratievDual.rightMulCLM h) (KondratievDual.rightMulCLM h).continuous
      rw [KondratievDual.rightMulCLM_apply] at hmap
      have hmap' : HasSum (fun n : ℕ ↦ h ^ (n + 1)) (g * h) :=
        hmap.congr_fun fun n ↦ by
          simp only [Function.comp_apply, KondratievDual.rightMulCLM_apply, pow_succ]
      exact hmap'.unique hshift
    have h1sub : 1 - h = c • f := by simp [h]
    have hfg : f * (c • g) = 1 := by
      calc
        f * (c • g) = (c • f) * g := by rw [smul_mul_assoc, mul_smul_comm]
        _ = (1 - h) * g := by rw [h1sub]
        _ = g - h * g := by rw [sub_mul, one_mul]
        _ = 1 := by rw [hmul_left]; abel
    have hgf : (c • g) * f = 1 := by
      calc
        (c • g) * f = g * (c • f) := by rw [smul_mul_assoc, mul_smul_comm]
        _ = g * (1 - h) := by rw [h1sub]
        _ = g - g * h := by rw [mul_sub, mul_one]
        _ = 1 := by rw [hmul_right]; abel
    exact ⟨⟨f, c • g, hfg, hgf⟩, rfl⟩

/-- Invertibility characterization on `expBase3Weight`. -/
theorem isUnit_iff_coeff_zero_ne_zero_expBase3 (f : KondratievDual expBase3Weight) :
    IsUnit f ↔ f.coeff 0 ≠ 0 :=
  isUnit_iff_coeff_zero_ne_zero expBase3Weight_zero (fun _ hν ↦ one_lt_expBase3Weight hν) f

/-! ### Section 3.2: Multiplication operators, adjoints, and Berezin integration -/

/-- Left multiplication operator $M_f(g) = fg$ on $\mathfrak{S}_{-1}$. -/
abbrev leftMulOp {w : KondratievWeight} (f : KondratievDual w) :
    KondratievDual w →L[ℂ] KondratievDual w :=
  KondratievDual.leftMulCLM f

theorem leftMulOp_apply {w : KondratievWeight} (f g : KondratievDual w) :
    leftMulOp f g = f * g :=
  KondratievDual.leftMulCLM_apply f g

theorem leftMulOp_one {w : KondratievWeight} (f : KondratievDual w) :
    leftMulOp f 1 = f := by
  rw [leftMulOp_apply, mul_one]

/-- Coordinate formula for the left basis multiplication operator $M_\nu$:
$(M_\nu g)_\gamma = \sigma(\nu, \gamma - \nu) g_{\gamma - \nu}$
when $\nu \le \gamma$, and $0$ otherwise. -/
def basisMulSeq (ν : TernaryIndex ℕ) (g : TernaryIndex ℕ → ℂ) (γ : TernaryIndex ℕ) : ℂ :=
  if h : ν.Le γ then
    TernaryIndex.sigma ν (TernaryIndex.subOfLe h) * g (TernaryIndex.subOfLe h)
  else 0

theorem basisMulSeq_def (ν : TernaryIndex ℕ) (g : TernaryIndex ℕ → ℂ) (γ : TernaryIndex ℕ) :
    basisMulSeq ν g γ =
      if h : ν.Le γ then
        TernaryIndex.sigma ν (TernaryIndex.subOfLe h) * g (TernaryIndex.subOfLe h)
      else 0 := by rfl

/-- `basisMulSeq ν g` coincides with ternary Grassmann left multiplication by `e^ν`. -/
theorem basisMulSeq_eq_ternaryConv (ν : TernaryIndex ℕ) (g : TernaryIndex ℕ → ℂ)
    (γ : TernaryIndex ℕ) :
    basisMulSeq ν g γ = ternaryConv (fun μ ↦ if μ = ν then 1 else 0) g γ := by
  rw [ternaryConv_def, basisMulSeq_def]
  by_cases hle : ν.Le γ
  · rw [dite_eq_left hle, Finset.sum_eq_single ν]
    · simp [hle]
    · intro μ _ hne
      by_cases hμ : μ.Le γ
      · rw [dite_eq_left hμ, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp
      · rw [dite_eq_right hμ]
    · intro hnot; exact (hnot (TernaryIndex.mem_leFinset_iff.mpr hle)).elim
  · rw [dite_eq_right hle]
    symm
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hne : μ ≠ ν := fun h ↦ hle (h ▸ TernaryIndex.mem_leFinset_iff.mp hμ)
    by_cases hμl : μ.Le γ
    · rw [dite_eq_left hμl, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp
    · rw [dite_eq_right hμl]

private theorem sum_norm_basisMulSeq_sq_le (ν : TernaryIndex ℕ) (g : TernaryFockSpace)
    (S : Finset (TernaryIndex ℕ)) :
    ∑ γ ∈ S, ‖basisMulSeq ν g γ‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖g‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  let sub : TernaryIndex ℕ → TernaryIndex ℕ := fun γ ↦
    if h : ν.Le γ then TernaryIndex.subOfLe h else 0
  have hinj : Set.InjOn sub (S.filter (fun γ ↦ ν.Le γ) : Set (TernaryIndex ℕ)) := by
    intro γ₁ h₁ γ₂ h₂ heq
    have hle₁ := (Finset.mem_filter.mp h₁).2
    have hle₂ := (Finset.mem_filter.mp h₂).2
    simp only [sub, hle₁, hle₂, ↓reduceDIte] at heq
    calc
      γ₁ = TernaryIndex.addOfCanAdd (TernaryIndex.canAdd_subOfLe hle₁) :=
        (TernaryIndex.addOfCanAdd_subOfLe hle₁).symm
      _ = TernaryIndex.addOfCanAdd (TernaryIndex.canAdd_subOfLe hle₂) := by ext i; simp [heq]
      _ = γ₂ := TernaryIndex.addOfCanAdd_subOfLe hle₂
  have hsum :
      ∑ γ ∈ S, ‖basisMulSeq ν g γ‖ ^ (2 : ℝ) =
        ∑ γ ∈ S.filter (fun γ ↦ ν.Le γ), ‖g (sub γ)‖ ^ (2 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [basisMulSeq_def]
    split_ifs with h
    · rw [norm_mul, TernaryIndex.norm_sigma_of_canAdd (TernaryIndex.canAdd_subOfLe h), one_mul]
      simp [sub, h]
    · simp
  rw [hsum, ← Finset.sum_image (f := fun μ ↦ ‖g μ‖ ^ (2 : ℝ)) hinj]
  simpa [h2] using lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) g _

/-- Bounded left basis multiplication operator $M_\nu : \overline{\mathcal{G}}_3^{(2)} \to
\overline{\mathcal{G}}_3^{(2)}$. -/
def basisMulOp (ν : TernaryIndex ℕ) : TernaryFockSpace →L[ℂ] TernaryFockSpace :=
  LinearMap.mkContinuous
    { toFun g := ⟨basisMulSeq ν g, memℓp_gen' (sum_norm_basisMulSeq_sq_le ν g)⟩
      map_add' g₁ g₂ := by
        ext γ
        simp only [lp.coeFn_add, Pi.add_apply, basisMulSeq_def]
        split_ifs <;> ring
      map_smul' c g := by
        ext γ
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisMulSeq_def]
        split_ifs <;> ring }
    1
    fun g ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (norm_nonneg g) (sum_norm_basisMulSeq_sq_le ν g)

@[simp] theorem basisMulOp_apply (ν : TernaryIndex ℕ) (g : TernaryFockSpace) (γ : TernaryIndex ℕ) :
    basisMulOp ν g γ = basisMulSeq ν g γ := by rfl

theorem norm_basisMulOp_le (ν : TernaryIndex ℕ) : ‖basisMulOp ν‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem basisMulOp_zero : basisMulOp 0 = ContinuousLinearMap.id ℂ TernaryFockSpace := by
  ext g γ
  simp [basisMulSeq_def, TernaryIndex.zero_le]

/-- Action of $M_\nu$ on basis vectors: $M_\nu \mathbf{e}^\mu = \sigma(\nu, \mu)
\mathbf{e}^{\nu + \mu}$ when $\nu + \mu \in \mathcal{I}$, and $0$ otherwise. -/
theorem basisMulOp_single (ν μ : TernaryIndex ℕ) :
    basisMulOp ν (lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 μ 1) =
      if h : ν.CanAdd μ then
        TernaryIndex.sigma ν μ •
          lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 (TernaryIndex.addOfCanAdd h) 1
      else 0 := by
  ext γ
  rw [basisMulOp_apply, basisMulSeq_def]
  by_cases hle : ν.Le γ <;> by_cases hcan : ν.CanAdd μ
  · rw [dite_eq_left hle, dite_eq_left hcan, lp.single_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply]
    by_cases heq : TernaryIndex.subOfLe hle = μ
    · have hγ : γ = TernaryIndex.addOfCanAdd hcan := by
        rw [← TernaryIndex.addOfCanAdd_subOfLe hle]
        ext i; simp [heq]
      rw [heq, hγ]; simp
    · have hγ : γ ≠ TernaryIndex.addOfCanAdd hcan := fun h ↦
        heq (TernaryIndex.eq_subOfLe_of_addOfCanAdd_eq hcan h.symm hle).symm
      rw [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne hγ, mul_zero, mul_zero]
  · rw [dite_eq_left hle, dite_eq_right hcan, lp.single_apply]
    have hne : TernaryIndex.subOfLe hle ≠ μ := fun h ↦
      hcan (h ▸ TernaryIndex.canAdd_subOfLe hle)
    rw [Pi.single_eq_of_ne hne, mul_zero]; rfl
  · rw [dite_eq_right hle, dite_eq_left hcan, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply]
    have hne : γ ≠ TernaryIndex.addOfCanAdd hcan := fun h ↦
      hle (h ▸ TernaryIndex.le_addOfCanAdd_left hcan)
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · rw [dite_eq_right hle, dite_eq_right hcan]; rfl

/-- Composition law $M_{\nu_1} \circ M_{\nu_2} = \sigma(\nu_1, \nu_2) M_{\nu_1 + \nu_2}$ for
addable multi-indices $\nu_1, \nu_2$. -/
theorem basisMulOp_comp_of_canAdd {ν₁ ν₂ : TernaryIndex ℕ} (h : ν₁.CanAdd ν₂) :
    (basisMulOp ν₁).comp (basisMulOp ν₂) =
      TernaryIndex.sigma ν₁ ν₂ • basisMulOp (TernaryIndex.addOfCanAdd h) := by
  ext g γ
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    lp.coeFn_smul, smul_eq_mul, basisMulOp_apply, basisMulSeq_def]
  by_cases hle12 : (TernaryIndex.addOfCanAdd h).Le γ
  · have hle1 : ν₁.Le γ :=
      TernaryIndex.le_trans (TernaryIndex.le_addOfCanAdd_left h) hle12
    have hle2 : ν₂.Le (TernaryIndex.subOfLe hle1) := by
      rw [TernaryIndex.le_iff]
      intro i
      have h12 := (TernaryIndex.le_iff _ _).mp hle12 i
      rw [TernaryIndex.addOfCanAdd_apply] at h12
      rw [TernaryIndex.subOfLe_apply]
      omega
    have hsub_eq : TernaryIndex.subOfLe hle2 = TernaryIndex.subOfLe hle12 := by
      ext i; simp only [TernaryIndex.toFinsupp_apply, TernaryIndex.subOfLe_apply,
        TernaryIndex.addOfCanAdd_apply]; omega
    simp only [hle12, hle1, hle2, ↓reduceDIte]
    have hcoc := TernaryIndex.sigma_cocycle h (TernaryIndex.canAdd_subOfLe hle12)
    obtain ⟨h₃, h₄, _, hsig⟩ := hcoc
    have h3eq : TernaryIndex.addOfCanAdd h₃ = TernaryIndex.subOfLe hle1 := by
      ext i
      have h12 := (TernaryIndex.le_iff _ _).mp hle12 i
      rw [TernaryIndex.addOfCanAdd_apply] at h12
      simp only [TernaryIndex.toFinsupp_apply, TernaryIndex.addOfCanAdd_apply,
        TernaryIndex.subOfLe_apply]
      omega
    rw [hsub_eq, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← h3eq, mul_comm (TernaryIndex.sigma ν₁ _), ← hsig]
  · simp only [hle12, ↓reduceDIte, mul_zero]
    split_ifs with hle1 hle2
    · exfalso; apply hle12
      rw [TernaryIndex.le_iff]; intro i
      have h1 := (TernaryIndex.le_iff _ _).mp hle1 i
      have h2 := (TernaryIndex.le_iff _ _).mp hle2 i
      rw [TernaryIndex.subOfLe_apply] at h2
      rw [TernaryIndex.addOfCanAdd_apply]; omega
    · simp
    · rfl

/-- Coordinate formula for the adjoint operator $M_\nu^*$:
$(M_\nu^* g)_\eta = \overline{\sigma(\nu, \eta)} g_{\nu + \eta}$ when $\nu + \eta \in \mathcal{I}$,
and $0$ otherwise. -/
def basisMulAdjointSeq (ν : TernaryIndex ℕ) (g : TernaryIndex ℕ → ℂ) (η : TernaryIndex ℕ) : ℂ :=
  if h : ν.CanAdd η then
    star (TernaryIndex.sigma ν η) * g (TernaryIndex.addOfCanAdd h)
  else 0

theorem basisMulAdjointSeq_def (ν : TernaryIndex ℕ) (g : TernaryIndex ℕ → ℂ) (η : TernaryIndex ℕ) :
    basisMulAdjointSeq ν g η =
      if h : ν.CanAdd η then
        star (TernaryIndex.sigma ν η) * g (TernaryIndex.addOfCanAdd h)
      else 0 := by rfl

private theorem sum_norm_basisMulAdjointSeq_sq_le (ν : TernaryIndex ℕ) (g : TernaryFockSpace)
    (S : Finset (TernaryIndex ℕ)) :
    ∑ η ∈ S, ‖basisMulAdjointSeq ν g η‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖g‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  let addν : TernaryIndex ℕ → TernaryIndex ℕ := fun η ↦
    if h : ν.CanAdd η then TernaryIndex.addOfCanAdd h else 0
  have hinj : Set.InjOn addν (S.filter (fun η ↦ ν.CanAdd η) : Set (TernaryIndex ℕ)) := by
    intro η₁ h₁ η₂ h₂ heq
    have hc₁ := (Finset.mem_filter.mp h₁).2
    have hc₂ := (Finset.mem_filter.mp h₂).2
    simp only [addν, hc₁, hc₂, ↓reduceDIte] at heq
    ext i
    have hi := DFunLike.congr_fun heq i
    simp only [TernaryIndex.addOfCanAdd_apply] at hi
    rw [TernaryIndex.toFinsupp_apply, TernaryIndex.toFinsupp_apply]
    omega
  have hsum :
      ∑ η ∈ S, ‖basisMulAdjointSeq ν g η‖ ^ (2 : ℝ) =
        ∑ η ∈ S.filter (fun η ↦ ν.CanAdd η), ‖g (addν η)‖ ^ (2 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [basisMulAdjointSeq_def]
    split_ifs with h
    · rw [norm_mul, norm_star, TernaryIndex.norm_sigma_of_canAdd h, one_mul]
      simp [addν, h]
    · simp
  rw [hsum, ← Finset.sum_image (f := fun μ ↦ ‖g μ‖ ^ (2 : ℝ)) hinj]
  simpa [h2] using lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) g _

/-- Bounded Hilbert adjoint $M_\nu^* : \overline{\mathcal{G}}_3^{(2)} \to
\overline{\mathcal{G}}_3^{(2)}$ of `basisMulOp ν`. -/
def basisMulAdjointOp (ν : TernaryIndex ℕ) : TernaryFockSpace →L[ℂ] TernaryFockSpace :=
  LinearMap.mkContinuous
    { toFun g := ⟨basisMulAdjointSeq ν g, memℓp_gen' (sum_norm_basisMulAdjointSeq_sq_le ν g)⟩
      map_add' g₁ g₂ := by
        ext η
        simp only [lp.coeFn_add, Pi.add_apply, basisMulAdjointSeq_def]
        split_ifs <;> ring
      map_smul' c g := by
        ext η
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          basisMulAdjointSeq_def]
        split_ifs <;> ring }
    1
    fun g ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (norm_nonneg g) (sum_norm_basisMulAdjointSeq_sq_le ν g)

@[simp] theorem basisMulAdjointOp_apply (ν : TernaryIndex ℕ) (g : TernaryFockSpace)
    (η : TernaryIndex ℕ) :
    basisMulAdjointOp ν g η = basisMulAdjointSeq ν g η := by rfl

theorem norm_basisMulAdjointOp_le (ν : TernaryIndex ℕ) : ‖basisMulAdjointOp ν‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem basisMulAdjointOp_zero :
    basisMulAdjointOp 0 = ContinuousLinearMap.id ℂ TernaryFockSpace := by
  ext g η
  simp [basisMulAdjointSeq_def]

/-- Exact Hilbert-space adjointness $\langle M_\nu^* g, h \rangle = \langle g, M_\nu h \rangle$
on `TernaryFockSpace`. -/
theorem inner_basisMulAdjointOp (ν : TernaryIndex ℕ) (g h : TernaryFockSpace) :
    ⟪basisMulAdjointOp ν g, h⟫_ℂ = ⟪g, basisMulOp ν h⟫_ℂ := by
  rw [inner_ternaryCompletionTwo_eq_tsum, inner_ternaryCompletionTwo_eq_tsum]
  let e : {η : TernaryIndex ℕ // ν.CanAdd η} ≃ {γ : TernaryIndex ℕ // ν.Le γ} :=
    { toFun := fun ⟨η, hcan⟩ ↦
        ⟨TernaryIndex.addOfCanAdd hcan, TernaryIndex.le_addOfCanAdd_left hcan⟩
      invFun := fun ⟨γ, hle⟩ ↦ ⟨TernaryIndex.subOfLe hle, TernaryIndex.canAdd_subOfLe hle⟩
      left_inv := fun ⟨η, hcan⟩ ↦ Subtype.ext <| by
        ext i; simp only [TernaryIndex.toFinsupp_apply, TernaryIndex.subOfLe_apply,
          TernaryIndex.addOfCanAdd_apply]; omega
      right_inv := fun ⟨γ, hle⟩ ↦ Subtype.ext (TernaryIndex.addOfCanAdd_subOfLe hle) }
  have h1 :
      (∑' η : TernaryIndex ℕ, star (basisMulAdjointOp ν g η) * h η) =
        ∑' x : {η : TernaryIndex ℕ // ν.CanAdd η},
          TernaryIndex.sigma ν x.1 * star (g (TernaryIndex.addOfCanAdd x.2)) * h x.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := {η | ν.CanAdd η})]
    · refine tsum_congr fun ⟨η, hcan⟩ ↦ ?_
      have hc : ν.CanAdd η := hcan
      rw [basisMulAdjointOp_apply, basisMulAdjointSeq_def, dite_eq_left hc]
      simp [mul_assoc]
    · intro η hη
      simp only [Function.mem_support, ne_eq] at hη
      by_contra hnot
      have hnc : ¬ ν.CanAdd η := hnot
      exact hη (by rw [basisMulAdjointOp_apply, basisMulAdjointSeq_def, dite_eq_right hnc]; simp)
  have h2 :
      (∑' γ : TernaryIndex ℕ, star (g γ) * basisMulOp ν h γ) =
        ∑' y : {γ : TernaryIndex ℕ // ν.Le γ},
          star (g y.1) *
            (TernaryIndex.sigma ν (TernaryIndex.subOfLe y.2) * h (TernaryIndex.subOfLe y.2)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {γ | ν.Le γ})]
    · refine tsum_congr fun ⟨γ, hle⟩ ↦ ?_
      have hl : ν.Le γ := hle
      rw [basisMulOp_apply, basisMulSeq_def, dite_eq_left hl]
    · intro γ hγ
      simp only [Function.mem_support, ne_eq] at hγ
      by_contra hnot
      have hnl : ¬ ν.Le γ := hnot
      exact hγ (by rw [basisMulOp_apply, basisMulSeq_def, dite_eq_right hnl]; simp)
  rw [h1, h2, ← e.tsum_eq]
  refine tsum_congr fun ⟨η, hcan⟩ ↦ ?_
  have hsub : TernaryIndex.subOfLe (TernaryIndex.le_addOfCanAdd_left hcan) = η := by
    ext i; simp only [TernaryIndex.toFinsupp_apply, TernaryIndex.subOfLe_apply,
      TernaryIndex.addOfCanAdd_apply]; omega
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hsub]; ring

/-- `basisMulAdjointOp ν` is the exact Mathlib Hilbert-space adjoint
`ContinuousLinearMap.adjoint (basisMulOp ν)`. -/
theorem adjoint_basisMulOp (ν : TernaryIndex ℕ) :
    ContinuousLinearMap.adjoint (basisMulOp ν) = basisMulAdjointOp ν := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g h
  exact inner_basisMulAdjointOp ν g h

/-- Adjointness for the conjugate-second $\ell^2$-inner product:
$\langle M_\nu^* g, h \rangle_2 = \langle g, M_\nu h \rangle_2$. -/
theorem paperInner_basisMulAdjointOp (ν : TernaryIndex ℕ) (g h : TernaryFockSpace) :
    ∑' η : TernaryIndex ℕ, basisMulAdjointOp ν g η * star (h η) =
      ∑' γ : TernaryIndex ℕ, g γ * star (basisMulOp ν h γ) := by
  rw [paperInner_eq_inner_swap, paperInner_eq_inner_swap, ← adjoint_basisMulOp,
    ContinuousLinearMap.adjoint_inner_right]

/-- Action of $M_\nu^*$ on basis vectors:
$M_\nu^* \mathbf{e}^\mu = \overline{\sigma(\nu, \mu - \nu)} \mathbf{e}^{\mu - \nu}$
when $\nu \le \mu$, and $0$ otherwise. -/
theorem basisMulAdjointOp_single (ν μ : TernaryIndex ℕ) :
    basisMulAdjointOp ν (lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 μ 1) =
      if h : ν.Le μ then
        star (TernaryIndex.sigma ν (TernaryIndex.subOfLe h)) •
          lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 (TernaryIndex.subOfLe h) 1
      else 0 := by
  ext η
  rw [basisMulAdjointOp_apply, basisMulAdjointSeq_def]
  by_cases hcan : ν.CanAdd η <;> by_cases hle : ν.Le μ
  · rw [dite_eq_left hcan, dite_eq_left hle, lp.single_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply]
    by_cases heq : TernaryIndex.addOfCanAdd hcan = μ
    · have hη : η = TernaryIndex.subOfLe hle :=
        TernaryIndex.eq_subOfLe_of_addOfCanAdd_eq hcan heq hle
      rw [heq, hη]; simp
    · have hη : η ≠ TernaryIndex.subOfLe hle := fun h ↦ heq (by
        rw [← TernaryIndex.addOfCanAdd_subOfLe hle]; ext i; simp [h])
      rw [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne hη, mul_zero, mul_zero]
  · rw [dite_eq_left hcan, dite_eq_right hle, lp.single_apply]
    have hne : TernaryIndex.addOfCanAdd hcan ≠ μ := fun h ↦
      hle (h ▸ TernaryIndex.le_addOfCanAdd_left hcan)
    rw [Pi.single_eq_of_ne hne, mul_zero]; rfl
  · rw [dite_eq_right hcan, dite_eq_left hle, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply]
    have hne : η ≠ TernaryIndex.subOfLe hle := fun h ↦
      hcan (h ▸ TernaryIndex.canAdd_subOfLe hle)
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · rw [dite_eq_right hcan, dite_eq_right hle]; rfl

/-- Reverse-order composition law for $M_\nu^*$:
$M_{\nu_2}^* \circ M_{\nu_1}^* = \overline{\sigma(\nu_1, \nu_2)} M_{\nu_1 + \nu_2}^*$. -/
theorem basisMulAdjointOp_comp_of_canAdd {ν₁ ν₂ : TernaryIndex ℕ} (h : ν₁.CanAdd ν₂) :
    (basisMulAdjointOp ν₂).comp (basisMulAdjointOp ν₁) =
      star (TernaryIndex.sigma ν₁ ν₂) • basisMulAdjointOp (TernaryIndex.addOfCanAdd h) := by
  rw [← adjoint_basisMulOp ν₁, ← adjoint_basisMulOp ν₂, ← adjoint_basisMulOp,
    ← ContinuousLinearMap.adjoint_comp, basisMulOp_comp_of_canAdd h, map_smulₛₗ,
    starRingEnd_apply]

/-! ### Berezin integral (`\eqref{Eq:3_BerezinInt}`) on Fock space and $\mathfrak{S}_{-1}$ -/

/-- The Berezin integral $\int d\mathbf{e}^\nu g := M_\nu^* g$ on `TernaryFockSpace`. -/
abbrev berezinIntegralFock (ν : TernaryIndex ℕ) : TernaryFockSpace →L[ℂ] TernaryFockSpace :=
  basisMulAdjointOp ν

/-- Singleton Berezin integral identity on `TernaryFockSpace`:
$\int d\mathbf{e}^\nu (c \mathbf{e}^\nu) = c \mathbf{e}^{\mathbf{0}}$ and
$\langle M_{c \mathbf{e}^\nu} 1, \mathbf{e}^\nu \rangle_2 = c$. -/
theorem berezinIntegralFock_singleton (ν : TernaryIndex ℕ) (c : ℂ) :
    berezinIntegralFock ν (c • lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 ν 1) =
      c • lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 0 1 ∧
    ∑' μ : TernaryIndex ℕ,
        (c • basisMulOp ν (lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 0 1)) μ *
          star (lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 ν 1 μ) = c := by
  constructor
  · rw [map_smul, berezinIntegralFock, basisMulAdjointOp_single,
      dite_eq_left (TernaryIndex.le_refl ν), TernaryIndex.subOfLe_self,
      TernaryIndex.sigma_zero_right, star_one, one_smul]
  · rw [basisMulOp_single, dite_eq_left (TernaryIndex.canAdd_zero_right ν),
      TernaryIndex.addOfCanAdd_zero_right, TernaryIndex.sigma_zero_right, one_smul]
    have hterm : (fun μ : TernaryIndex ℕ ↦
        (c • lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 ν 1) μ *
          star (lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 ν 1 μ)) =
        fun μ ↦ if μ = ν then c else 0 := funext fun μ ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      by_cases h : μ = ν
      · subst h; simp
      · simp [h]
    rw [hterm, tsum_ite_eq]

private theorem sum_berezinStep_sq_le {w : KondratievWeight}
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ),
      w.val ν * w.val μ = w.val (TernaryIndex.addOfCanAdd h))
    (p : ℕ) (ν : TernaryIndex ℕ) (g : WeightedHilbert w (-↑p))
    (S : Finset (TernaryIndex ℕ)) :
    ∑ η ∈ S, ‖basisMulAdjointSeq ν g.coeff η‖ ^ 2 * w.val η ^ (-(2 * (p : ℤ))) ≤
      (w.val ν ^ p * ‖g‖) ^ 2 := by
  classical
  let addν : TernaryIndex ℕ → TernaryIndex ℕ := fun η ↦
    if h : ν.CanAdd η then TernaryIndex.addOfCanAdd h else 0
  have hinj : Set.InjOn addν (S.filter (fun η ↦ ν.CanAdd η) : Set (TernaryIndex ℕ)) := by
    intro η₁ h₁ η₂ h₂ heq
    have hc₁ := (Finset.mem_filter.mp h₁).2
    have hc₂ := (Finset.mem_filter.mp h₂).2
    simp only [addν, hc₁, hc₂, ↓reduceDIte] at heq
    ext i
    have hi := DFunLike.congr_fun heq i
    simp only [TernaryIndex.addOfCanAdd_apply] at hi
    rw [TernaryIndex.toFinsupp_apply, TernaryIndex.toFinsupp_apply]
    omega
  have hweight : ∀ {η : TernaryIndex ℕ} (h : ν.CanAdd η),
      w.val η ^ (-(2 * (p : ℤ))) =
        (w.val ν ^ p) ^ 2 * w.val (TernaryIndex.addOfCanAdd h) ^ (-(2 * (p : ℤ))) := by
    intro η h
    have hm := hmul h
    rw [← hm, mul_zpow]
    have hcancel : (w.val ν ^ p) ^ 2 * w.val ν ^ (-(2 * (p : ℤ))) = 1 := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ (w.ne_zero ν)]
      have h0 : ((p * 2 : ℕ) : ℤ) + -(2 * (p : ℤ)) = 0 := by push_cast; ring
      rw [h0, zpow_zero]
    rw [← mul_assoc, hcancel, one_mul]
  have hfilt :
      ∑ η ∈ S, ‖basisMulAdjointSeq ν g.coeff η‖ ^ 2 * w.val η ^ (-(2 * (p : ℤ))) =
        (w.val ν ^ p) ^ 2 *
          ∑ η ∈ S.filter (fun η ↦ ν.CanAdd η),
            ‖g.coeff (addν η)‖ ^ 2 * w.val (addν η) ^ (-(2 * (p : ℤ))) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [basisMulAdjointSeq_def]
    split_ifs with h
    · rw [norm_mul, norm_star, TernaryIndex.norm_sigma_of_canAdd h, one_mul, hweight h]
      simp only [addν, h, ↓reduceDIte]
      ring
    · simp
  rw [hfilt, ← Finset.sum_image (f := fun μ ↦ ‖g.coeff μ‖ ^ 2 * w.val μ ^ (-(2 * (p : ℤ)))) hinj,
    mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [g.norm_sq_neg_eq_tsum]
  exact g.summable_coeff_sq_neg.sum_le_tsum _ fun μ _ ↦
    mul_nonneg (sq_nonneg _) (w.zpow_nonneg μ _)

private theorem summable_berezinStep {w : KondratievWeight}
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ),
      w.val ν * w.val μ = w.val (TernaryIndex.addOfCanAdd h))
    (p : ℕ) (ν : TernaryIndex ℕ) (g : WeightedHilbert w (-↑p)) :
    Summable (fun η : TernaryIndex ℕ ↦
      ‖basisMulAdjointSeq ν g.coeff η‖ ^ 2 * w.val η ^ (2 * (-↑p : ℤ))) := by
  have hsum : Summable (fun η : TernaryIndex ℕ ↦
      ‖basisMulAdjointSeq ν g.coeff η‖ ^ 2 * w.val η ^ (-(2 * (p : ℤ)))) :=
    summable_of_sum_le (fun η ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg η _))
      (sum_berezinStep_sq_le hmul p ν g)
  exact hsum.congr fun η ↦ by simp [mul_neg]

/-- Step-level Berezin integral $\int d\mathbf{e}^\nu : \mathcal{H}_{-p}(\mathbf{c}) \to
\mathcal{H}_{-p}(\mathbf{c})$ for a multiplicative Kondratiev weight. -/
def berezinIntegralStep (w : KondratievWeight)
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ),
      w.val ν * w.val μ = w.val (TernaryIndex.addOfCanAdd h))
    (p : ℕ) (ν : TernaryIndex ℕ) :
    WeightedHilbert w (-↑p) →L[ℂ] WeightedHilbert w (-↑p) :=
  LinearMap.mkContinuous
    { toFun g := WeightedHilbert.ofCoeff (basisMulAdjointSeq ν g.coeff)
        (summable_berezinStep hmul p ν g)
      map_add' g₁ g₂ := by
        ext η
        simp only [WeightedHilbert.coeff_ofCoeff, WeightedHilbert.coeff_add,
          basisMulAdjointSeq_def]
        split_ifs <;> ring
      map_smul' c g := by
        ext η
        simp only [RingHom.id_apply, WeightedHilbert.coeff_ofCoeff, WeightedHilbert.coeff_smul,
          basisMulAdjointSeq_def]
        split_ifs <;> ring }
    (w.val ν ^ p)
    fun g ↦ by
      let res : WeightedHilbert w (-↑p) :=
        WeightedHilbert.ofCoeff (basisMulAdjointSeq ν g.coeff) (summable_berezinStep hmul p ν g)
      change ‖res‖ ≤ w.val ν ^ p * ‖g‖
      have hsq : ‖res‖ ^ 2 ≤ (w.val ν ^ p * ‖g‖) ^ 2 := by
        rw [WeightedHilbert.norm_sq_neg_eq_tsum]
        have hcongr :
            (∑' η : TernaryIndex ℕ, ‖res.coeff η‖ ^ 2 * w.val η ^ (-(2 * (p : ℤ)))) =
            ∑' η : TernaryIndex ℕ,
              ‖basisMulAdjointSeq ν g.coeff η‖ ^ 2 * w.val η ^ (-(2 * (p : ℤ))) :=
          tsum_congr fun η ↦ by rw [WeightedHilbert.coeff_ofCoeff]
        rw [hcongr]
        exact Real.tsum_le_of_sum_le (fun η ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg η _))
          (sum_berezinStep_sq_le hmul p ν g)
      have hrhs : 0 ≤ w.val ν ^ p * ‖g‖ := mul_nonneg (pow_nonneg (w.pos ν).le p) (norm_nonneg g)
      nlinarith [norm_nonneg res]

@[simp] theorem coeff_berezinIntegralStep (w : KondratievWeight)
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ),
      w.val ν * w.val μ = w.val (TernaryIndex.addOfCanAdd h))
    (p : ℕ) (ν : TernaryIndex ℕ) (g : WeightedHilbert w (-↑p)) (η : TernaryIndex ℕ) :
    (berezinIntegralStep w hmul p ν g).coeff η = basisMulAdjointSeq ν g.coeff η :=
  WeightedHilbert.coeff_ofCoeff _ _ η

/-- Continuous Berezin integral $\int d\mathbf{e}^\nu : \mathfrak{S}_{-1} \to \mathfrak{S}_{-1}$
for any multiplicative Kondratiev weight. -/
def berezinIntegral (w : KondratievWeight)
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ),
      w.val ν * w.val μ = w.val (TernaryIndex.addOfCanAdd h))
    (ν : TernaryIndex ℕ) : KondratievDual w →L[ℂ] KondratievDual w where
  toLinearMap :=
    { toFun g := ⟨basisMulAdjointSeq ν g.coeff, by
        obtain ⟨p, y, rfl⟩ := g.exists_embedStepCLM_eq
        refine ⟨p, ?_⟩
        have hsum := (berezinIntegralStep w hmul p ν y).summable_coeff_sq_neg
        refine hsum.congr fun η ↦ ?_
        have hcoeff : (berezinIntegralStep w hmul p ν y).coeff η =
            basisMulAdjointSeq ν (KondratievDual.embedStepCLM p y).coeff η := by
          rw [coeff_berezinIntegralStep]
          have hy : y.coeff = (KondratievDual.embedStepCLM p y).coeff :=
            funext fun μ ↦ (KondratievDual.coeff_embedStepCLM p y μ).symm
          rw [hy]
        rw [hcoeff]⟩
      map_add' g₁ g₂ := KondratievDual.ext fun η ↦ by
        simp only [KondratievDual.coeff_add, basisMulAdjointSeq_def]
        split_ifs <;> ring
      map_smul' c g := KondratievDual.ext fun η ↦ by
        simp only [RingHom.id_apply, KondratievDual.coeff_smul, basisMulAdjointSeq_def]
        split_ifs <;> ring }
  cont := by
    let ψ : KondratievDual w →ₗ[ℝ] KondratievDual w :=
      { toFun g := ⟨basisMulAdjointSeq ν g.coeff, by
          obtain ⟨p, y, rfl⟩ := g.exists_embedStepCLM_eq
          refine ⟨p, ?_⟩
          have hsum := (berezinIntegralStep w hmul p ν y).summable_coeff_sq_neg
          refine hsum.congr fun η ↦ ?_
          have hcoeff : (berezinIntegralStep w hmul p ν y).coeff η =
              basisMulAdjointSeq ν (KondratievDual.embedStepCLM p y).coeff η := by
            rw [coeff_berezinIntegralStep]
            have hy : y.coeff = (KondratievDual.embedStepCLM p y).coeff :=
              funext fun μ ↦ (KondratievDual.coeff_embedStepCLM p y μ).symm
            rw [hy]
          rw [hcoeff]⟩
        map_add' g₁ g₂ := KondratievDual.ext fun η ↦ by
          simp only [KondratievDual.coeff_add, basisMulAdjointSeq_def]
          split_ifs <;> ring
        map_smul' r g := KondratievDual.ext fun η ↦ by
          simp only [RingHom.id_apply, KondratievDual.coeff_smul_real, basisMulAdjointSeq_def]
          split_ifs <;> ring }
    exact KondratievDual.continuous_linearMap_of_comp ψ fun p ↦ by
      have hcomp : (⇑ψ ∘ ⇑(KondratievDual.embedStepCLM (w := w) p)) =
          ⇑((KondratievDual.embedStepCLM (w := w) p).comp (berezinIntegralStep w hmul p ν)) :=
        funext fun y ↦ KondratievDual.ext fun η ↦ by
          simp only [Function.comp_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.comp_apply, KondratievDual.coeff_embedStepCLM,
            coeff_berezinIntegralStep]
          have hy : (KondratievDual.embedStepCLM p y).coeff = y.coeff :=
            funext fun μ ↦ KondratievDual.coeff_embedStepCLM p y μ
          rw [hy]
      rw [hcomp]
      exact ((KondratievDual.embedStepCLM (w := w) p).comp
        (berezinIntegralStep w hmul p ν)).continuous

@[simp] theorem coeff_berezinIntegral (w : KondratievWeight)
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ),
      w.val ν * w.val μ = w.val (TernaryIndex.addOfCanAdd h))
    (ν : TernaryIndex ℕ) (g : KondratievDual w) (η : TernaryIndex ℕ) :
    (berezinIntegral w hmul ν g).coeff η = basisMulAdjointSeq ν g.coeff η := by rfl

/-- Berezin integral on $\mathfrak{S}_{-1}$ for the canonical base-3 exponential weight. -/
abbrev berezinIntegralExp (ν : TernaryIndex ℕ) :
    KondratievDual expBase3Weight →L[ℂ] KondratievDual expBase3Weight :=
  berezinIntegral expBase3Weight expBase3Weight_mul ν

/-- Singleton Berezin integral identity on $\mathfrak{S}_{-1}$:
$\int d\mathbf{e}^\nu (c \mathbf{e}^\nu) = c \cdot 1$. -/
theorem berezinIntegral_singleton (w : KondratievWeight)
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ),
      w.val ν * w.val μ = w.val (TernaryIndex.addOfCanAdd h))
    (ν : TernaryIndex ℕ) (c : ℂ) :
    berezinIntegral w hmul ν
      (c • KondratievDual.embedStepCLM (w := w) 0 (WeightedHilbert.basis ν)) = c • 1 := by
  ext η
  rw [coeff_berezinIntegral, basisMulAdjointSeq_def, KondratievDual.coeff_smul,
    KondratievDual.coeff_one, oneSeq_apply]
  by_cases hcan : ν.CanAdd η <;> by_cases h0 : η = 0
  · subst h0
    rw [dite_eq_left hcan, ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim,
      TernaryIndex.addOfCanAdd_zero_right, TernaryIndex.sigma_zero_right, star_one, one_mul,
      mul_one, KondratievDual.coeff_smul, KondratievDual.coeff_embedStepCLM,
      WeightedHilbert.coeff_basis_self, mul_one]
  · rw [dite_eq_left hcan, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, mul_zero,
      KondratievDual.coeff_smul, KondratievDual.coeff_embedStepCLM, WeightedHilbert.coeff_basis]
    have hne : TernaryIndex.addOfCanAdd hcan ≠ ν := fun h ↦ by
      apply h0; ext i
      have hi := DFunLike.congr_fun h i
      rw [TernaryIndex.addOfCanAdd_apply] at hi
      rw [TernaryIndex.toFinsupp_apply, TernaryIndex.toFinsupp_apply, TernaryIndex.zero_apply]
      omega
    simp [hne]
  · subst h0; exact (hcan (TernaryIndex.canAdd_zero_right ν)).elim
  · rw [dite_eq_right hcan, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, mul_zero]

/-! ### Formal adjoint $M_f^*$ and Lemma `` -/

/-- Coordinate formula for the adjoint left multiplication operator $M_f^*$ on coefficient
sequences: $(M_f^* g)_\eta = \sum_{\nu : \nu + \eta \in \mathcal{I}}
\overline{f_\nu} g_{\nu + \eta} \overline{\sigma(\nu, \eta)}$. -/
def leftMulAdjointSeq (f g : TernaryIndex ℕ → ℂ) (η : TernaryIndex ℕ) : ℂ :=
  ∑' ν : TernaryIndex ℕ,
    if h : ν.CanAdd η then
      star (f ν) * g (TernaryIndex.addOfCanAdd h) * star (TernaryIndex.sigma ν η)
    else 0

theorem leftMulAdjointSeq_def (f g : TernaryIndex ℕ → ℂ) (η : TernaryIndex ℕ) :
    leftMulAdjointSeq f g η =
      ∑' ν : TernaryIndex ℕ,
        if h : ν.CanAdd η then
          star (f ν) * g (TernaryIndex.addOfCanAdd h) * star (TernaryIndex.sigma ν η)
        else 0 := by rfl

/-- Action of $M_f^*$ on the identity element $1$:
$(M_f^* 1)_\eta = \overline{f_{\mathbf{0}}} \delta_{\eta, \mathbf{0}}$, i.e.
$M_f^* 1 = \overline{f_{\mathbf{0}}} \cdot 1$. -/
theorem leftMulAdjointSeq_one (f : TernaryIndex ℕ → ℂ) (η : TernaryIndex ℕ) :
    leftMulAdjointSeq f oneSeq η = if η = 0 then star (f 0) else 0 := by
  rw [leftMulAdjointSeq_def]
  by_cases hη : η = 0
  · subst hη
    simp only [↓reduceIte]
    rw [tsum_eq_single (0 : TernaryIndex ℕ)]
    · simp
    · intro ν hν
      by_cases hcan : ν.CanAdd 0
      · rw [dite_eq_left hcan, TernaryIndex.addOfCanAdd_zero_right, oneSeq_of_ne_zero hν]
        simp
      · rw [dite_eq_right hcan]
  · simp only [hη, ↓reduceIte]
    have hzero : (fun ν : TernaryIndex ℕ ↦
        if h : ν.CanAdd η then
          star (f ν) * oneSeq (TernaryIndex.addOfCanAdd h) * star (TernaryIndex.sigma ν η)
        else 0) = fun _ ↦ 0 := funext fun ν ↦ by
      by_cases hcan : ν.CanAdd η
      · rw [dite_eq_left hcan]
        have hne : TernaryIndex.addOfCanAdd hcan ≠ 0 := fun h ↦ by
          apply hη; ext i
          have hi := DFunLike.congr_fun h i
          rw [TernaryIndex.addOfCanAdd_apply, TernaryIndex.zero_apply] at hi
          rw [TernaryIndex.toFinsupp_apply, TernaryIndex.toFinsupp_apply, TernaryIndex.zero_apply]
          omega
        rw [oneSeq_of_ne_zero hne]; simp
      · rw [dite_eq_right hcan]
    rw [hzero, tsum_zero]

/-- Adjointness of `leftMulAdjointSeq` against basis vectors $\mathbf{e}^\eta$ on
`TernaryFockSpace`: $(M_f^* g)_\eta = \langle g, M_f \mathbf{e}^\eta \rangle_2$. -/
theorem leftMulAdjointSeq_eq_paperInner_mul_basis (f g : TernaryFockSpace) (η : TernaryIndex ℕ) :
    leftMulAdjointSeq f g η =
      ∑' μ : TernaryIndex ℕ,
        g μ * star (ternaryConv f (fun κ ↦ if κ = η then 1 else 0) μ) := by
  let e : {ν : TernaryIndex ℕ // ν.CanAdd η} ≃ {μ : TernaryIndex ℕ // η.Le μ} :=
    { toFun := fun ⟨ν, hcan⟩ ↦
        ⟨TernaryIndex.addOfCanAdd hcan, TernaryIndex.le_addOfCanAdd_right hcan⟩
      invFun := fun ⟨μ, hle⟩ ↦ ⟨TernaryIndex.subOfLe hle,
        TernaryIndex.canAdd_comm.mp (TernaryIndex.canAdd_subOfLe hle)⟩
      left_inv := fun ⟨ν, hcan⟩ ↦ Subtype.ext <| by
        ext i; simp only [TernaryIndex.toFinsupp_apply, TernaryIndex.subOfLe_apply,
          TernaryIndex.addOfCanAdd_apply]; omega
      right_inv := fun ⟨μ, hle⟩ ↦ Subtype.ext <| by
        ext i; simp only [TernaryIndex.toFinsupp_apply, TernaryIndex.addOfCanAdd_apply,
          TernaryIndex.subOfLe_apply]
        have hi := (TernaryIndex.le_iff η μ).mp hle i; omega }
  have hconv : ∀ μ : TernaryIndex ℕ,
      ternaryConv f (fun κ ↦ if κ = η then 1 else 0) μ =
        if h : η.Le μ then
          TernaryIndex.sigma (TernaryIndex.subOfLe h) η * f (TernaryIndex.subOfLe h)
        else 0 := fun μ ↦ by
    rw [ternaryConv_def]
    by_cases hle : η.Le μ
    · rw [dite_eq_left hle, Finset.sum_eq_single (TernaryIndex.subOfLe hle)]
      · have hle' := TernaryIndex.subOfLe_le hle
        rw [dite_eq_left hle', TernaryIndex.subOfLe_subOfLe]; simp
      · intro ν _ hne
        by_cases hν : ν.Le μ
        · rw [dite_eq_left hν]
          have hsub : TernaryIndex.subOfLe hν ≠ η := fun h ↦ hne (by
            have h1 := TernaryIndex.subOfLe_subOfLe hν
            rw [← h1]; congr 1)
          rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim, mul_zero]
        · rw [dite_eq_right hν]
      · intro hnot; exact (hnot (TernaryIndex.subOfLe_mem_leFinset hle)).elim
    · rw [dite_eq_right hle]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      by_cases hν : ν.Le μ
      · rw [dite_eq_left hν]
        have hsub : TernaryIndex.subOfLe hν ≠ η := fun h ↦
          hle (h ▸ TernaryIndex.subOfLe_le hν)
        rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim, mul_zero]
      · rw [dite_eq_right hν]
  have hL : leftMulAdjointSeq f g η =
      ∑' x : {ν : TernaryIndex ℕ // ν.CanAdd η},
        star (f x.1) * g (TernaryIndex.addOfCanAdd x.2) * star (TernaryIndex.sigma x.1 η) := by
    rw [leftMulAdjointSeq_def, ← tsum_subtype_eq_of_support_subset (s := {ν | ν.CanAdd η})]
    · refine tsum_congr fun ⟨ν, hcan⟩ ↦ ?_
      have hc : ν.CanAdd η := hcan
      rw [dite_eq_left hc]
    · intro ν hν
      simp only [Function.mem_support, ne_eq] at hν
      by_contra hnot
      have hnc : ¬ ν.CanAdd η := hnot
      exact hν (dite_eq_right hnc)
  have hR :
      (∑' μ : TernaryIndex ℕ, g μ * star (ternaryConv f (fun κ ↦ if κ = η then 1 else 0) μ)) =
        ∑' y : {μ : TernaryIndex ℕ // η.Le μ},
          g y.1 * star (TernaryIndex.sigma (TernaryIndex.subOfLe y.2) η *
            f (TernaryIndex.subOfLe y.2)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {μ | η.Le μ})]
    · refine tsum_congr fun ⟨μ, hle⟩ ↦ ?_
      have hl : η.Le μ := hle
      change g μ * star (ternaryConv f (fun κ ↦ if κ = η then 1 else 0) μ) = _
      rw [hconv μ, dite_eq_left hl]
    · intro μ hμ
      simp only [Function.mem_support, ne_eq] at hμ
      by_contra hnot
      have hnl : ¬ η.Le μ := hnot
      exact hμ (by rw [hconv μ, dite_eq_right hnl, star_zero, mul_zero])
  rw [hL, hR, ← e.tsum_eq]
  refine tsum_congr fun ⟨ν, hcan⟩ ↦ ?_
  have hsub : TernaryIndex.subOfLe (TernaryIndex.le_addOfCanAdd_right hcan) = ν := by
    ext i; simp only [TernaryIndex.toFinsupp_apply, TernaryIndex.subOfLe_apply,
      TernaryIndex.addOfCanAdd_apply]; omega
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hsub, star_mul']; ring

/-- Isometric linear equivalence between $\mathcal{H}_0(\mathbf{c})$ and the ternary Fock space
$\overline{\mathcal{G}}_3^{(2)}$. -/
def weightedHilbertZeroEquivFock (w : KondratievWeight) :
    WeightedHilbert w 0 ≃ₗᵢ[ℂ] TernaryFockSpace :=
  WeightedHilbert.toLpEquiv (w := w) (p := 0)

@[simp] theorem weightedHilbertZeroEquivFock_apply (w : KondratievWeight)
    (f : WeightedHilbert w 0) (ν : TernaryIndex ℕ) :
    weightedHilbertZeroEquivFock w f ν = f.coeff ν := by
  rw [weightedHilbertZeroEquivFock, WeightedHilbert.toLpEquiv_apply, f.toLp_apply ν,
    zpow_zero, Complex.ofReal_one, one_mul]

/-- Lemma `` (Mathlib inner product form): for $f, g \in \mathcal{H}_0(\mathbf{c})$,
$M_f 1 = f$ in $\mathfrak{S}_{-1}$ and
$\langle M_f 1, M_g 1 \rangle_2 = \langle f, g \rangle_2$. -/
theorem inner_leftMulOp_one_eq {w : KondratievWeight} (f g : WeightedHilbert w 0) :
    leftMulOp (KondratievDual.embedStepCLM (w := w) 0 f) 1 =
      KondratievDual.embedStepCLM (w := w) 0 f ∧
    ∑' ν : TernaryIndex ℕ,
        star ((leftMulOp (KondratievDual.embedStepCLM (w := w) 0 f) 1).coeff ν) *
          (leftMulOp (KondratievDual.embedStepCLM (w := w) 0 g) 1).coeff ν =
      ⟪f, g⟫_ℂ := by
  refine ⟨leftMulOp_one _, ?_⟩
  rw [leftMulOp_one, leftMulOp_one]
  have hinner :
      ⟪f, g⟫_ℂ = ⟪weightedHilbertZeroEquivFock w f, weightedHilbertZeroEquivFock w g⟫_ℂ :=
    (weightedHilbertZeroEquivFock w).inner_map_map f g |>.symm
  rw [hinner, inner_ternaryCompletionTwo_eq_tsum]
  refine tsum_congr fun ν ↦ ?_
  rw [KondratievDual.coeff_embedStepCLM, KondratievDual.coeff_embedStepCLM,
    weightedHilbertZeroEquivFock_apply, weightedHilbertZeroEquivFock_apply]

/-- Lemma `` (paper's conjugate-second inner product form): for
$f, g \in \mathcal{H}_0(\mathbf{c})$,
$\sum_\nu (M_f 1)_\nu \overline{(M_g 1)_\nu} = \sum_\nu f_\nu \overline{g_\nu} =
\langle g, f \rangle$. -/
theorem paperInner_leftMulOp_one_eq {w : KondratievWeight} (f g : WeightedHilbert w 0) :
    ∑' ν : TernaryIndex ℕ,
        (leftMulOp (KondratievDual.embedStepCLM (w := w) 0 f) 1).coeff ν *
          star ((leftMulOp (KondratievDual.embedStepCLM (w := w) 0 g) 1).coeff ν) =
      ∑' ν : TernaryIndex ℕ, f.coeff ν * star (g.coeff ν) ∧
    ∑' ν : TernaryIndex ℕ, f.coeff ν * star (g.coeff ν) = ⟪g, f⟫_ℂ := by
  refine ⟨by
    rw [leftMulOp_one, leftMulOp_one]
    exact tsum_congr fun ν ↦ by
      rw [KondratievDual.coeff_embedStepCLM, KondratievDual.coeff_embedStepCLM], ?_⟩
  have hinner :
      ⟪g, f⟫_ℂ = ⟪weightedHilbertZeroEquivFock w g, weightedHilbertZeroEquivFock w f⟫_ℂ :=
    (weightedHilbertZeroEquivFock w).inner_map_map g f |>.symm
  rw [hinner, ← paperInner_eq_inner_swap]
  exact tsum_congr fun ν ↦ by
    rw [weightedHilbertZeroEquivFock_apply, weightedHilbertZeroEquivFock_apply]

end
end
end Papers.arxiv_2103_11449
