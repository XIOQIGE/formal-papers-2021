module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_00853.ConjugateDetection

/-!
# Quality Measures: Per-Symbol SINR, Spectral Efficiency, and Single-User SINR

Formalization of multi-user MIMO downlink quality metrics—per-symbol and conjugate-detection SINR,
Shannon spectral efficiency, geometric-mean effective SINR, sum and minimum spectral efficiency,
and single-user SINR benchmarks—from Section 2.1.5 (`\label{sec_QM}`, lines 356–430) of Bobrov,
Chinyaev, Kuznetsov, Lu, Minenkov, Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Per-symbol and conjugate-detection SINR**:
  `Papers.arxiv_2107_00853.symbolSINR` (`_def`, `_apply`, `_nonneg`),
  `Papers.arxiv_2107_00853.conjSINR` (`_def`, `_apply`, `_nonneg`),
  `Papers.arxiv_2107_00853.symbolSINR_eq_conjSINR`,
  `Papers.arxiv_2107_00853.symbolSINR_userConjDetector_eq_conjSINR`.
- **Spectral efficiency, effective SINR, and fairness metrics**:
  `Papers.arxiv_2107_00853.shannonSE` (`_def`, `_apply`, `_nonneg`, `_strictMono`),
  `Papers.arxiv_2107_00853.userSE` (`_def`, `_apply`, `_nonneg`),
  `Papers.arxiv_2107_00853.effSINR` (`_def`, `_apply`, `_nonneg`),
  `Papers.arxiv_2107_00853.logb_effSINR`,
  `Papers.arxiv_2107_00853.conjEffSINR` (`_def`, `_apply`, `_nonneg`),
  `Papers.arxiv_2107_00853.effSINR_eq_conjEffSINR`,
  `Papers.arxiv_2107_00853.effSINR_userConjDetector_eq_conjEffSINR`,
  `Papers.arxiv_2107_00853.sumSE` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.conjSumSE` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.sumSE_eq_conjSumSE`,
  `Papers.arxiv_2107_00853.sumSE_userConjDetector_eq_conjSumSE`,
  `Papers.arxiv_2107_00853.minSE` (`_def`, `_apply`, `_le`),
  `Papers.arxiv_2107_00853.le_minSE`,
  `Papers.arxiv_2107_00853.minSE_mul_card_le_sumSE`,
  `Papers.arxiv_2107_00853.minSINR` (`_def`, `_apply`, `_le`),
  `Papers.arxiv_2107_00853.le_minSINR`.
- **Single-user SINR benchmarks**:
  `Papers.arxiv_2107_00853.suSINR` (`_def`, `_apply`, `_nonneg`),
  `Papers.arxiv_2107_00853.avSUSINR` (`_def`, `_apply`, `_nonneg`),
  `Papers.arxiv_2107_00853.singleUser_conjEffSINR_eq_suSINR`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex` (`arXiv:2107.00853v6`):
- Section 2.1.5 (`\label{sec_QM}`, lines 364–376): `symbolSINR`, `conjSINR`, and
  `symbolSINR_eq_conjSINR` (`\eqref{Symbol SINR}`, Corollary 2.5 `\label{SINR_conj}`).
- Section 2.1.5 (`\label{sec_QM}`, lines 388–416): `shannonSE`, `userSE`, `effSINR`, `logb_effSINR`,
  `conjEffSINR`, `effSINR_eq_conjEffSINR`, `sumSE`, `conjSumSE`, `sumSE_eq_conjSumSE`, `minSE`,
  and `minSINR` (`\eqref{f:sek}`, `\eqref{f:SE}`, `\eqref{f:SINReff}`, `\eqref{J_SE}`,
  `\eqref{Min SE}`).
- Section 2.1.5 (`\label{sec_QM}`, lines 421–430): `suSINR`, `avSUSINR`, and
  `singleUser_conjEffSINR_eq_suSINR` (`\eqref{SU SINR}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Per-symbol SINR and Conjugate-Detection SINR -/

section SINR

/-- Per-symbol Signal-to-Interference-and-Noise Ratio (`\eqref{Symbol SINR}`) for precoder `W`,
user channel `Hk`, receive combining vector `gl`, noise amplitude `σ`, and symbol index `l`. -/
noncomputable def symbolSINR {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {r T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (Hk : Matrix (Fin r) (Fin T) ℂ)
    (gl : Fin r → ℂ) (σ : ℝ) (l : ιL) : ℝ :=
  Complex.normSq (gl ⬝ᵥ (Hk *ᵥ fun t ↦ W t l)) /
    ((∑ i ∈ Finset.univ.erase l, Complex.normSq (gl ⬝ᵥ (Hk *ᵥ fun t ↦ W t i))) +
      σ ^ 2 * ∑ j : Fin r, Complex.normSq (gl j))

/-- Definitional equality for `symbolSINR`. -/
theorem symbolSINR_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {r T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (Hk : Matrix (Fin r) (Fin T) ℂ)
    (gl : Fin r → ℂ) (σ : ℝ) (l : ιL) :
    symbolSINR W Hk gl σ l =
      Complex.normSq (gl ⬝ᵥ (Hk *ᵥ fun t ↦ W t l)) /
        ((∑ i ∈ Finset.univ.erase l, Complex.normSq (gl ⬝ᵥ (Hk *ᵥ fun t ↦ W t i))) +
          σ ^ 2 * ∑ j : Fin r, Complex.normSq (gl j)) := rfl

/-- Evaluation of `symbolSINR`. -/
@[simp, grind =]
theorem symbolSINR_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {r T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (Hk : Matrix (Fin r) (Fin T) ℂ)
    (gl : Fin r → ℂ) (σ : ℝ) (l : ιL) :
    symbolSINR W Hk gl σ l =
      Complex.normSq (gl ⬝ᵥ (Hk *ᵥ fun t ↦ W t l)) /
        ((∑ i ∈ Finset.univ.erase l, Complex.normSq (gl ⬝ᵥ (Hk *ᵥ fun t ↦ W t i))) +
          σ ^ 2 * ∑ j : Fin r, Complex.normSq (gl j)) := rfl

/-- Per-symbol SINR is always nonnegative. -/
theorem symbolSINR_nonneg {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {r T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (Hk : Matrix (Fin r) (Fin T) ℂ)
    (gl : Fin r → ℂ) (σ : ℝ) (l : ιL) :
    0 ≤ symbolSINR W Hk gl σ l := by
  rw [symbolSINR_def]
  exact div_nonneg (Complex.normSq_nonneg _)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)))

/-- Conjugate-detection per-symbol SINR (`\eqref{SINR_conj}`) expressed in terms of the right
singular row vector `vl`, singular value `sl`, precoder `W`, and noise amplitude `σ`. -/
noncomputable def conjSINR {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (vl : Fin T → ℂ) (sl σ : ℝ) (l : ιL) : ℝ :=
  Complex.normSq (vl ⬝ᵥ fun t ↦ W t l) /
    ((∑ i ∈ Finset.univ.erase l, Complex.normSq (vl ⬝ᵥ fun t ↦ W t i)) + σ ^ 2 / sl ^ 2)

/-- Definitional equality for `conjSINR`. -/
theorem conjSINR_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (vl : Fin T → ℂ) (sl σ : ℝ) (l : ιL) :
    conjSINR W vl sl σ l =
      Complex.normSq (vl ⬝ᵥ fun t ↦ W t l) /
        ((∑ i ∈ Finset.univ.erase l, Complex.normSq (vl ⬝ᵥ fun t ↦ W t i)) +
          σ ^ 2 / sl ^ 2) := rfl

/-- Evaluation of `conjSINR`. -/
@[simp, grind =]
theorem conjSINR_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (vl : Fin T → ℂ) (sl σ : ℝ) (l : ιL) :
    conjSINR W vl sl σ l =
      Complex.normSq (vl ⬝ᵥ fun t ↦ W t l) /
        ((∑ i ∈ Finset.univ.erase l, Complex.normSq (vl ⬝ᵥ fun t ↦ W t i)) +
          σ ^ 2 / sl ^ 2) := rfl

/-- Conjugate-detection SINR is always nonnegative. -/
theorem conjSINR_nonneg {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (vl : Fin T → ℂ) (sl σ : ℝ) (l : ιL) :
    0 ≤ conjSINR W vl sl σ l := by
  rw [conjSINR_def]
  exact div_nonneg (Complex.normSq_nonneg _)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Under a left singular decomposition `Hk = Ukᴴ * diagonal sk * Vk` with `Uk * Ukᴴ = 1`,
conjugate detection `gl = (sk r₀)⁻¹ • Uk r₀` reduces `symbolSINR` to `conjSINR`. -/
theorem symbolSINR_eq_conjSINR {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {r T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Uk : Matrix (Fin r) (Fin r) ℂ) (sk : Fin r → ℝ) (Vk : Matrix (Fin r) (Fin T) ℂ)
    (hHk : Hk = Ukᴴ * Matrix.diagonal (fun i ↦ (sk i : ℂ)) * Vk)
    (hUk : Uk * Ukᴴ = 1)
    (gl : Fin r → ℂ) (vl : Fin T → ℂ) (σ : ℝ) (l : ιL) (r₀ : Fin r)
    (hsr₀ : sk r₀ ≠ 0)
    (hgl : ∀ j, gl j = (sk r₀ : ℂ)⁻¹ * Uk r₀ j)
    (hvl : ∀ t, vl t = Vk r₀ t) :
    symbolSINR W Hk gl σ l = conjSINR W vl (sk r₀) σ l := by
  let u : Fin r → ℂ := fun j ↦ Uk r₀ j
  have hrow : ∀ t : Fin T, (∑ j : Fin r, gl j * Hk j t) = vl t := by
    intro t
    have hUk_entry : ∀ b : Fin r, (∑ j : Fin r, u j * star (Uk b j)) =
        if r₀ = b then 1 else 0 := by
      intro b
      have h := congr_fun (congr_fun hUk r₀) b
      simpa [u, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    calc (∑ j : Fin r, gl j * Hk j t)
        = ∑ j : Fin r, ((sk r₀ : ℂ)⁻¹ * u j) *
            ∑ b : Fin r, (∑ a : Fin r, star (Uk a j) *
              (if a = b then (sk a : ℂ) else 0)) * Vk b t := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hgl j, hHk]
          simp only [u, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            RCLike.star_def]
      _ = ∑ j : Fin r, ((sk r₀ : ℂ)⁻¹ * u j) *
            ∑ b : Fin r, star (Uk b j) * (sk b : ℂ) * Vk b t := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single b (fun a _ ha ↦ by simp [ha])
            (fun hb ↦ absurd (Finset.mem_univ b) hb)]
          simp
      _ = ∑ j : Fin r, ∑ b : Fin r,
            (sk r₀ : ℂ)⁻¹ * ((sk b : ℂ) * Vk b t * (u j * star (Uk b j))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
      _ = (sk r₀ : ℂ)⁻¹ * ∑ b : Fin r, (sk b : ℂ) * Vk b t *
            (∑ j : Fin r, u j * star (Uk b j)) := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
      _ = (sk r₀ : ℂ)⁻¹ * ∑ b : Fin r, (sk b : ℂ) * Vk b t *
            (if r₀ = b then 1 else 0) := by
          refine congrArg ((sk r₀ : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
          rw [hUk_entry b]
      _ = (sk r₀ : ℂ)⁻¹ * ((sk r₀ : ℂ) * Vk r₀ t * 1) := by
          congr 1
          rw [Finset.sum_eq_single r₀ (fun b _ hb ↦ by simp [Ne.symm hb])
            (fun hr₀ ↦ absurd (Finset.mem_univ r₀) hr₀)]
          simp
      _ = vl t := by
          have hsr₀_c : (sk r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsr₀
          rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hsr₀_c, one_mul, hvl t]
  have hdot : ∀ i : ιL, gl ⬝ᵥ (Hk *ᵥ fun t ↦ W t i) = vl ⬝ᵥ fun t ↦ W t i := by
    intro i
    calc gl ⬝ᵥ (Hk *ᵥ fun t ↦ W t i)
        = ∑ j : Fin r, ∑ t : Fin T, gl j * Hk j t * W t i := by
          simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          ring
      _ = ∑ t : Fin T, (∑ j : Fin r, gl j * Hk j t) * W t i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul _ _ _).symm
      _ = vl ⬝ᵥ fun t ↦ W t i := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun t _ ↦ congrArg (· * W t i) (hrow t)
  have hnoise : (∑ j : Fin r, Complex.normSq (gl j)) = (sk r₀ ^ 2)⁻¹ := by
    have hUk_diag : (∑ j : Fin r, Complex.normSq (Uk r₀ j)) = 1 := by
      have h := congr_fun (congr_fun hUk r₀) r₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        RCLike.star_def, Complex.mul_conj] at h
      exact Complex.ofReal_injective (by simpa using h)
    calc (∑ j : Fin r, Complex.normSq (gl j))
        = ∑ j : Fin r, Complex.normSq ((sk r₀ : ℂ)⁻¹ * Uk r₀ j) :=
          Finset.sum_congr rfl fun j _ ↦ congrArg Complex.normSq (hgl j)
      _ = ∑ j : Fin r, (sk r₀ ^ 2)⁻¹ * Complex.normSq (Uk r₀ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.normSq_mul, ← Complex.ofReal_inv, Complex.normSq_ofReal, sq, mul_inv]
      _ = (sk r₀ ^ 2)⁻¹ * ∑ j : Fin r, Complex.normSq (Uk r₀ j) :=
          (Finset.mul_sum _ _ _).symm
      _ = (sk r₀ ^ 2)⁻¹ := by rw [hUk_diag, mul_one]
  rw [symbolSINR_def, conjSINR_def, hdot l, hnoise, ← div_eq_mul_inv (σ ^ 2) (sk r₀ ^ 2)]
  refine congrArg (fun x : ℝ ↦
    Complex.normSq (vl ⬝ᵥ fun t ↦ W t l) / (x + σ ^ 2 / sk r₀ ^ 2)) ?_
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Complex.normSq (hdot i)

/-- Under per-user reduced SVD `IsUserReducedSVD Hk Uk sk Vk` and stream truncation `Lk ≤ Rk` with
nonzero retained singular value `truncSingVals s hLR k l ≠ 0`, `userConjDetector` reduces
`symbolSINR` directly to `conjSINR` (`\eqref{SINR_conj}`). -/
theorem symbolSINR_userConjDetector_eq_conjSINR {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (σ : ℝ) (k : Fin K) (l : Fin (L k))
    (hs : truncSingVals s hLR k l ≠ 0) :
    symbolSINR W (H k) (userConjDetector (s k) (U k) (hLR k) l) σ ⟨k, l⟩ =
      conjSINR W (truncRightSing V hLR ⟨k, l⟩) (truncSingVals s hLR k l) σ ⟨k, l⟩ := by
  obtain ⟨hUk_mem, _, _, _, hHk⟩ := (isUserReducedSVD_iff (H k) (U k) (s k) (V k)).mp (hSVD k)
  exact symbolSINR_eq_conjSINR W (H k) (U k) (s k) (V k) hHk (mul_conjTranspose_eq_one hUk_mem)
    (userConjDetector (s k) (U k) (hLR k) l) (truncRightSing V hLR ⟨k, l⟩) σ ⟨k, l⟩
    (Fin.castLE (hLR k) l) hs (fun j ↦ userConjDetector_apply (s k) (U k) (hLR k) l j)
    (fun _ ↦ rfl)

end SINR

/-! ### Spectral efficiency, effective SINR, and fairness objectives -/

section SpectralEfficiency

/-- Single-stream Shannon spectral efficiency `log₂ (1 + sinr)` (`\eqref{f:sek}`). -/
noncomputable def shannonSE (sinr : ℝ) : ℝ :=
  Real.logb 2 (1 + sinr)

/-- Definitional equality for `shannonSE`. -/
theorem shannonSE_def (sinr : ℝ) : shannonSE sinr = Real.logb 2 (1 + sinr) := rfl

/-- Evaluation of `shannonSE`. -/
@[simp, grind =]
theorem shannonSE_apply (sinr : ℝ) : shannonSE sinr = Real.logb 2 (1 + sinr) := rfl

/-- Shannon spectral efficiency is nonnegative for nonnegative SINR. -/
theorem shannonSE_nonneg {sinr : ℝ} (hsinr : 0 ≤ sinr) : 0 ≤ shannonSE sinr := by
  rw [shannonSE_def]
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- Shannon spectral efficiency is strictly increasing on `{x : ℝ | 0 ≤ x}`. -/
theorem shannonSE_strictMono : StrictMonoOn shannonSE {x : ℝ | 0 ≤ x} := by
  intro x hx y hy hxy
  rw [shannonSE_def, shannonSE_def]
  exact Real.strictMonoOn_logb (by norm_num) (by simp only [Set.mem_Ioi]; linarith [hx.out])
    (by simp only [Set.mem_Ioi]; linarith [hy.out]) (by linarith)

/-- Per-user spectral efficiency `L_k * log₂ (1 + sinrEff)` (`\eqref{f:SE}`). -/
noncomputable def userSE (Lk : ℕ) (sinrEff : ℝ) : ℝ :=
  (Lk : ℝ) * shannonSE sinrEff

/-- Definitional equality for `userSE`. -/
theorem userSE_def (Lk : ℕ) (sinrEff : ℝ) :
    userSE Lk sinrEff = (Lk : ℝ) * shannonSE sinrEff := rfl

/-- Evaluation of `userSE`. -/
@[simp, grind =]
theorem userSE_apply (Lk : ℕ) (sinrEff : ℝ) :
    userSE Lk sinrEff = (Lk : ℝ) * shannonSE sinrEff := rfl

/-- Per-user spectral efficiency is nonnegative when effective SINR is nonnegative. -/
theorem userSE_nonneg (Lk : ℕ) {sinrEff : ℝ} (hsinr : 0 ≤ sinrEff) :
    0 ≤ userSE Lk sinrEff := by
  rw [userSE_def]
  exact mul_nonneg (Nat.cast_nonneg Lk) (shannonSE_nonneg hsinr)

/-- Geometric-mean effective SINR for user `k` (`\eqref{f:SINReff}`). -/
noncomputable def effSINR {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (k : Fin K)
    (Hk : Matrix (Fin (R k)) (Fin T) ℂ)
    (Gk : Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) : ℝ :=
  (∏ l : Fin (L k), symbolSINR W Hk (Gk l) σ ⟨k, l⟩) ^ ((L k : ℝ)⁻¹)

/-- Definitional equality for `effSINR`. -/
theorem effSINR_def {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (k : Fin K)
    (Hk : Matrix (Fin (R k)) (Fin T) ℂ)
    (Gk : Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    effSINR W k Hk Gk σ =
      (∏ l : Fin (L k), symbolSINR W Hk (Gk l) σ ⟨k, l⟩) ^ ((L k : ℝ)⁻¹) := rfl

/-- Evaluation of `effSINR`. -/
@[simp, grind =]
theorem effSINR_apply {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (k : Fin K)
    (Hk : Matrix (Fin (R k)) (Fin T) ℂ)
    (Gk : Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    effSINR W k Hk Gk σ =
      (∏ l : Fin (L k), symbolSINR W Hk (Gk l) σ ⟨k, l⟩) ^ ((L k : ℝ)⁻¹) := rfl

/-- Effective SINR is always nonnegative. -/
theorem effSINR_nonneg {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (k : Fin K)
    (Hk : Matrix (Fin (R k)) (Fin T) ℂ)
    (Gk : Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    0 ≤ effSINR W k Hk Gk σ := by
  rw [effSINR_def]
  exact Real.rpow_nonneg (Finset.prod_nonneg fun l _ ↦ symbolSINR_nonneg W Hk (Gk l) σ ⟨k, l⟩) _

/-- In logarithmic scale, geometric-mean effective SINR equals the arithmetic mean of per-symbol
logarithmic SINRs. -/
theorem logb_effSINR {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (k : Fin K)
    (Hk : Matrix (Fin (R k)) (Fin T) ℂ)
    (Gk : Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ b : ℝ)
    (hLk : 0 < L k)
    (hpos : ∀ l : Fin (L k), 0 < symbolSINR W Hk (Gk l) σ ⟨k, l⟩) :
    Real.logb b (effSINR W k Hk Gk σ) =
      (L k : ℝ)⁻¹ * ∑ l : Fin (L k), Real.logb b (symbolSINR W Hk (Gk l) σ ⟨k, l⟩) := by
  have hLk_ne : (L k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hLk).ne'
  rw [eq_inv_mul_iff_mul_eq₀ hLk_ne]
  have hprod_pos : 0 < ∏ l : Fin (L k), symbolSINR W Hk (Gk l) σ ⟨k, l⟩ :=
    Finset.prod_pos fun l _ ↦ hpos l
  have hne : ∀ l ∈ (Finset.univ : Finset (Fin (L k))),
      symbolSINR W Hk (Gk l) σ ⟨k, l⟩ ≠ 0 :=
    fun l _ ↦ (hpos l).ne'
  simp only [effSINR_def, Real.logb]
  rw [← mul_div_assoc, ← Real.log_rpow (Real.rpow_pos_of_pos hprod_pos _),
    ← Real.rpow_mul hprod_pos.le, inv_mul_cancel₀ hLk_ne, Real.rpow_one, Real.log_prod hne,
    Finset.sum_div]

/-- Conjugate-detection geometric-mean effective SINR for user `k`. -/
noncomputable def conjEffSINR {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ) (k : Fin K) : ℝ :=
  (∏ l : Fin (L k), conjSINR W (V ⟨k, l⟩) (s ⟨k, l⟩) σ ⟨k, l⟩) ^ ((L k : ℝ)⁻¹)

/-- Definitional equality for `conjEffSINR`. -/
theorem conjEffSINR_def {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ) (k : Fin K) :
    conjEffSINR W V s σ k =
      (∏ l : Fin (L k), conjSINR W (V ⟨k, l⟩) (s ⟨k, l⟩) σ ⟨k, l⟩) ^ ((L k : ℝ)⁻¹) := rfl

/-- Evaluation of `conjEffSINR`. -/
@[simp, grind =]
theorem conjEffSINR_apply {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ) (k : Fin K) :
    conjEffSINR W V s σ k =
      (∏ l : Fin (L k), conjSINR W (V ⟨k, l⟩) (s ⟨k, l⟩) σ ⟨k, l⟩) ^ ((L k : ℝ)⁻¹) := rfl

/-- Conjugate-detection effective SINR is always nonnegative. -/
theorem conjEffSINR_nonneg {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ) (k : Fin K) :
    0 ≤ conjEffSINR W V s σ k := by
  rw [conjEffSINR_def]
  exact Real.rpow_nonneg
    (Finset.prod_nonneg fun l _ ↦ conjSINR_nonneg W (V ⟨k, l⟩) (s ⟨k, l⟩) σ ⟨k, l⟩) _

/-- Under a per-user reduced SVD `IsUserReducedSVD Hk Uk sk Vk` with `L k ≤ R k` and nonzero
active singular values, conjugate detection equates `effSINR` with `conjEffSINR`. -/
theorem effSINR_eq_conjEffSINR {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (k : Fin K)
    (Hk : Matrix (Fin (R k)) (Fin T) ℂ)
    (Gk : Matrix (Fin (L k)) (Fin (R k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ)
    (Uk : Matrix (Fin (R k)) (Fin (R k)) ℂ) (sk : Fin (R k) → ℝ)
    (Vk : Matrix (Fin (R k)) (Fin T) ℂ)
    (hSVD : IsUserReducedSVD Hk Uk sk Vk) (hLR : L k ≤ R k)
    (hs_ne : ∀ l : Fin (L k), sk (Fin.castLE hLR l) ≠ 0)
    (hGk : ∀ (l : Fin (L k)) (r : Fin (R k)),
      Gk l r = (sk (Fin.castLE hLR l) : ℂ)⁻¹ * Uk (Fin.castLE hLR l) r)
    (hV : ∀ (l : Fin (L k)) (t : Fin T), V ⟨k, l⟩ t = Vk (Fin.castLE hLR l) t)
    (hs : ∀ l : Fin (L k), s ⟨k, l⟩ = sk (Fin.castLE hLR l)) :
    effSINR W k Hk Gk σ = conjEffSINR W V s σ k := by
  obtain ⟨hUk_mem, _, _, _, hHk⟩ := (isUserReducedSVD_iff Hk Uk sk Vk).mp hSVD
  have hUk := mul_conjTranspose_eq_one hUk_mem
  rw [effSINR_def, conjEffSINR_def]
  refine congrArg (· ^ ((L k : ℝ)⁻¹)) (Finset.prod_congr rfl fun l _ ↦ ?_)
  rw [hs l]
  exact symbolSINR_eq_conjSINR W Hk Uk sk Vk hHk hUk (Gk l) (V ⟨k, l⟩) σ ⟨k, l⟩
    (Fin.castLE hLR l) (hs_ne l) (hGk l) (hV l)

/-- Direct `userConjDetector` form of `effSINR_eq_conjEffSINR`. -/
theorem effSINR_userConjDetector_eq_conjEffSINR {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (σ : ℝ) (k : Fin K)
    (hs : ∀ l : Fin (L k), truncSingVals s hLR k l ≠ 0) :
    effSINR W k (H k) (userConjDetector (s k) (U k) (hLR k)) σ =
      conjEffSINR W (truncRightSing V hLR) (fun kl ↦ truncSingVals s hLR kl.1 kl.2) σ k :=
  effSINR_eq_conjEffSINR W k (H k) (userConjDetector (s k) (U k) (hLR k))
    (truncRightSing V hLR) (fun kl ↦ truncSingVals s hLR kl.1 kl.2) σ
    (U k) (s k) (V k) (hSVD k) (hLR k) hs
    (fun l r ↦ userConjDetector_apply (s k) (U k) (hLR k) l r)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- Sum of per-user spectral efficiencies across all `K` users (`\eqref{J_SE}`). -/
noncomputable def sumSE {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) : ℝ :=
  ∑ k : Fin K, userSE (L k) (effSINR (R := R) W k (H k) (G k) σ)

/-- Definitional equality for `sumSE`. -/
theorem sumSE_def {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    sumSE W H G σ = ∑ k : Fin K, userSE (L k) (effSINR (R := R) W k (H k) (G k) σ) := rfl

/-- Evaluation of `sumSE`. -/
@[simp, grind =]
theorem sumSE_apply {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    sumSE W H G σ = ∑ k : Fin K, userSE (L k) (effSINR (R := R) W k (H k) (G k) σ) := rfl

/-- Sum of conjugate-detection per-user spectral efficiencies across all `K` users. -/
noncomputable def conjSumSE {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ) : ℝ :=
  ∑ k : Fin K, userSE (L k) (conjEffSINR W V s σ k)

/-- Definitional equality for `conjSumSE`. -/
theorem conjSumSE_def {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ) :
    conjSumSE W V s σ = ∑ k : Fin K, userSE (L k) (conjEffSINR W V s σ k) := rfl

/-- Evaluation of `conjSumSE`. -/
@[simp, grind =]
theorem conjSumSE_apply {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ) :
    conjSumSE W V s σ = ∑ k : Fin K, userSE (L k) (conjEffSINR W V s σ k) := rfl

/-- Under per-user reduced SVDs and conjugate detection, `sumSE` equals `conjSumSE`. -/
theorem sumSE_eq_conjSumSE {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ : ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ)
    (sFull : ∀ k, Fin (R k) → ℝ)
    (VFull : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (sFull k) (VFull k))
    (hLR : ∀ k, L k ≤ R k)
    (hs_ne : ∀ k (l : Fin (L k)), sFull k (Fin.castLE (hLR k) l) ≠ 0)
    (hG : ∀ k (l : Fin (L k)) (r : Fin (R k)),
      G k l r = (sFull k (Fin.castLE (hLR k) l) : ℂ)⁻¹ * U k (Fin.castLE (hLR k) l) r)
    (hV : ∀ k (l : Fin (L k)) (t : Fin T), V ⟨k, l⟩ t = VFull k (Fin.castLE (hLR k) l) t)
    (hs : ∀ k (l : Fin (L k)), s ⟨k, l⟩ = sFull k (Fin.castLE (hLR k) l)) :
    sumSE W H G σ = conjSumSE W V s σ := by
  rw [sumSE_def, conjSumSE_def]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (userSE (L k)) ?_
  exact effSINR_eq_conjEffSINR W k (H k) (G k) V s σ (U k) (sFull k) (VFull k)
    (hSVD k) (hLR k) (hs_ne k) (hG k) (hV k) (hs k)

/-- Direct `userConjDetector` form of `sumSE_eq_conjSumSE`. -/
theorem sumSE_userConjDetector_eq_conjSumSE {K T : ℕ} {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (σ : ℝ) (hs : ∀ k (l : Fin (L k)), truncSingVals s hLR k l ≠ 0) :
    sumSE W H (fun k ↦ userConjDetector (s k) (U k) (hLR k)) σ =
      conjSumSE W (truncRightSing V hLR) (fun kl ↦ truncSingVals s hLR kl.1 kl.2) σ := by
  rw [sumSE_def, conjSumSE_def]
  exact Finset.sum_congr rfl fun k _ ↦
    congrArg (userSE (L k)) (effSINR_userConjDetector_eq_conjEffSINR W hLR hSVD σ k (hs k))

/-- Worst-user spectral efficiency `min_k SE_k` (`\eqref{Min SE}`). -/
noncomputable def minSE {K T : ℕ} [NeZero K] {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun k : Fin K ↦ userSE (L k) (effSINR (R := R) W k (H k) (G k) σ)

/-- Definitional equality for `minSE`. -/
theorem minSE_def {K T : ℕ} [NeZero K] {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    minSE W H G σ = Finset.univ.inf' Finset.univ_nonempty
      fun k : Fin K ↦ userSE (L k) (effSINR (R := R) W k (H k) (G k) σ) := rfl

/-- Evaluation of `minSE`. -/
@[simp, grind =]
theorem minSE_apply {K T : ℕ} [NeZero K] {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    minSE W H G σ = Finset.univ.inf' Finset.univ_nonempty
      fun k : Fin K ↦ userSE (L k) (effSINR (R := R) W k (H k) (G k) σ) := rfl

/-- Minimum user spectral efficiency is bounded above by every user's spectral efficiency. -/
theorem minSE_le {K T : ℕ} [NeZero K] {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) (k : Fin K) :
    minSE W H G σ ≤ userSE (L k) (effSINR (R := R) W k (H k) (G k) σ) :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Any lower bound across all users' spectral efficiencies bounds `minSE` from below. -/
theorem le_minSE {K T : ℕ} [NeZero K] {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ c : ℝ)
    (hc : ∀ k : Fin K, c ≤ userSE (L k) (effSINR (R := R) W k (H k) (G k) σ)) :
    c ≤ minSE W H G σ :=
  Finset.le_inf' _ _ fun k _ ↦ hc k

/-- `K` times the worst-user spectral efficiency is at most the sum spectral efficiency. -/
theorem minSE_mul_card_le_sumSE {K T : ℕ} [NeZero K] {R L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    minSE W H G σ * (K : ℝ) ≤ sumSE W H G σ := by
  calc minSE W H G σ * (K : ℝ)
      = ∑ _k : Fin K, minSE W H G σ := by simp [mul_comm]
    _ ≤ ∑ k : Fin K, userSE (L k) (effSINR (R := R) W k (H k) (G k) σ) :=
        Finset.sum_le_sum fun k _ ↦ minSE_le W H G σ k
    _ = sumSE W H G σ := (sumSE_def W H G σ).symm

/-- Worst-symbol SINR `min_j SINR_j` across all transmitted streams (`\eqref{Min SE}`). -/
noncomputable def minSINR {K T : ℕ} {R L : Fin K → ℕ}
    [Nonempty (Σ k : Fin K, Fin (L k))]
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun kl : Σ k : Fin K, Fin (L k) ↦ symbolSINR W (H kl.1) (G kl.1 kl.2) σ kl

/-- Definitional equality for `minSINR`. -/
theorem minSINR_def {K T : ℕ} {R L : Fin K → ℕ}
    [Nonempty (Σ k : Fin K, Fin (L k))]
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    minSINR W H G σ = Finset.univ.inf' Finset.univ_nonempty
      fun kl : Σ k : Fin K, Fin (L k) ↦ symbolSINR W (H kl.1) (G kl.1 kl.2) σ kl := rfl

/-- Evaluation of `minSINR`. -/
@[simp, grind =]
theorem minSINR_apply {K T : ℕ} {R L : Fin K → ℕ}
    [Nonempty (Σ k : Fin K, Fin (L k))]
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ) :
    minSINR W H G σ = Finset.univ.inf' Finset.univ_nonempty
      fun kl : Σ k : Fin K, Fin (L k) ↦ symbolSINR W (H kl.1) (G kl.1 kl.2) σ kl := rfl

/-- Minimum per-symbol SINR is bounded above by every stream's SINR. -/
theorem minSINR_le {K T : ℕ} {R L : Fin K → ℕ}
    [Nonempty (Σ k : Fin K, Fin (L k))]
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ : ℝ)
    (kl : Σ k : Fin K, Fin (L k)) :
    minSINR W H G σ ≤ symbolSINR W (H kl.1) (G kl.1 kl.2) σ kl :=
  Finset.inf'_le _ (Finset.mem_univ kl)

/-- Any lower bound across all streams' SINRs bounds `minSINR` from below. -/
theorem le_minSINR {K T : ℕ} {R L : Fin K → ℕ}
    [Nonempty (Σ k : Fin K, Fin (L k))]
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k, Matrix (Fin (L k)) (Fin (R k)) ℂ) (σ c : ℝ)
    (hc : ∀ kl : Σ k : Fin K, Fin (L k), c ≤ symbolSINR W (H kl.1) (G kl.1 kl.2) σ kl) :
    c ≤ minSINR W H G σ :=
  Finset.le_inf' _ _ fun kl _ ↦ hc kl

end SpectralEfficiency

/-! ### Single-User SINR and Average SU SINR -/

section SingleUserSINR

/-- Single-User SINR (`\eqref{SU SINR}`) for a user with `Lk` streams, singular values `sk`,
noise amplitude `σ`, and total power `P`. -/
noncomputable def suSINR {Lk : ℕ} (sk : Fin Lk → ℝ) (σ P : ℝ) : ℝ :=
  (P / ((Lk : ℝ) * σ ^ 2)) * (∏ l : Fin Lk, sk l ^ 2) ^ ((Lk : ℝ)⁻¹)

/-- Definitional equality for `suSINR`. -/
theorem suSINR_def {Lk : ℕ} (sk : Fin Lk → ℝ) (σ P : ℝ) :
    suSINR sk σ P = (P / ((Lk : ℝ) * σ ^ 2)) * (∏ l : Fin Lk, sk l ^ 2) ^ ((Lk : ℝ)⁻¹) := rfl

/-- Evaluation of `suSINR`. -/
@[simp, grind =]
theorem suSINR_apply {Lk : ℕ} (sk : Fin Lk → ℝ) (σ P : ℝ) :
    suSINR sk σ P = (P / ((Lk : ℝ) * σ ^ 2)) * (∏ l : Fin Lk, sk l ^ 2) ^ ((Lk : ℝ)⁻¹) := rfl

/-- Single-User SINR is nonnegative when `0 ≤ P`. -/
theorem suSINR_nonneg {Lk : ℕ} (sk : Fin Lk → ℝ) (σ P : ℝ) (hP : 0 ≤ P) :
    0 ≤ suSINR sk σ P := by
  rw [suSINR_def]
  exact mul_nonneg (div_nonneg hP (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
    (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) _)

/-- Geometric average of Single-User SINRs across `K` users (`\eqref{SU SINR}`). -/
noncomputable def avSUSINR {K : ℕ} {L : Fin K → ℕ} (s : ∀ k, Fin (L k) → ℝ) (σ P : ℝ) : ℝ :=
  (∏ k : Fin K, suSINR (s k) σ P) ^ ((K : ℝ)⁻¹)

/-- Definitional equality for `avSUSINR`. -/
theorem avSUSINR_def {K : ℕ} {L : Fin K → ℕ} (s : ∀ k, Fin (L k) → ℝ) (σ P : ℝ) :
    avSUSINR s σ P = (∏ k : Fin K, suSINR (s k) σ P) ^ ((K : ℝ)⁻¹) := rfl

/-- Evaluation of `avSUSINR`. -/
@[simp, grind =]
theorem avSUSINR_apply {K : ℕ} {L : Fin K → ℕ} (s : ∀ k, Fin (L k) → ℝ) (σ P : ℝ) :
    avSUSINR s σ P = (∏ k : Fin K, suSINR (s k) σ P) ^ ((K : ℝ)⁻¹) := rfl

/-- Average Single-User SINR is nonnegative when `0 ≤ P`. -/
theorem avSUSINR_nonneg {K : ℕ} {L : Fin K → ℕ} (s : ∀ k, Fin (L k) → ℝ) (σ P : ℝ)
    (hP : 0 ≤ P) : 0 ≤ avSUSINR s σ P := by
  rw [avSUSINR_def]
  exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ suSINR_nonneg (s k) σ P hP) _

/-- In the single-user case (`K = 1`) with row-orthonormal `V` (`V * Vᴴ = 1`) and matched-filter
precoding `W = √(P / L₀) • Vᴴ`, conjugate-detection effective SINR equals `suSINR`. -/
theorem singleUser_conjEffSINR_eq_suSINR {T : ℕ} {L : Fin 1 → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin 1, Fin (L k)) ℂ)
    (V : Matrix (Σ k : Fin 1, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k : Fin 1, Fin (L k)) → ℝ) (σ P : ℝ)
    (hV : V * Vᴴ = 1)
    (hW : W = (Real.sqrt (P / (L 0 : ℝ)) : ℂ) • Vᴴ)
    (hL0 : 0 < L 0) (hP : 0 ≤ P) (hσ : σ ≠ 0)
    (hs : ∀ kl : Σ k : Fin 1, Fin (L k), s kl ≠ 0) :
    conjEffSINR W V s σ 0 = suSINR (fun l ↦ s ⟨0, l⟩) σ P := by
  let c : ℝ := Real.sqrt (P / (L 0 : ℝ))
  have hdot : ∀ kl₁ kl₂ : Σ k : Fin 1, Fin (L k),
      (V kl₁ ⬝ᵥ fun t ↦ W t kl₂) = if kl₁ = kl₂ then (c : ℂ) else 0 := by
    intro kl₁ kl₂
    have hVV : (V * Vᴴ) kl₁ kl₂ = if kl₁ = kl₂ then 1 else 0 := by
      rw [hV, Matrix.one_apply]
    calc (V kl₁ ⬝ᵥ fun t ↦ W t kl₂)
        = ∑ t : Fin T, (c : ℂ) * (V kl₁ t * star (V kl₂ t)) := by
          simp only [dotProduct, hW, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
            RCLike.star_def, c]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          ring
      _ = (c : ℂ) * (V * Vᴴ) kl₁ kl₂ := by
          rw [← Finset.mul_sum]
          simp [Matrix.mul_apply]
      _ = if kl₁ = kl₂ then (c : ℂ) else 0 := by
          rw [hVV]
          split_ifs <;> simp
  have hL0_pos : (0 : ℝ) < (L 0 : ℝ) := Nat.cast_pos.mpr hL0
  have hterm : ∀ l : Fin (L 0),
      conjSINR W (V ⟨0, l⟩) (s ⟨0, l⟩) σ ⟨0, l⟩ =
        (P / ((L 0 : ℝ) * σ ^ 2)) * s ⟨0, l⟩ ^ 2 := by
    intro l
    have hdiag : Complex.normSq (V ⟨0, l⟩ ⬝ᵥ fun t ↦ W t ⟨0, l⟩) = P / (L 0 : ℝ) := by
      have h0 := hdot ⟨0, l⟩ ⟨0, l⟩
      simp only [↓reduceIte] at h0
      rw [h0, Complex.normSq_ofReal]
      exact Real.mul_self_sqrt (div_nonneg hP hL0_pos.le)
    have hinterf : (∑ i ∈ Finset.univ.erase ⟨0, l⟩,
        Complex.normSq (V ⟨0, l⟩ ⬝ᵥ fun t ↦ W t i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : (⟨0, l⟩ : Σ k : Fin 1, Fin (L k)) ≠ i := (Finset.mem_erase.mp hi).1.symm
      have hi0 := hdot ⟨0, l⟩ i
      simp only [hne, ↓reduceIte] at hi0
      rw [hi0, Complex.normSq_zero]
    rw [conjSINR_def, hdiag, hinterf, zero_add]
    have hsl : s ⟨0, l⟩ ≠ 0 := hs ⟨0, l⟩
    field_simp
  have hA_nonneg : 0 ≤ P / ((L 0 : ℝ) * σ ^ 2) :=
    div_nonneg hP (mul_nonneg hL0_pos.le (sq_nonneg σ))
  rw [conjEffSINR_def, suSINR_def]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    Real.mul_rpow (pow_nonneg hA_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul hA_nonneg,
    mul_inv_cancel₀ hL0_pos.ne', Real.rpow_one]

end SingleUserSINR

end Papers.arxiv_2107_00853
