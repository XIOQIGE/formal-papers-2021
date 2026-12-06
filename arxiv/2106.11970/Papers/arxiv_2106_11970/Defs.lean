module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Kong, Wei Sun, Fanhua Shang, Yuanyuan
   Liu, Hongying Liu, "Learned Interpretable Residual Extragradient ISTA for Sparse Coding",
   arXiv:2106.11970 (v1), https://arxiv.org/abs/2106.11970. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Sparse.GeneralizedMutualCoherence
public import PaperLib.Statistics.HighDimensional.SoftThresholding

/-!
# Definitions for Extragradient-Based LISTA (ELISTA)

Formal definitions of the sparse linear observation model, Lasso objective, ISTA, LISTA,
Extended Extragradient (EEG), untied extragradient LISTA, tied and layer-varying Extragradient
Based LISTA (ELISTA), the bounded $s$-sparse signal class $\mathcal{X}(B, s)$, false-positive
cardinality, and worst-case $\ell_1$ estimation error of Kong–Sun–Shang–Liu–Liu
(`arXiv:2106.11970v1`).

## Main declarations

* `Papers.arxiv_2106_11970.noisyObservation`,
  `Papers.arxiv_2106_11970.noiselessObservation`: sparse linear observation model
  $y = A x^* + \varepsilon$ and noiseless specialization $y = A x^*$.
* `Papers.arxiv_2106_11970.lassoObjective`: Lasso objective
  $P(x) = \frac{1}{2}\|y - A x\|_2^2 + \lambda \|x\|_1$.
* `Papers.arxiv_2106_11970.scalarSoftThreshold`, `Papers.arxiv_2106_11970.istaStep`,
  `Papers.arxiv_2106_11970.istaSeq`, `Papers.arxiv_2106_11970.listaStep`,
  `Papers.arxiv_2106_11970.listaSeq`: coordinatewise soft thresholding, ISTA, and LISTA.
* `Papers.arxiv_2106_11970.eegMidStep`, `Papers.arxiv_2106_11970.eegStep`,
  `Papers.arxiv_2106_11970.eegSeq`, `Papers.arxiv_2106_11970.untiedElistaMidStep`,
  `Papers.arxiv_2106_11970.untiedElistaStep`, `Papers.arxiv_2106_11970.untiedElistaSeq`,
  `Papers.arxiv_2106_11970.elistaMidStep`, `Papers.arxiv_2106_11970.elistaStep`,
  `Papers.arxiv_2106_11970.elistaSeq`, `Papers.arxiv_2106_11970.elistaMidSeq`:
  Extended Extragradient (EEG), untied extragradient LISTA, and ELISTA updates.
* `Papers.arxiv_2106_11970.l0Norm`, `Papers.arxiv_2106_11970.boundedSparseSet`,
  `Papers.arxiv_2106_11970.falsePositiveCard`, `Papers.arxiv_2106_11970.supErrorL1`:
  bounded $s$-sparse signal class $\mathcal{X}(B, s)$ (`Assumption 1`), false-positive count,
  and worst-case $\ell_1$ error.

## Source correspondence

Corresponds to `ELISTA_ICMLworkshop.tex` (`arXiv:2106.11970v1`):
* `Eq. (1)` (`ELISTA_ICMLworkshop.tex:111`): `noisyObservation`, `noiselessObservation`.
* `Eq. (2)` (`ELISTA_ICMLworkshop.tex:120`): `lassoObjective`.
* Unnumbered ISTA (`ELISTA_ICMLworkshop.tex:128`): `istaStep`, `istaSeq`.
* `Eq. (3)` (`ELISTA_ICMLworkshop.tex:148`): `listaStep`, `listaSeq`.
* `Eq. (4)` (`ELISTA_ICMLworkshop.tex:261`): `eegMidStep`, `eegStep`, `eegSeq`.
* `Eq. (5)` (`ELISTA_ICMLworkshop.tex:292`): `untiedElistaMidStep`, `untiedElistaStep`,
  `untiedElistaSeq`.
* `Eq. (6)` (`ELISTA_ICMLworkshop.tex:313`): `elistaMidStep`, `elistaStep`, `elistaSeq`,
  `elistaMidSeq`.
* `Assumption 1` (`ELISTA_ICMLworkshop.tex:376`): `l0Norm`, `boundedSparseSet`.
* `Theorem 1` & `Eq. (7)` (`ELISTA_ICMLworkshop.tex:392-406`): `falsePositiveCard`, `supErrorL1`
  (see `ThresholdSchedule.lean` for the GLISTA Definition 2 threshold-scaling schedule).
-/

public section

noncomputable section

open Matrix Optimization

namespace Papers.arxiv_2106_11970

/-! ### 1. Sparse linear observation model and Lasso objective -/

section SparseModel

variable {m n : Type*} [Fintype n]

/-- Sparse linear observation model $y = A x^* + \varepsilon$ (`Eq. (1)`). -/
@[nolint defsWithUnderscore]
def noisyObservation (A : Matrix m n ℝ) (xStar : n → ℝ) (ε : m → ℝ) : m → ℝ :=
  A.mulVec xStar + ε
/-- Definitional unfolding of `noisyObservation`. -/
lemma noisyObservation_def (A : Matrix m n ℝ) (xStar : n → ℝ) (ε : m → ℝ) :
    noisyObservation A xStar ε = A.mulVec xStar + ε := by rfl
/-- Noiseless linear observation $y = A x^*$ ($\varepsilon = 0$ in `Eq. (1)`). -/
@[nolint defsWithUnderscore]
def noiselessObservation (A : Matrix m n ℝ) (xStar : n → ℝ) : m → ℝ :=
  A.mulVec xStar
/-- Definitional unfolding of `noiselessObservation`. -/
lemma noiselessObservation_def (A : Matrix m n ℝ) (xStar : n → ℝ) :
    noiselessObservation A xStar = A.mulVec xStar := by rfl
/-- Under zero noise $\varepsilon = 0$, `noisyObservation` reduces to `noiselessObservation`. -/
@[simp, grind =]
lemma noisyObservation_zero (A : Matrix m n ℝ) (xStar : n → ℝ) :
    noisyObservation A xStar 0 = noiselessObservation A xStar := by
  simp [noisyObservation_def, noiselessObservation_def]

/-- The Lasso objective $P(x) = \frac{1}{2}\|y - A x\|_2^2 + \lambda \|x\|_1$ (`Eq. (2)`). -/
@[nolint defsWithUnderscore]
def lassoObjective [Fintype m] (A : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (y - A.mulVec x) + lam * ∑ i : n, |x i|
/-- Definitional unfolding of `lassoObjective`. -/
lemma lassoObjective_def [Fintype m] (A : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) (x : n → ℝ) :
    lassoObjective A y lam x =
      (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (y - A.mulVec x) + lam * ∑ i : n, |x i| := by rfl

/-- `lassoObjective` agrees with `Optimization.weightedLassoObj` under uniform weights `lam`. -/
lemma lassoObjective_eq_weightedLassoObj [Fintype m] (A : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ)
    (x : n → ℝ) :
    lassoObjective A y lam x = Optimization.weightedLassoObj A y (fun _ ↦ lam) x := by
  rw [lassoObjective_def, Optimization.weightedLassoObj_def, Finset.mul_sum]

/-- For `0 ≤ lam`, `lassoObjective A y lam x` is nonnegative. -/
lemma lassoObjective_nonneg [Fintype m] (A : Matrix m n ℝ) (y : m → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : n → ℝ) :
    0 ≤ lassoObjective A y lam x := by
  rw [lassoObjective_def]
  exact add_nonneg (mul_nonneg (by positivity) (PaperLib.Matrix.vecL2NormSq_nonneg _))
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

end SparseModel

/-! ### 2. Soft thresholding, ISTA, LISTA, EEG, and ELISTA iterations -/

section Algorithms

variable {m n : Type*}

/-- Coordinatewise scalar soft-thresholding operator $\mathrm{ST}(u, \theta)$ on `n → ℝ`, applying
`Real.softThreshold θ` to each coordinate. -/
@[nolint defsWithUnderscore]
def scalarSoftThreshold (θ : ℝ) (u : n → ℝ) : n → ℝ :=
  fun i ↦ Real.softThreshold θ (u i)
/-- Definitional unfolding of `scalarSoftThreshold`. -/
lemma scalarSoftThreshold_def (θ : ℝ) (u : n → ℝ) :
    scalarSoftThreshold θ u = fun i ↦ Real.softThreshold θ (u i) := by rfl
/-- Coordinatewise evaluation of `scalarSoftThreshold`. -/
@[simp, grind =]
lemma scalarSoftThreshold_apply (θ : ℝ) (u : n → ℝ) (i : n) :
    scalarSoftThreshold θ u i = Real.softThreshold θ (u i) := by rfl
/-- `scalarSoftThreshold θ` coincides with `Optimization.vecSoftThreshold (fun _ ↦ θ)`. -/
lemma scalarSoftThreshold_eq_vecSoftThreshold (θ : ℝ) (u : n → ℝ) :
    scalarSoftThreshold θ u = Optimization.vecSoftThreshold (fun _ ↦ θ) u := by rfl
/-- At threshold `0`, `scalarSoftThreshold` is the identity. -/
@[simp, grind =]
lemma scalarSoftThreshold_zero_left (u : n → ℝ) :
    scalarSoftThreshold 0 u = u :=
  funext fun i ↦ Real.softThreshold_zero_left (u i)
/-- For `0 ≤ θ`, `scalarSoftThreshold θ 0 = 0`. -/
lemma scalarSoftThreshold_zero_right_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    scalarSoftThreshold θ (0 : n → ℝ) = 0 :=
  funext fun _ ↦ Real.softThreshold_zero_right_of_nonneg hθ
/-- Deadzone characterization: for `0 ≤ θ`, `scalarSoftThreshold θ u i = 0 ↔ |u i| ≤ θ`. -/
lemma scalarSoftThreshold_apply_eq_zero_iff {θ : ℝ} (hθ : 0 ≤ θ) (u : n → ℝ) (i : n) :
    scalarSoftThreshold θ u i = 0 ↔ |u i| ≤ θ :=
  Real.softThreshold_eq_zero_iff hθ
/-- Bounded perturbation: for `0 ≤ θ`, `|scalarSoftThreshold θ u i - u i| ≤ θ`. -/
lemma abs_scalarSoftThreshold_apply_sub_le {θ : ℝ} (hθ : 0 ≤ θ) (u : n → ℝ) (i : n) :
    |scalarSoftThreshold θ u i - u i| ≤ θ :=
  Real.abs_softThreshold_sub_self_le hθ (u i)
/-- Shrinkage bound: for `0 ≤ θ`, `|scalarSoftThreshold θ u i| ≤ |u i|`. -/
lemma abs_scalarSoftThreshold_apply_le_abs {θ : ℝ} (hθ : 0 ≤ θ) (u : n → ℝ) (i : n) :
    |scalarSoftThreshold θ u i| ≤ |u i| :=
  Real.abs_softThreshold_le_abs hθ (u i)
/-- Coordinatewise $1$-Lipschitz continuity of `scalarSoftThreshold` for `0 ≤ θ`. -/
lemma abs_scalarSoftThreshold_apply_sub_apply_le {θ : ℝ} (hθ : 0 ≤ θ) (u v : n → ℝ) (i : n) :
    |scalarSoftThreshold θ u i - scalarSoftThreshold θ v i| ≤ |u i - v i| :=
  Real.abs_softThreshold_sub_softThreshold_le hθ (u i) (v i)

variable [Fintype m] [Fintype n]

/-- Single ISTA iteration $x^{t+1} = \mathrm{ST}(x^t + \frac{1}{L} A^\top(y - A x^t),
\frac{\lambda}{L})$ (`ELISTA_ICMLworkshop.tex:128`). -/
@[nolint defsWithUnderscore]
def istaStep (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x : n → ℝ) : n → ℝ :=
  scalarSoftThreshold (lam / L) (x + (1 / L) • Aᵀ.mulVec (y - A.mulVec x))
/-- Definitional unfolding of `istaStep`. -/
lemma istaStep_def (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x : n → ℝ) :
    istaStep A y L lam x =
      scalarSoftThreshold (lam / L) (x + (1 / L) • Aᵀ.mulVec (y - A.mulVec x)) := by rfl
/-- ISTA iterate sequence starting from `x₀`. -/
@[nolint defsWithUnderscore]
def istaSeq (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => istaStep A y L lam (istaSeq A y L lam x₀ t)
/-- Base step of `istaSeq`. -/
@[simp, grind =]
lemma istaSeq_zero (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x₀ : n → ℝ) :
    istaSeq A y L lam x₀ 0 = x₀ := by rfl
/-- Inductive step of `istaSeq`. -/
@[simp, grind =]
lemma istaSeq_succ (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    istaSeq A y L lam x₀ (t + 1) = istaStep A y L lam (istaSeq A y L lam x₀ t) := by rfl

/-- Single LISTA layer $x^{t+1} = \mathrm{ST}(W_1^t y + W_2^t x^t, \theta^t)$ (`Eq. (3)`). -/
@[nolint defsWithUnderscore]
def listaStep (W₁ : Matrix n m ℝ) (W₂ : Matrix n n ℝ) (θ : ℝ) (y : m → ℝ) (x : n → ℝ) : n → ℝ :=
  scalarSoftThreshold θ (W₁.mulVec y + W₂.mulVec x)
/-- Definitional unfolding of `listaStep`. -/
lemma listaStep_def (W₁ : Matrix n m ℝ) (W₂ : Matrix n n ℝ) (θ : ℝ) (y : m → ℝ) (x : n → ℝ) :
    listaStep W₁ W₂ θ y x = scalarSoftThreshold θ (W₁.mulVec y + W₂.mulVec x) := by rfl
/-- LISTA iterate sequence starting from `x₀`. -/
@[nolint defsWithUnderscore]
def listaSeq (W₁ : ℕ → Matrix n m ℝ) (W₂ : ℕ → Matrix n n ℝ) (θ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => listaStep (W₁ t) (W₂ t) (θ t) y (listaSeq W₁ W₂ θ y x₀ t)
/-- Base step of `listaSeq`. -/
@[simp, grind =]
lemma listaSeq_zero (W₁ : ℕ → Matrix n m ℝ) (W₂ : ℕ → Matrix n n ℝ) (θ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) : listaSeq W₁ W₂ θ y x₀ 0 = x₀ := by rfl
/-- Inductive step of `listaSeq`. -/
@[simp, grind =]
lemma listaSeq_succ (W₁ : ℕ → Matrix n m ℝ) (W₂ : ℕ → Matrix n n ℝ) (θ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    listaSeq W₁ W₂ θ y x₀ (t + 1) =
      listaStep (W₁ t) (W₂ t) (θ t) y (listaSeq W₁ W₂ θ y x₀ t) := by rfl

/-- Extended Extragradient (EEG) intermediate predictor $x^{t+\frac{1}{2}} =
\mathrm{ST}(x^t - \frac{1}{L} A^\top(A x^t - y), \frac{\lambda}{L})$ (`Eq. (4)`). -/
@[nolint defsWithUnderscore]
def eegMidStep (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x : n → ℝ) : n → ℝ :=
  scalarSoftThreshold (lam / L) (x - (1 / L) • Aᵀ.mulVec (A.mulVec x - y))
/-- Definitional unfolding of `eegMidStep`. -/
lemma eegMidStep_def (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x : n → ℝ) :
    eegMidStep A y L lam x =
      scalarSoftThreshold (lam / L) (x - (1 / L) • Aᵀ.mulVec (A.mulVec x - y)) := by rfl
/-- Extended Extragradient (EEG) full step $x^{t+1} =
\mathrm{ST}(x^t - \frac{1}{L} A^\top(A x^{t+\frac{1}{2}} - y), \frac{\lambda}{L})$
(`Eq. (4)`). -/
@[nolint defsWithUnderscore]
def eegStep (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x : n → ℝ) : n → ℝ :=
  scalarSoftThreshold (lam / L) (x - (1 / L) • Aᵀ.mulVec (A.mulVec (eegMidStep A y L lam x) - y))
/-- Definitional unfolding of `eegStep`. -/
lemma eegStep_def (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x : n → ℝ) :
    eegStep A y L lam x =
      scalarSoftThreshold (lam / L)
        (x - (1 / L) • Aᵀ.mulVec (A.mulVec (eegMidStep A y L lam x) - y)) := by rfl
/-- EEG iterate sequence starting from `x₀`. -/
@[nolint defsWithUnderscore]
def eegSeq (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => eegStep A y L lam (eegSeq A y L lam x₀ t)
/-- Base step of `eegSeq`. -/
@[simp, grind =]
lemma eegSeq_zero (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x₀ : n → ℝ) :
    eegSeq A y L lam x₀ 0 = x₀ := by rfl
/-- Inductive step of `eegSeq`. -/
@[simp, grind =]
lemma eegSeq_succ (A : Matrix m n ℝ) (y : m → ℝ) (L lam : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    eegSeq A y L lam x₀ (t + 1) = eegStep A y L lam (eegSeq A y L lam x₀ t) := by rfl

/-- Untied extragradient LISTA intermediate step $x^{t+\frac{1}{2}} =
\mathrm{ST}(x^t - W_1^t(A x^t - y), \theta_1^t)$ (`Eq. (5)`). -/
@[nolint defsWithUnderscore]
def untiedElistaMidStep (A : Matrix m n ℝ) (W₁ : Matrix n m ℝ) (θ₁ : ℝ)
    (y : m → ℝ) (x : n → ℝ) : n → ℝ :=
  scalarSoftThreshold θ₁ (x - W₁.mulVec (A.mulVec x - y))
/-- Definitional unfolding of `untiedElistaMidStep`. -/
lemma untiedElistaMidStep_def (A : Matrix m n ℝ) (W₁ : Matrix n m ℝ) (θ₁ : ℝ)
    (y : m → ℝ) (x : n → ℝ) :
    untiedElistaMidStep A W₁ θ₁ y x =
      scalarSoftThreshold θ₁ (x - W₁.mulVec (A.mulVec x - y)) := by rfl
/-- Untied extragradient LISTA full step $x^{t+1} =
\mathrm{ST}(x^t - W_2^t(A x^{t+\frac{1}{2}} - y), \theta_2^t)$ (`Eq. (5)`). -/
@[nolint defsWithUnderscore]
def untiedElistaStep (A : Matrix m n ℝ) (W₁ W₂ : Matrix n m ℝ) (θ₁ θ₂ : ℝ)
    (y : m → ℝ) (x : n → ℝ) : n → ℝ :=
  scalarSoftThreshold θ₂
    (x - W₂.mulVec (A.mulVec (untiedElistaMidStep A W₁ θ₁ y x) - y))
/-- Definitional unfolding of `untiedElistaStep`. -/
lemma untiedElistaStep_def (A : Matrix m n ℝ) (W₁ W₂ : Matrix n m ℝ) (θ₁ θ₂ : ℝ)
    (y : m → ℝ) (x : n → ℝ) :
    untiedElistaStep A W₁ W₂ θ₁ θ₂ y x =
      scalarSoftThreshold θ₂
        (x - W₂.mulVec (A.mulVec (untiedElistaMidStep A W₁ θ₁ y x) - y)) := by rfl
/-- Untied extragradient LISTA sequence starting from `x₀`. -/
@[nolint defsWithUnderscore]
def untiedElistaSeq (A : Matrix m n ℝ) (W₁ W₂ : ℕ → Matrix n m ℝ) (θ₁ θ₂ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => untiedElistaStep A (W₁ t) (W₂ t) (θ₁ t) (θ₂ t) y
      (untiedElistaSeq A W₁ W₂ θ₁ θ₂ y x₀ t)
/-- Base step of `untiedElistaSeq`. -/
@[simp, grind =]
lemma untiedElistaSeq_zero (A : Matrix m n ℝ) (W₁ W₂ : ℕ → Matrix n m ℝ) (θ₁ θ₂ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) : untiedElistaSeq A W₁ W₂ θ₁ θ₂ y x₀ 0 = x₀ := by rfl
/-- Inductive step of `untiedElistaSeq`. -/
@[simp, grind =]
lemma untiedElistaSeq_succ (A : Matrix m n ℝ) (W₁ W₂ : ℕ → Matrix n m ℝ) (θ₁ θ₂ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    untiedElistaSeq A W₁ W₂ θ₁ θ₂ y x₀ (t + 1) =
      untiedElistaStep A (W₁ t) (W₂ t) (θ₁ t) (θ₂ t) y
        (untiedElistaSeq A W₁ W₂ θ₁ θ₂ y x₀ t) := by rfl

/-- ELISTA intermediate predictor $x^{t+\frac{1}{2}} =
\mathrm{ST}(x^t - \alpha_1^t W(A x^t - y), \theta_1^t)$ (`Eq. (6)`). -/
@[nolint defsWithUnderscore]
def elistaMidStep (A : Matrix m n ℝ) (W : Matrix n m ℝ) (α₁ θ₁ : ℝ)
    (y : m → ℝ) (x : n → ℝ) : n → ℝ :=
  scalarSoftThreshold θ₁ (x - (α₁ • W).mulVec (A.mulVec x - y))
/-- Definitional unfolding of `elistaMidStep`. -/
lemma elistaMidStep_def (A : Matrix m n ℝ) (W : Matrix n m ℝ) (α₁ θ₁ : ℝ)
    (y : m → ℝ) (x : n → ℝ) :
    elistaMidStep A W α₁ θ₁ y x =
      scalarSoftThreshold θ₁ (x - (α₁ • W).mulVec (A.mulVec x - y)) := by rfl
/-- ELISTA full step $x^{t+1} =
\mathrm{ST}(x^t - \alpha_2^t W(A x^{t+\frac{1}{2}} - y), \theta_2^t)$ (`Eq. (6)`). -/
@[nolint defsWithUnderscore]
def elistaStep (A : Matrix m n ℝ) (W : Matrix n m ℝ) (α₁ α₂ θ₁ θ₂ : ℝ)
    (y : m → ℝ) (x : n → ℝ) : n → ℝ :=
  scalarSoftThreshold θ₂
    (x - (α₂ • W).mulVec (A.mulVec (elistaMidStep A W α₁ θ₁ y x) - y))
/-- Definitional unfolding of `elistaStep`. -/
lemma elistaStep_def (A : Matrix m n ℝ) (W : Matrix n m ℝ) (α₁ α₂ θ₁ θ₂ : ℝ)
    (y : m → ℝ) (x : n → ℝ) :
    elistaStep A W α₁ α₂ θ₁ θ₂ y x =
      scalarSoftThreshold θ₂
        (x - (α₂ • W).mulVec (A.mulVec (elistaMidStep A W α₁ θ₁ y x) - y)) := by rfl
/-- ELISTA iterate sequence $x^t$ for layer matrices `W t`, step sizes `α₁ t, α₂ t`, and
thresholds `θ₁ t, θ₂ t` starting from `x₀`. -/
@[nolint defsWithUnderscore]
def elistaSeq (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ) (α₁ α₂ θ₁ θ₂ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => elistaStep A (W t) (α₁ t) (α₂ t) (θ₁ t) (θ₂ t) y
      (elistaSeq A W α₁ α₂ θ₁ θ₂ y x₀ t)
/-- Base step of `elistaSeq`. -/
@[simp, grind =]
lemma elistaSeq_zero (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ) (α₁ α₂ θ₁ θ₂ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) : elistaSeq A W α₁ α₂ θ₁ θ₂ y x₀ 0 = x₀ := by rfl
/-- Inductive step of `elistaSeq`. -/
@[simp, grind =]
lemma elistaSeq_succ (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ) (α₁ α₂ θ₁ θ₂ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    elistaSeq A W α₁ α₂ θ₁ θ₂ y x₀ (t + 1) =
      elistaStep A (W t) (α₁ t) (α₂ t) (θ₁ t) (θ₂ t) y
        (elistaSeq A W α₁ α₂ θ₁ θ₂ y x₀ t) := by rfl
/-- ELISTA intermediate half-step sequence $x^{t+\frac{1}{2}}$ at layer `t`. -/
@[nolint defsWithUnderscore]
def elistaMidSeq (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ) (α₁ α₂ θ₁ θ₂ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) (t : ℕ) : n → ℝ :=
  elistaMidStep A (W t) (α₁ t) (θ₁ t) y (elistaSeq A W α₁ α₂ θ₁ θ₂ y x₀ t)
/-- Definitional unfolding of `elistaMidSeq`. -/
lemma elistaMidSeq_def (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ) (α₁ α₂ θ₁ θ₂ : ℕ → ℝ)
    (y : m → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    elistaMidSeq A W α₁ α₂ θ₁ θ₂ y x₀ t =
      elistaMidStep A (W t) (α₁ t) (θ₁ t) y (elistaSeq A W α₁ α₂ θ₁ θ₂ y x₀ t) := by rfl

end Algorithms

/-! ### 3. Bounded $s$-sparse signal class $\mathcal{X}(B, s)$ and false-positive schedule -/

section SignalClassAndSchedule

variable {m n : Type*} [Fintype n]

/-- Support cardinality $\|x\|_0 = |\{i \in n : x_i \ne 0\}|$. -/
@[nolint defsWithUnderscore]
def l0Norm (x : n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : n ↦ x i ≠ 0).card
/-- Definitional unfolding of `l0Norm`. -/
lemma l0Norm_def (x : n → ℝ) :
    l0Norm x = (by classical exact (Finset.univ.filter fun i : n ↦ x i ≠ 0).card) := by rfl
/-- `l0Norm 0 = 0`. -/
@[simp, grind =]
lemma l0Norm_zero : l0Norm (0 : n → ℝ) = 0 := by
  classical
  simp [l0Norm_def]

/-- The bounded $s$-sparse signal class $\mathcal{X}(B, s) = \{x^* \in \mathbb{R}^n :
(\forall i, |x_i^*| \le B) \land \|x^*\|_0 \le s\}$ (`Assumption 1`). -/
@[nolint defsWithUnderscore]
def boundedSparseSet (B : ℝ) (s : ℕ) : Set (n → ℝ) :=
  {x : n → ℝ | (∀ i : n, |x i| ≤ B) ∧ l0Norm x ≤ s}
/-- Membership characterization for `boundedSparseSet`. -/
@[simp, grind =]
lemma mem_boundedSparseSet_iff {B : ℝ} {s : ℕ} {x : n → ℝ} :
    x ∈ boundedSparseSet B s ↔ (∀ i : n, |x i| ≤ B) ∧ l0Norm x ≤ s := Iff.rfl

/-- For `0 ≤ B`, the zero vector belongs to `boundedSparseSet B s`. -/
lemma zero_mem_boundedSparseSet {B : ℝ} (hB : 0 ≤ B) (s : ℕ) :
    (0 : n → ℝ) ∈ boundedSparseSet B s :=
  ⟨fun _ ↦ by simpa using hB, by simp⟩

/-- Every $x^* \in \mathcal{X}(B, s)$ with `0 ≤ B` satisfies $\|x^*\|_1 \le s B$. -/
lemma l1Norm_le_of_mem_boundedSparseSet {B : ℝ} (hB : 0 ≤ B) {s : ℕ} {x : n → ℝ}
    (hx : x ∈ boundedSparseSet B s) :
    ∑ i : n, |x i| ≤ (s : ℝ) * B := by
  classical
  let S : Finset n := Finset.univ.filter fun i : n ↦ x i ≠ 0
  have hS : S.card ≤ s := by simpa [S, l0Norm_def] using hx.2
  have hsum : ∑ i : n, |x i| = ∑ i ∈ S, |x i| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hxi : x i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hxi]
  rw [hsum]
  calc
    ∑ i ∈ S, |x i| ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ ↦ hx.1 i
    _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s : ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hB

/-- Euclidean $\ell_2$ norm is bounded by $\ell_1$ norm: $\sqrt{\sum_i v_i^2} \le \sum_i |v_i|$. -/
lemma l2Norm_le_l1Norm (v : n → ℝ) :
    Real.sqrt (∑ i : n, v i ^ 2) ≤ ∑ i : n, |v i| := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hsq : ∀ i : n, v i ^ 2 = |v i| ^ 2 := fun i ↦ (sq_abs (v i)).symm
  simp_rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- Number of false-positive coordinates $|\mathrm{supp}(x) \setminus \mathrm{supp}(x^*)|$ of an
estimate `x` relative to a ground-truth sparse signal `xStar`. -/
@[nolint defsWithUnderscore]
def falsePositiveCard (x xStar : n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : n ↦ x i ≠ 0 ∧ xStar i = 0).card
/-- Definitional unfolding of `falsePositiveCard`. -/
lemma falsePositiveCard_def (x xStar : n → ℝ) :
    falsePositiveCard x xStar =
      (by classical exact (Finset.univ.filter fun i : n ↦ x i ≠ 0 ∧ xStar i = 0).card) := by rfl
/-- When `x = 0`, there are zero false positives: `falsePositiveCard 0 xStar = 0`. -/
@[simp, grind =]
lemma falsePositiveCard_zero_left (xStar : n → ℝ) :
    falsePositiveCard (0 : n → ℝ) xStar = 0 := by
  classical
  simp [falsePositiveCard_def]

/-- Total active support union $|\mathrm{supp}(x) \cup \mathrm{supp}(x^*)| \le s + k$ whenever
`xStar ∈ boundedSparseSet B s` and `falsePositiveCard x xStar ≤ k`. -/
lemma card_support_union_le {B : ℝ} {s k : ℕ} {x xStar : n → ℝ}
    (hxStar : xStar ∈ boundedSparseSet B s) (hfp : falsePositiveCard x xStar ≤ k) :
    (by classical exact (Finset.univ.filter fun i : n ↦ x i ≠ 0 ∨ xStar i ≠ 0).card) ≤ s + k := by
  classical
  let S₁ : Finset n := Finset.univ.filter fun i : n ↦ xStar i ≠ 0
  let S₂ : Finset n := Finset.univ.filter fun i : n ↦ x i ≠ 0 ∧ xStar i = 0
  have hsub : (Finset.univ.filter fun i : n ↦ x i ≠ 0 ∨ xStar i ≠ 0) ⊆ S₁ ∪ S₂ := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with hx | hxs
    · by_cases hxs0 : xStar i = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx, hxs0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxs0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxs⟩)
  calc
    (Finset.univ.filter fun i : n ↦ x i ≠ 0 ∨ xStar i ≠ 0).card
      ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ s + k := Nat.add_le_add hxStar.2 hfp

/-- Worst-case $\ell_1$ estimation error $\sup_{x^* \in \mathcal{X}(B, s)} \|x(x^*) - x^*\|_1$
(`sup_{x^*}` in `Eq. (7)`). -/
@[nolint defsWithUnderscore]
def supErrorL1 (B : ℝ) (s : ℕ) (est : (n → ℝ) → n → ℝ) : ℝ :=
  sSup (insert (0 : ℝ)
    {e : ℝ | ∃ xStar ∈ boundedSparseSet B s, e = ∑ i : n, |est xStar i - xStar i|})
/-- Definitional unfolding of `supErrorL1`. -/
lemma supErrorL1_def (B : ℝ) (s : ℕ) (est : (n → ℝ) → n → ℝ) :
    supErrorL1 B s est =
      sSup (insert (0 : ℝ)
        {e : ℝ | ∃ xStar ∈ boundedSparseSet B s, e = ∑ i : n, |est xStar i - xStar i|}) := by rfl
/-- `supErrorL1` is always nonnegative. -/
lemma supErrorL1_nonneg (B : ℝ) (s : ℕ) (est : (n → ℝ) → n → ℝ) :
    0 ≤ supErrorL1 B s est := by
  rw [supErrorL1_def]
  refine Real.sSup_nonneg ?_
  rintro e (rfl | ⟨_, _, rfl⟩)
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Whenever every $x^* \in \mathcal{X}(B, s)$ satisfies
$\sum_i |\mathrm{est}(x^*)_i - x_i^*| \le M$ with `0 ≤ M`, `supErrorL1 B s est ≤ M`. -/
lemma supErrorL1_le {B : ℝ} {s : ℕ} {est : (n → ℝ) → n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ xStar ∈ boundedSparseSet B s, ∑ i : n, |est xStar i - xStar i| ≤ M) :
    supErrorL1 B s est ≤ M := by
  rw [supErrorL1_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro e (rfl | ⟨xStar, hxStar, rfl⟩)
  · exact hM
  · exact h xStar hxStar

/-- Whenever `est` has uniformly bounded $\ell_1$ error on `boundedSparseSet B s`, every
$x^* \in \mathcal{X}(B, s)$ satisfies `∑ j, |est xStar j - xStar j| ≤ supErrorL1 B s est`. -/
lemma l1Norm_sub_le_supErrorL1 {B : ℝ} {s : ℕ} {est : (n → ℝ) → n → ℝ}
    (hbdd : ∃ M : ℝ, ∀ z ∈ boundedSparseSet B s, ∑ j : n, |est z j - z j| ≤ M)
    {xStar : n → ℝ} (hxStar : xStar ∈ boundedSparseSet B s) :
    ∑ j : n, |est xStar j - xStar j| ≤ supErrorL1 B s est := by
  rcases hbdd with ⟨M, hM⟩
  rw [supErrorL1_def]
  refine le_csSup ⟨max 0 M, ?_⟩ (Set.mem_insert_of_mem 0 ⟨xStar, hxStar, rfl⟩)
  rintro e (rfl | ⟨z, hz, rfl⟩)
  · exact le_max_left 0 M
  · exact le_trans (hM z hz) (le_max_right 0 M)

end SignalClassAndSchedule

end Papers.arxiv_2106_11970
