module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Aharonov, F. Colombo, I. Sabadini, T.
   Shushi, D. C. Struppa, J. Tollaksen, "A new method to generate superoscillating functions and
   supershifts", arXiv:2101.06416 (v1), https://arxiv.org/abs/2101.06416, DOI:
   https://doi.org/10.1098/rspa.2021.0020. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.EntireLagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Definitions for Superoscillating Functions and Supershifts

Core definitions and definitional simp/grind API for Y. Aharonov, F. Colombo, I. Sabadini,
T. Shushi, D. C. Struppa, and J. Tollaksen, *A new method to generate superoscillating functions
and supershifts* (`main.tex`, `arXiv:2101.06416v1`).
-/

public section

namespace Papers.arxiv_2101_06416

/-- Equidistant band-limited frequencies $1 - 2j/n \in [-1, 1]$ for $j \in \{0, \dots, n\}$. -/
noncomputable def equidistantBandFreq (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  1 - 2 * (j : ℝ) / (n : ℝ)

/-- Definitional expansion of `equidistantBandFreq`. -/
theorem equidistantBandFreq_def (n : ℕ) (j : Fin (n + 1)) :
    equidistantBandFreq n j = 1 - 2 * (j : ℝ) / (n : ℝ) := by rfl

@[simp, grind =]
theorem equidistantBandFreq_apply (n : ℕ) (j : Fin (n + 1)) :
    equidistantBandFreq n j = 1 - 2 * (j : ℝ) / (n : ℝ) := by rfl

/-- The Aharonov–Berry binomial coefficient
$C_j(n, a) = \binom{n}{j} \left(\frac{1 + a}{2}\right)^{n - j} \left(\frac{1 - a}{2}\right)^j$. -/
noncomputable def aharonovBerryCoeff (n : ℕ) (a : ℝ) (j : Fin (n + 1)) : ℝ :=
  (n.choose (j : ℕ) : ℝ) * ((1 + a) / 2) ^ (n - (j : ℕ)) * ((1 - a) / 2) ^ (j : ℕ)

/-- Definitional expansion of `aharonovBerryCoeff`. -/
theorem aharonovBerryCoeff_def (n : ℕ) (a : ℝ) (j : Fin (n + 1)) :
    aharonovBerryCoeff n a j =
      (n.choose (j : ℕ) : ℝ) * ((1 + a) / 2) ^ (n - (j : ℕ)) * ((1 - a) / 2) ^ (j : ℕ) := by rfl

@[simp, grind =]
theorem aharonovBerryCoeff_apply (n : ℕ) (a : ℝ) (j : Fin (n + 1)) :
    aharonovBerryCoeff n a j =
      (n.choose (j : ℕ) : ℝ) * ((1 + a) / 2) ^ (n - (j : ℕ)) * ((1 - a) / 2) ^ (j : ℕ) := by rfl

/-- Trigonometric form $F_n(x, a) = (\cos(x/n) + i a \sin(x/n))^n$ of the prototypical
superoscillating sequence. -/
noncomputable def aharonovBerryTrig (n : ℕ) (a x : ℝ) : ℂ :=
  (Complex.cos ((x : ℂ) / (n : ℂ)) + Complex.I * (a : ℂ) * Complex.sin ((x : ℂ) / (n : ℂ))) ^ n

/-- Definitional expansion of `aharonovBerryTrig`. -/
theorem aharonovBerryTrig_def (n : ℕ) (a x : ℝ) :
    aharonovBerryTrig n a x =
      (Complex.cos ((x : ℂ) / (n : ℂ)) +
        Complex.I * (a : ℂ) * Complex.sin ((x : ℂ) / (n : ℂ))) ^ n := by rfl

@[simp, grind =]
theorem aharonovBerryTrig_apply (n : ℕ) (a x : ℝ) :
    aharonovBerryTrig n a x =
      (Complex.cos ((x : ℂ) / (n : ℂ)) +
        Complex.I * (a : ℂ) * Complex.sin ((x : ℂ) / (n : ℂ))) ^ n := by rfl

/-- Finite Fourier expansion $\sum_{j=0}^n C_j(n, a) e^{i(1 - 2j/n)x}$ of the prototypical
superoscillating sequence. -/
noncomputable def aharonovBerrySeq (n : ℕ) (a x : ℝ) : ℂ :=
  ∑ j : Fin (n + 1),
    (aharonovBerryCoeff n a j : ℂ) *
      Complex.exp (Complex.I * (equidistantBandFreq n j : ℂ) * (x : ℂ))

/-- Definitional expansion of `aharonovBerrySeq`. -/
theorem aharonovBerrySeq_def (n : ℕ) (a x : ℝ) :
    aharonovBerrySeq n a x =
      ∑ j : Fin (n + 1),
        (aharonovBerryCoeff n a j : ℂ) *
          Complex.exp (Complex.I * (equidistantBandFreq n j : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =]
theorem aharonovBerrySeq_apply (n : ℕ) (a x : ℝ) :
    aharonovBerrySeq n a x =
      ∑ j : Fin (n + 1),
        (aharonovBerryCoeff n a j : ℂ) *
          Complex.exp (Complex.I * (equidistantBandFreq n j : ℂ) * (x : ℂ)) := by rfl

/-- Finite generalized Fourier sum $\sum_{j=0}^n X_j e^{i h_j x}$ at level $n$. -/
noncomputable def fourierSum {n : ℕ} (X : Fin (n + 1) → ℂ) (h : Fin (n + 1) → ℝ) (x : ℝ) : ℂ :=
  ∑ j : Fin (n + 1), X j * Complex.exp (Complex.I * (h j : ℂ) * (x : ℂ))

/-- Definitional expansion of `fourierSum`. -/
theorem fourierSum_def {n : ℕ} (X : Fin (n + 1) → ℂ) (h : Fin (n + 1) → ℝ) (x : ℝ) :
    fourierSum X h x =
      ∑ j : Fin (n + 1), X j * Complex.exp (Complex.I * (h j : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =]
theorem fourierSum_apply {n : ℕ} (X : Fin (n + 1) → ℂ) (h : Fin (n + 1) → ℝ) (x : ℝ) :
    fourierSum X h x =
      ∑ j : Fin (n + 1), X j * Complex.exp (Complex.I * (h j : ℂ) * (x : ℂ)) := by rfl

/-- Representation of `aharonovBerrySeq` as a `fourierSum` with coefficients `aharonovBerryCoeff`
and frequencies `equidistantBandFreq`. -/
theorem aharonovBerrySeq_eq_fourierSum (n : ℕ) (a : ℝ) :
    aharonovBerrySeq n a =
      fourierSum (fun j ↦ (aharonovBerryCoeff n a j : ℂ)) (equidistantBandFreq n) := by rfl

/-- Generalized Fourier sequence $f_n(x) = \sum_{j=0}^n X_j(n) e^{i h_j(n) x}$. -/
noncomputable def genFourierSeq (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (n : ℕ) (x : ℝ) : ℂ :=
  fourierSum (X n) (h n) x

/-- Definitional expansion of `genFourierSeq`. -/
theorem genFourierSeq_def (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (n : ℕ) (x : ℝ) :
    genFourierSeq X h n x = fourierSum (X n) (h n) x := by rfl

@[simp, grind =]
theorem genFourierSeq_apply (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (n : ℕ) (x : ℝ) :
    genFourierSeq X h n x = fourierSum (X n) (h n) x := by rfl

/-- A generalized Fourier sequence `genFourierSeq X h` is superoscillating on a compact set
$K \subseteq \mathbb{R}$ with frequency map $g : \mathbb{R} \to \mathbb{R}$ at $a \in \mathbb{R}$
if all component frequencies satisfy $|h_j(n)| \le 1$, $K$ is compact, $g$ is continuous with
$|g(a)| > 1$, and $f_n(x) \to e^{i g(a) x}$ uniformly on $K$. -/
def IsSuperoscillatingOn (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (g : ℝ → ℝ) (a : ℝ) (K : Set ℝ) : Prop :=
  (∀ n : ℕ, ∀ j : Fin (n + 1), |h n j| ≤ 1) ∧
    IsCompact K ∧ Continuous g ∧ 1 < |g a| ∧
    TendstoUniformlyOn (genFourierSeq X h)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop K

/-- Definitional expansion of `IsSuperoscillatingOn`. -/
theorem isSuperoscillatingOn_def (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (g : ℝ → ℝ) (a : ℝ) (K : Set ℝ) :
    IsSuperoscillatingOn X h g a K =
      ((∀ n : ℕ, ∀ j : Fin (n + 1), |h n j| ≤ 1) ∧
        IsCompact K ∧ Continuous g ∧ 1 < |g a| ∧
        TendstoUniformlyOn (genFourierSeq X h)
          (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop K) := by rfl

@[simp, grind =]
theorem isSuperoscillatingOn_iff (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (g : ℝ → ℝ) (a : ℝ) (K : Set ℝ) :
    IsSuperoscillatingOn X h g a K ↔
      (∀ n : ℕ, ∀ j : Fin (n + 1), |h n j| ≤ 1) ∧
        IsCompact K ∧ Continuous g ∧ 1 < |g a| ∧
        TendstoUniformlyOn (genFourierSeq X h)
          (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop K := by rfl

/-- A generalized Fourier sequence `genFourierSeq X h` is a superoscillating sequence with
frequency map $g$ at $a$ if there exists a compact superoscillation set $K \subseteq \mathbb{R}$
with nonempty interior on which `IsSuperoscillatingOn X h g a K` holds. -/
def IsSuperoscillatingSeq (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ K : Set ℝ, Set.Nonempty (interior K) ∧ IsSuperoscillatingOn X h g a K

/-- Definitional expansion of `IsSuperoscillatingSeq`. -/
theorem isSuperoscillatingSeq_def (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (g : ℝ → ℝ) (a : ℝ) :
    IsSuperoscillatingSeq X h g a =
      ∃ K : Set ℝ, Set.Nonempty (interior K) ∧ IsSuperoscillatingOn X h g a K := by rfl

@[simp, grind =]
theorem isSuperoscillatingSeq_iff (X : ∀ n : ℕ, Fin (n + 1) → ℂ) (h : ∀ n : ℕ, Fin (n + 1) → ℝ)
    (g : ℝ → ℝ) (a : ℝ) :
    IsSuperoscillatingSeq X h g a ↔
      ∃ K : Set ℝ, Set.Nonempty (interior K) ∧ IsSuperoscillatingOn X h g a K := by rfl

/-- Entire-frequency mapped sequence
$Y_n(x, a) = \sum_{j=0}^n C_j(n, a) e^{i g(1 - 2j/n) x}$. -/
noncomputable def mappedSuperoscillationSeq (g : ℂ → ℂ) (n : ℕ) (a x : ℝ) : ℂ :=
  ∑ j : Fin (n + 1),
    (aharonovBerryCoeff n a j : ℂ) *
      Complex.exp (Complex.I * g (equidistantBandFreq n j : ℂ) * (x : ℂ))

/-- Definitional expansion of `mappedSuperoscillationSeq`. -/
theorem mappedSuperoscillationSeq_def (g : ℂ → ℂ) (n : ℕ) (a x : ℝ) :
    mappedSuperoscillationSeq g n a x =
      ∑ j : Fin (n + 1),
        (aharonovBerryCoeff n a j : ℂ) *
          Complex.exp (Complex.I * g (equidistantBandFreq n j : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =]
theorem mappedSuperoscillationSeq_apply (g : ℂ → ℂ) (n : ℕ) (a x : ℝ) :
    mappedSuperoscillationSeq g n a x =
      ∑ j : Fin (n + 1),
        (aharonovBerryCoeff n a j : ℂ) *
          Complex.exp (Complex.I * g (equidistantBandFreq n j : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =]
theorem mappedSuperoscillationSeq_id :
    mappedSuperoscillationSeq id = aharonovBerrySeq := by rfl

/-- The Lagrange superoscillation function $f_n(x) = \sum_{j=0}^n X_j(n, a) e^{i h_j x}$
constructed from a node tuple `h : Fin (n + 1) → ℝ` and target frequency `a : ℝ`. -/
noncomputable def lagrangeSuperoscFun {n : ℕ} (h : Fin (n + 1) → ℝ) (a x : ℝ) : ℂ :=
  fourierSum (fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ)) h x

/-- Definitional expansion of `lagrangeSuperoscFun` in terms of `fourierSum`. -/
theorem lagrangeSuperoscFun_def {n : ℕ} (h : Fin (n + 1) → ℝ) (a x : ℝ) :
    lagrangeSuperoscFun h a x =
      fourierSum (fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ)) h x := by rfl

/-- Unapplied representation of `lagrangeSuperoscFun h a` as a `fourierSum`. -/
theorem lagrangeSuperoscFun_eq_fourierSum {n : ℕ} (h : Fin (n + 1) → ℝ) (a : ℝ) :
    lagrangeSuperoscFun h a =
      fourierSum (fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ)) h := by rfl

@[simp, grind =]
theorem lagrangeSuperoscFun_apply {n : ℕ} (h : Fin (n + 1) → ℝ) (a x : ℝ) :
    lagrangeSuperoscFun h a x =
      ∑ j : Fin (n + 1),
        ((Lagrange.cramerWeight h a j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (h j : ℂ) * (x : ℂ)) := by
  rw [lagrangeSuperoscFun_def, fourierSum_apply]

/-- Finite supershift linear combination $\psi_n(x) = \sum_{j=0}^n c_j \varphi_{\lambda_j}(x)$. -/
noncomputable def supershiftApprox {n : ℕ} (φ : ℝ → ℝ → ℂ) (lam : Fin (n + 1) → ℝ)
    (c : Fin (n + 1) → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin (n + 1), c j * φ (lam j) x

/-- Definitional expansion of `supershiftApprox`. -/
theorem supershiftApprox_def {n : ℕ} (φ : ℝ → ℝ → ℂ) (lam : Fin (n + 1) → ℝ)
    (c : Fin (n + 1) → ℂ) (x : ℝ) :
    supershiftApprox φ lam c x = ∑ j : Fin (n + 1), c j * φ (lam j) x := by rfl

@[simp, grind =]
theorem supershiftApprox_apply {n : ℕ} (φ : ℝ → ℝ → ℂ) (lam : Fin (n + 1) → ℝ)
    (c : Fin (n + 1) → ℂ) (x : ℝ) :
    supershiftApprox φ lam c x = ∑ j : Fin (n + 1), c j * φ (lam j) x := by rfl

/-- For an interval $I \subseteq \mathbb{R}$ containing $[-1, 1]$ and fixed $x \in \mathbb{R}$,
$\lambda \mapsto \varphi_\lambda(x)$ admits a supershift on $I$ at target parameter $a \in I$
with $|a| > 1$ (Definition 4.1, `\label{Super-shift}`). -/
def AdmitsSupershiftAt (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (a x : ℝ) : Prop :=
  Set.OrdConnected I ∧ Set.Icc (-1) 1 ⊆ I ∧
    ContinuousOn (fun lam : ℝ ↦ φ lam x) I ∧ a ∈ I ∧ 1 < |a| ∧
    ∃ (lam : ∀ n : ℕ, Fin (n + 1) → ℝ) (c : ∀ n : ℕ, Fin (n + 1) → ℂ),
      (∀ n j, lam n j ∈ Set.Icc (-1) 1) ∧
        Filter.Tendsto (fun n : ℕ ↦ supershiftApprox φ (lam n) (c n) x)
          Filter.atTop (nhds (φ a x))

/-- Definitional expansion of `AdmitsSupershiftAt`. -/
theorem admitsSupershiftAt_def (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (a x : ℝ) :
    AdmitsSupershiftAt I φ a x =
      (Set.OrdConnected I ∧ Set.Icc (-1) 1 ⊆ I ∧
        ContinuousOn (fun lam : ℝ ↦ φ lam x) I ∧ a ∈ I ∧ 1 < |a| ∧
        ∃ (lam : ∀ n : ℕ, Fin (n + 1) → ℝ) (c : ∀ n : ℕ, Fin (n + 1) → ℂ),
          (∀ n j, lam n j ∈ Set.Icc (-1) 1) ∧
            Filter.Tendsto (fun n : ℕ ↦ supershiftApprox φ (lam n) (c n) x)
              Filter.atTop (nhds (φ a x))) := by rfl

@[simp, grind =]
theorem admitsSupershiftAt_iff (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (a x : ℝ) :
    AdmitsSupershiftAt I φ a x ↔
      Set.OrdConnected I ∧ Set.Icc (-1) 1 ⊆ I ∧
        ContinuousOn (fun lam : ℝ ↦ φ lam x) I ∧ a ∈ I ∧ 1 < |a| ∧
        ∃ (lam : ∀ n : ℕ, Fin (n + 1) → ℝ) (c : ∀ n : ℕ, Fin (n + 1) → ℂ),
          (∀ n j, lam n j ∈ Set.Icc (-1) 1) ∧
            Filter.Tendsto (fun n : ℕ ↦ supershiftApprox φ (lam n) (c n) x)
              Filter.atTop (nhds (φ a x)) := by rfl

/-- For fixed $x \in \mathbb{R}$, $\lambda \mapsto \varphi_\lambda(x)$ admits a supershift on the
interval $I$ if it admits a supershift at some exterior target parameter $a \in I$ with
$|a| > 1$. -/
def AdmitsSupershift (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (x : ℝ) : Prop :=
  ∃ a : ℝ, AdmitsSupershiftAt I φ a x

/-- Definitional expansion of `AdmitsSupershift`. -/
theorem admitsSupershift_def (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (x : ℝ) :
    AdmitsSupershift I φ x = ∃ a : ℝ, AdmitsSupershiftAt I φ a x := by rfl

@[simp, grind =]
theorem admitsSupershift_iff (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (x : ℝ) :
    AdmitsSupershift I φ x ↔ ∃ a : ℝ, AdmitsSupershiftAt I φ a x := by rfl

/-- Compact-uniform supershift on $K \subseteq \mathbb{R}$ over an interval $I \supseteq [-1, 1]$
at exterior parameter $a \in I$ with $|a| > 1$. -/
def AdmitsUniformSupershiftAt (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (a : ℝ) (K : Set ℝ) : Prop :=
  Set.OrdConnected I ∧ Set.Icc (-1) 1 ⊆ I ∧
    (∀ x ∈ K, ContinuousOn (fun lam : ℝ ↦ φ lam x) I) ∧ IsCompact K ∧ a ∈ I ∧ 1 < |a| ∧
    ∃ (lam : ∀ n : ℕ, Fin (n + 1) → ℝ) (c : ∀ n : ℕ, Fin (n + 1) → ℂ),
      (∀ n j, lam n j ∈ Set.Icc (-1) 1) ∧
        TendstoUniformlyOn (fun n x ↦ supershiftApprox φ (lam n) (c n) x)
          (fun x ↦ φ a x) Filter.atTop K

/-- Definitional expansion of `AdmitsUniformSupershiftAt`. -/
theorem admitsUniformSupershiftAt_def (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (a : ℝ) (K : Set ℝ) :
    AdmitsUniformSupershiftAt I φ a K =
      (Set.OrdConnected I ∧ Set.Icc (-1) 1 ⊆ I ∧
        (∀ x ∈ K, ContinuousOn (fun lam : ℝ ↦ φ lam x) I) ∧ IsCompact K ∧ a ∈ I ∧ 1 < |a| ∧
        ∃ (lam : ∀ n : ℕ, Fin (n + 1) → ℝ) (c : ∀ n : ℕ, Fin (n + 1) → ℂ),
          (∀ n j, lam n j ∈ Set.Icc (-1) 1) ∧
            TendstoUniformlyOn (fun n x ↦ supershiftApprox φ (lam n) (c n) x)
              (fun x ↦ φ a x) Filter.atTop K) := by rfl

@[simp, grind =]
theorem admitsUniformSupershiftAt_iff (I : Set ℝ) (φ : ℝ → ℝ → ℂ) (a : ℝ) (K : Set ℝ) :
    AdmitsUniformSupershiftAt I φ a K ↔
      Set.OrdConnected I ∧ Set.Icc (-1) 1 ⊆ I ∧
        (∀ x ∈ K, ContinuousOn (fun lam : ℝ ↦ φ lam x) I) ∧ IsCompact K ∧ a ∈ I ∧ 1 < |a| ∧
        ∃ (lam : ∀ n : ℕ, Fin (n + 1) → ℝ) (c : ∀ n : ℕ, Fin (n + 1) → ℂ),
          (∀ n j, lam n j ∈ Set.Icc (-1) 1) ∧
            TendstoUniformlyOn (fun n x ↦ supershiftApprox φ (lam n) (c n) x)
              (fun x ↦ φ a x) Filter.atTop K := by rfl

/-- Finite scaled entire supershift sum $f_n(x) = \sum_{j=0}^n Y_j G(h_j x)$. -/
noncomputable def entireSupershiftSum {n : ℕ} (G : ℂ → ℂ) (h : Fin (n + 1) → ℝ)
    (Y : Fin (n + 1) → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin (n + 1), Y j * G ((h j : ℂ) * (x : ℂ))

/-- Definitional expansion of `entireSupershiftSum`. -/
theorem entireSupershiftSum_def {n : ℕ} (G : ℂ → ℂ) (h : Fin (n + 1) → ℝ)
    (Y : Fin (n + 1) → ℂ) (x : ℝ) :
    entireSupershiftSum G h Y x = ∑ j : Fin (n + 1), Y j * G ((h j : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =]
theorem entireSupershiftSum_apply {n : ℕ} (G : ℂ → ℂ) (h : Fin (n + 1) → ℝ)
    (Y : Fin (n + 1) → ℂ) (x : ℝ) :
    entireSupershiftSum G h Y x = ∑ j : Fin (n + 1), Y j * G ((h j : ℂ) * (x : ℂ)) := by rfl

/-- Identification of `entireSupershiftSum G h Y` with `supershiftApprox` for
$\varphi(\lambda, x) = G(\lambda x)$. -/
theorem entireSupershiftSum_eq_supershiftApprox {n : ℕ} (G : ℂ → ℂ) (h : Fin (n + 1) → ℝ)
    (Y : Fin (n + 1) → ℂ) (x : ℝ) :
    entireSupershiftSum G h Y x =
      supershiftApprox (fun lam y ↦ G ((lam : ℂ) * (y : ℂ))) h Y x := by rfl

/-- Lagrange-weighted entire supershift function
$f_n(x) = \sum_{j=0}^n \left(\prod_{k \neq j} \frac{h_k - a}{h_k - h_j}\right) G(h_j x)$. -/
noncomputable def lagrangeSupershiftFun {n : ℕ} (G : ℂ → ℂ) (h : Fin (n + 1) → ℝ)
    (a x : ℝ) : ℂ :=
  entireSupershiftSum G h (fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ)) x

/-- Definitional expansion of `lagrangeSupershiftFun`. -/
theorem lagrangeSupershiftFun_def {n : ℕ} (G : ℂ → ℂ) (h : Fin (n + 1) → ℝ) (a x : ℝ) :
    lagrangeSupershiftFun G h a x =
      entireSupershiftSum G h (fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ)) x := by rfl

@[simp, grind =]
theorem lagrangeSupershiftFun_apply {n : ℕ} (G : ℂ → ℂ) (h : Fin (n + 1) → ℝ) (a x : ℝ) :
    lagrangeSupershiftFun G h a x =
      entireSupershiftSum G h (fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ)) x := by rfl

/-- Canonical strictly decreasing band-limited nodes $1 - \frac{2j}{n + 1} \in [-1, 1]$, pairwise
distinct for every $n \in \mathbb{N}$ (including $n = 0$). -/
noncomputable def canonicalBandNodes (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  1 - 2 * (j : ℝ) / ((n + 1 : ℕ) : ℝ)

/-- Definitional expansion of `canonicalBandNodes`. -/
theorem canonicalBandNodes_def (n : ℕ) (j : Fin (n + 1)) :
    canonicalBandNodes n j = 1 - 2 * (j : ℝ) / ((n + 1 : ℕ) : ℝ) := by rfl

@[simp, grind =]
theorem canonicalBandNodes_apply (n : ℕ) (j : Fin (n + 1)) :
    canonicalBandNodes n j = 1 - 2 * (j : ℝ) / ((n + 1 : ℕ) : ℝ) := by rfl

end Papers.arxiv_2101_06416
end
