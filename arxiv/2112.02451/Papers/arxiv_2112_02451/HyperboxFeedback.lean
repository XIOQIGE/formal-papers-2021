module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horacio Leyva, B. Aguirre-Hernández, Jesús
   F. Espinoza, "Stabilization of affine systems with polytopic control value sets",
   arXiv:2112.02451 (arXiv:2112.02451v2), https://arxiv.org/abs/2112.02451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2112_02451.LyapunovStabilization

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Explicit Decentralized Asymmetric-Hyperbox Feedback Synthesis

Formalization under standard Lean axioms of the explicit decentralized asymmetric-hyperbox
feedback design from `arXiv:2112.02451v2` (Section 2.3 and the drift-scaling inequality of
Section 3):

1. **Hyperbox directional gain and optimal vertex**: `leyvaCoordTerm`, `leyvaBetaR`,
   `leyvaOptimalVertex`, `neg_leyvaBetaR_le_inner_of_mem_box`, `sInf_box_eq_sub_leyvaBetaR`,
   `isCLF_box_iff`, and equivalence between `HasHyperboxSmallControl` and `HasSCP`.
2. **Explicit smooth-switching hyperbox feedback controller**: `leyvaLambda`, `leyvaTau`,
   `leyvaRho`, and `leyvaHyperboxControl`, with box bounds (`leyvaHyperboxControl_mem_box`),
   vanishing at the origin (`leyvaHyperboxControl_zero`), strict closed-loop Lyapunov decrease
   (`lieDeriv_leyvaHyperboxControl_neg`), drift-scaling inequality
   (`scaled_drift_inner_neg_of_neg`), and global continuity on $\mathbb{R}^n$
   (`continuous_leyvaHyperboxControl`).

## Main declarations

* `Papers.arxiv_2112_02451.leyvaCoordTerm`, `Papers.arxiv_2112_02451.leyvaBetaR`,
  `Papers.arxiv_2112_02451.leyvaOptimalVertex`, `Papers.arxiv_2112_02451.leyvaLambda`,
  `Papers.arxiv_2112_02451.leyvaTau`, `Papers.arxiv_2112_02451.leyvaRho`,
  `Papers.arxiv_2112_02451.leyvaHyperboxControl`,
  `Papers.arxiv_2112_02451.HasHyperboxSmallControl`.
* `Papers.arxiv_2112_02451.sInf_box_eq_sub_leyvaBetaR`,
  `Papers.arxiv_2112_02451.isCLF_box_iff`,
  `Papers.arxiv_2112_02451.leyvaHyperboxControl_mem_box`,
  `Papers.arxiv_2112_02451.lieDeriv_leyvaHyperboxControl_neg`,
  `Papers.arxiv_2112_02451.scaled_drift_inner_neg_of_neg`,
  `Papers.arxiv_2112_02451.continuous_leyvaHyperboxControl`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.02451v2`):

* Section 2.3, Eqs. (4)–(5) (lines 216–247):
  `leyvaCoordTerm`, `leyvaBetaR`, `leyvaOptimalVertex`, `leyvaLambda`, `leyvaTau`, `leyvaRho`,
  `leyvaHyperboxControl`, `HasHyperboxSmallControl`, `leyvaHyperboxControl_mem_box`,
  `leyvaHyperboxControl_zero`, `lieDeriv_leyvaHyperboxControl_neg`,
  `continuous_leyvaHyperboxControl`.
* Section 3, drift-scaling inequality (lines 295–307, 332–336):
  `scaled_drift_inner_neg_of_neg`.

## Formalization Notes

* **Asymmetric hyperbox minimization radius (`arXiv:2112.02451v2`, Section 2.2 lines 204–207 and
  Section 4 lines 433–439, 458–462, 519–525)**: On an asymmetric hyperbox
  $H = \prod_{i=1}^m [-r_i^-, r_i^+]$ with $r_i^- \neq r_i^+$, the directional radius
  $r_i(u_i) = r_i^+$ ($u_i \ge 0$), $r_i^-$ ($u_i \le 0$) describes the Minkowski gauge of $H$,
  whereas minimizing $b_i u_i$ over $u_i \in [-r_i^-, r_i^+]$ selects the opposite bound
  $\overline{\omega}_i(b) = -r_i^-$ when $b_i > 0$ and $\overline{\omega}_i(b) = +r_i^+$ when
  $b_i < 0$, yielding $\min_{u \in H} (a + \langle b, u \rangle) = a - \sum_{i=1}^m (\max(0, b_i)
  r_i^- + \max(0, -b_i) r_i^+)$. `leyvaCoordTerm` and `leyvaOptimalVertex` use this minimizing
  assignment so that `sInf_box_eq_sub_leyvaBetaR` and `isCLF_box_iff` hold for all asymmetric
  bounds.
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2112_02451

section LeyvaHyperbox

/-! ### 1. Hyperbox Control Definitions and Small-Control Equivalence -/

/-- Asymmetric coordinate directional term $q_i(b) := \max(0, b_i) r_i^- + \max(0, -b_i) r_i^+$
giving $-\min_{u_i \in [-r_i^-, r_i^+]} b_i u_i$. -/
noncomputable def leyvaCoordTerm {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  max 0 (b i) * rNeg i + max 0 (-b i) * rPos i

/-- Definitional equality for `leyvaCoordTerm`. -/
@[grind =]
theorem leyvaCoordTerm_def {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    leyvaCoordTerm rNeg rPos b i = max 0 (b i) * rNeg i + max 0 (-b i) * rPos i := by rfl

/-- Directional $\ell^1$-weighted control gain $|\beta| r := \sum_{i=1}^m q_i(b)$ on the asymmetric
hyperbox $\prod_{i=1}^m [-r_i^-, r_i^+]$. -/
noncomputable def leyvaBetaR {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, leyvaCoordTerm rNeg rPos b i

/-- Definitional equality for `leyvaBetaR`. -/
@[grind =]
theorem leyvaBetaR_def {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    leyvaBetaR rNeg rPos b = ∑ i : Fin m, leyvaCoordTerm rNeg rPos b i := by rfl

/-- Optimal discontinuous bang-bang control $\overline{\omega}(b)$ minimizing $\langle b, u \rangle$
over the asymmetric hyperbox $\prod_{i=1}^m [-r_i^-, r_i^+]$ (taking $0$ on inactive coordinates
$b_i = 0$). -/
noncomputable def leyvaOptimalVertex {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm
    (fun i ↦ if 0 < b i then -rNeg i else if b i < 0 then rPos i else 0)

/-- Definitional equality for `leyvaOptimalVertex`. -/
theorem leyvaOptimalVertex_def {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    leyvaOptimalVertex rNeg rPos b = (WithLp.equiv 2 (Fin m → ℝ)).symm
      (fun i ↦ if 0 < b i then -rNeg i else if b i < 0 then rPos i else 0) := by rfl

@[simp, grind =]
theorem leyvaOptimalVertex_apply {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    leyvaOptimalVertex rNeg rPos b i =
      if 0 < b i then -rNeg i else if b i < 0 then rPos i else 0 := by rfl

/-- Stability margin factor $\lambda(a, S) := 1 - \frac{|a| + a}{2 S}$. -/
noncomputable def leyvaLambda (a S : ℝ) : ℝ :=
  1 - (|a| + a) / (2 * S)

/-- Definitional equality for `leyvaLambda`. -/
@[grind =]
theorem leyvaLambda_def (a S : ℝ) :
    leyvaLambda a S = 1 - (|a| + a) / (2 * S) := by rfl

/-- Nonpositive exponent function $\tau_i^\varepsilon := m \frac{\ln \lambda}{\lambda} -
\varepsilon q_i$ when $S > 0$, and $0$ otherwise. -/
noncomputable def leyvaTau (m : ℕ) (ε a S q_i : ℝ) : ℝ :=
  if 0 < S then (m : ℝ) * (Real.log (leyvaLambda a S) / leyvaLambda a S) - ε * q_i else 0

/-- Definitional equality for `leyvaTau`. -/
@[grind =]
theorem leyvaTau_def (m : ℕ) (ε a S q_i : ℝ) :
    leyvaTau m ε a S q_i =
      if 0 < S then (m : ℝ) * (Real.log (leyvaLambda a S) / leyvaLambda a S) - ε * q_i else 0 :=
  by rfl

/-- Decentralized regulating factor $\varrho_i^\varepsilon \in [0, 1]$ smoothing the bang-bang
optimal control across switching hyperplanes $q_i = 0$. -/
noncomputable def leyvaRho (m : ℕ) (ε a S q_i : ℝ) : ℝ :=
  if 0 < q_i then
    1 - (1 - ((|a| + a) / (2 * S)) * (q_i / S)) * Real.exp (leyvaTau m ε a S q_i * (q_i / S))
  else 0

/-- Definitional equality for `leyvaRho`. -/
@[grind =]
theorem leyvaRho_def (m : ℕ) (ε a S q_i : ℝ) :
    leyvaRho m ε a S q_i =
      if 0 < q_i then
        1 - (1 - ((|a| + a) / (2 * S)) * (q_i / S)) * Real.exp (leyvaTau m ε a S q_i * (q_i / S))
      else 0 := by rfl

/-- Explicit decentralized continuous hyperbox feedback controller $u^\varepsilon(x)$ of
Leyva–Solís-Daun–Suárez. -/
noncomputable def leyvaHyperboxControl {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i ↦
    leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
      (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) *
      leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i)

/-- Definitional equality for `leyvaHyperboxControl`. -/
theorem leyvaHyperboxControl_def {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    leyvaHyperboxControl rNeg rPos f G V ε x =
      (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i ↦
        leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
          (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) *
          leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i) := by rfl

@[simp, grind =]
theorem leyvaHyperboxControl_apply {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    leyvaHyperboxControl rNeg rPos f G V ε x i =
      leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
        (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) *
        leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i := by rfl

/-- Asymmetric hyperbox small control property: for every $\eta > 0$ there exists $\delta > 0$ such
that $a(x) < \eta\, |\beta(x)| r$ whenever $0 < \|x\| < \delta$. -/
def HasHyperboxSmallControl {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ x, 0 < ‖x‖ → ‖x‖ < δ →
    driftLieDeriv f V x < η * leyvaBetaR rNeg rPos (inputLieDeriv G V x)

/-- Definitional equality for `HasHyperboxSmallControl`. -/
theorem hasHyperboxSmallControl_def {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasHyperboxSmallControl rNeg rPos f G V = (∀ η > 0, ∃ δ > 0, ∀ x, 0 < ‖x‖ → ‖x‖ < δ →
      driftLieDeriv f V x < η * leyvaBetaR rNeg rPos (inputLieDeriv G V x)) := by rfl

@[simp, grind =]
theorem hasHyperboxSmallControl_iff {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasHyperboxSmallControl rNeg rPos f G V ↔ ∀ η > 0, ∃ δ > 0, ∀ x, 0 < ‖x‖ → ‖x‖ < δ →
      driftLieDeriv f V x < η * leyvaBetaR rNeg rPos (inputLieDeriv G V x) := by exact Iff.rfl

/-- Nonnegativity of `leyvaCoordTerm` for nonnegative directional bounds. -/
theorem leyvaCoordTerm_nonneg {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 ≤ leyvaCoordTerm rNeg rPos b i :=
  add_nonneg (mul_nonneg (le_max_left 0 _) (hrNeg i)) (mul_nonneg (le_max_left 0 _) (hrPos i))

/-- Nonnegativity of `leyvaBetaR` for nonnegative directional bounds. -/
theorem leyvaBetaR_nonneg {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    (b : EuclideanSpace ℝ (Fin m)) :
    0 ≤ leyvaBetaR rNeg rPos b :=
  Finset.sum_nonneg fun i _ ↦ leyvaCoordTerm_nonneg hrNeg hrPos b i

/-- Each `leyvaCoordTerm rNeg rPos b i` is bounded above by `leyvaBetaR rNeg rPos b`. -/
theorem leyvaCoordTerm_le_leyvaBetaR {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ j, 0 ≤ rNeg j) (hrPos : ∀ j, 0 ≤ rPos j)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    leyvaCoordTerm rNeg rPos b i ≤ leyvaBetaR rNeg rPos b :=
  Finset.single_le_sum (fun j _ ↦ leyvaCoordTerm_nonneg hrNeg hrPos b j) (Finset.mem_univ i)

/-- Under positive directional bounds, `0 < leyvaCoordTerm rNeg rPos b i` iff `b i ≠ 0`. -/
theorem leyvaCoordTerm_pos_iff {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 < leyvaCoordTerm rNeg rPos b i ↔ b i ≠ 0 := by
  rw [leyvaCoordTerm_def]
  rcases lt_trichotomy (b i) 0 with hlt | heq | hgt
  · have h1 : max 0 (b i) = 0 := max_eq_left hlt.le
    have h2 : max 0 (-b i) = -b i := max_eq_right (neg_nonneg.mpr hlt.le)
    rw [h1, h2, zero_mul, zero_add]
    exact ⟨fun _ ↦ hlt.ne, fun _ ↦ mul_pos (neg_pos.mpr hlt) (hrPos i)⟩
  · simp [heq]
  · have h1 : max 0 (b i) = b i := max_eq_right hgt.le
    have h2 : max 0 (-b i) = 0 := max_eq_left (neg_nonpos.mpr hgt.le)
    rw [h1, h2, zero_mul, add_zero]
    exact ⟨fun _ ↦ hgt.ne', fun _ ↦ mul_pos hgt (hrNeg i)⟩

/-- Under positive directional bounds, `leyvaCoordTerm rNeg rPos b i = 0` iff `b i = 0`. -/
theorem leyvaCoordTerm_eq_zero_iff {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    leyvaCoordTerm rNeg rPos b i = 0 ↔ b i = 0 := by
  have hnn := leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) b i
  rw [← not_iff_not, ← ne_eq, ← lt_iff_le_and_ne.trans ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hnn, h.symm⟩⟩]
  exact leyvaCoordTerm_pos_iff hrNeg hrPos b i

@[simp]
theorem leyvaCoordTerm_zero {m : ℕ} (rNeg rPos : Fin m → ℝ) (i : Fin m) :
    leyvaCoordTerm rNeg rPos 0 i = 0 := by
  simp [leyvaCoordTerm_def]

@[simp]
theorem leyvaBetaR_zero {m : ℕ} (rNeg rPos : Fin m → ℝ) :
    leyvaBetaR rNeg rPos 0 = 0 := by
  simp [leyvaBetaR_def]

/-- Under positive directional bounds, `0 < leyvaBetaR rNeg rPos b` iff `b ≠ 0`. -/
theorem leyvaBetaR_pos_iff {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    (b : EuclideanSpace ℝ (Fin m)) :
    0 < leyvaBetaR rNeg rPos b ↔ b ≠ 0 := by
  constructor
  · intro hpos h0; rw [h0, leyvaBetaR_zero] at hpos; exact lt_irrefl 0 hpos
  · intro hne
    have hex : ∃ i : Fin m, b i ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; ext i; simpa using hall i
    obtain ⟨i, hi⟩ := hex
    exact lt_of_lt_of_le ((leyvaCoordTerm_pos_iff hrNeg hrPos b i).mpr hi)
      (leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) b i)

/-- Continuity of `b ↦ leyvaCoordTerm rNeg rPos b i`. -/
theorem continuous_leyvaCoordTerm {m : ℕ} (rNeg rPos : Fin m → ℝ) (i : Fin m) :
    Continuous (fun b : EuclideanSpace ℝ (Fin m) ↦ leyvaCoordTerm rNeg rPos b i) := by
  have hbi : Continuous (fun b : EuclideanSpace ℝ (Fin m) ↦ b i) := PiLp.continuous_apply 2 _ i
  exact ((continuous_const.max hbi).mul continuous_const).add
    ((continuous_const.max hbi.neg).mul continuous_const)

/-- Continuity of `leyvaBetaR rNeg rPos`. -/
theorem continuous_leyvaBetaR {m : ℕ} (rNeg rPos : Fin m → ℝ) :
    Continuous (leyvaBetaR rNeg rPos) :=
  continuous_finsetSum _ fun i _ ↦ continuous_leyvaCoordTerm rNeg rPos i

/-- Exact coordinate product identity $b_i \, \overline{\omega}_i(b) = -q_i(b)$. -/
theorem mul_leyvaOptimalVertex_apply {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    b i * leyvaOptimalVertex rNeg rPos b i = -leyvaCoordTerm rNeg rPos b i := by
  rw [leyvaOptimalVertex_apply, leyvaCoordTerm_def]
  rcases lt_trichotomy (b i) 0 with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hlt.not_gt h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
      max_eq_left hlt.le, max_eq_right (neg_nonneg.mpr hlt.le)]
    ring
  · simp [heq]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim),
      max_eq_right hgt.le, max_eq_left (neg_nonpos.mpr hgt.le)]
    ring

/-- Inner product identity $\langle b, \overline{\omega}(b) \rangle_{\mathbb{R}} = -|\beta| r$. -/
theorem inner_leyvaOptimalVertex {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ⟪b, leyvaOptimalVertex rNeg rPos b⟫ = -leyvaBetaR rNeg rPos b := by
  rw [PiLp.inner_apply, leyvaBetaR_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm, mul_leyvaOptimalVertex_apply]

/-- For nonnegative bounds, `leyvaOptimalVertex rNeg rPos b` lies in the hyperbox
$\prod_{i=1}^m [-r_i^-, r_i^+]$. -/
theorem leyvaOptimalVertex_mem_box {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    -rNeg i ≤ leyvaOptimalVertex rNeg rPos b i ∧ leyvaOptimalVertex rNeg rPos b i ≤ rPos i := by
  rw [leyvaOptimalVertex_apply]
  split_ifs with h1 h2
  · exact ⟨le_rfl, by linarith [hrNeg i, hrPos i]⟩
  · exact ⟨by linarith [hrNeg i, hrPos i], le_rfl⟩
  · exact ⟨neg_nonpos.mpr (hrNeg i), hrPos i⟩

/-- Whenever `b ≠ 0` and bounds are positive, `leyvaOptimalVertex rNeg rPos b` lies outside the
topological interior of the hyperbox $\prod_{i=1}^m [-r_i^-, r_i^+]$. -/
theorem leyvaOptimalVertex_not_mem_interior_box {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (b : EuclideanSpace ℝ (Fin m)) (hb : b ≠ 0) :
    leyvaOptimalVertex rNeg rPos b ∉
      interior {u : EuclideanSpace ℝ (Fin m) | ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i} := by
  intro hmem
  have hex : ∃ i : Fin m, b i ≠ 0 := by
    by_contra hall; push Not at hall; apply hb; ext i; simpa using hall i
  obtain ⟨i, hbi⟩ := hex
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
  rcases lt_or_gt_of_ne hbi with hlt | hgt
  · have hωi : leyvaOptimalVertex rNeg rPos b i = rPos i := by
      rw [leyvaOptimalVertex_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ (hlt.not_gt h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    let z : EuclideanSpace ℝ (Fin m) :=
      leyvaOptimalVertex rNeg rPos b + (δ / 2) • EuclideanSpace.single i (1 : ℝ)
    have hz_ball : z ∈ ball (leyvaOptimalVertex rNeg rPos b) δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hδ).le, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hδ
    have hz_le : z i ≤ rPos i := (hball hz_ball i).2
    have hzi : z i = rPos i + δ / 2 := by
      have hz0 : z i = leyvaOptimalVertex rNeg rPos b i + (δ / 2) *
          (EuclideanSpace.single i (1 : ℝ) i) := by rfl
      rw [hz0, hωi, show EuclideanSpace.single i (1 : ℝ) i = 1 by simp, mul_one]
    linarith
  · have hωi : leyvaOptimalVertex rNeg rPos b i = -rNeg i := by
      rw [leyvaOptimalVertex_apply]
      exact ite_eq_left_iff.mpr fun h ↦ (h hgt).elim
    let z : EuclideanSpace ℝ (Fin m) :=
      leyvaOptimalVertex rNeg rPos b - (δ / 2) • EuclideanSpace.single i (1 : ℝ)
    have hz_ball : z ∈ ball (leyvaOptimalVertex rNeg rPos b) δ := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (half_pos hδ).le, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hδ
    have hz_ge : -rNeg i ≤ z i := (hball hz_ball i).1
    have hzi : z i = -rNeg i - δ / 2 := by
      have hz0 : z i = leyvaOptimalVertex rNeg rPos b i - (δ / 2) *
          (EuclideanSpace.single i (1 : ℝ) i) := by rfl
      rw [hz0, hωi, show EuclideanSpace.single i (1 : ℝ) i = 1 by simp, mul_one]
    linarith

/-- Lower bound $\langle b, u \rangle_{\mathbb{R}} \ge -|\beta| r$ for every $u$ in the hyperbox
$\prod_{i=1}^m [-r_i^-, r_i^+]$. -/
theorem neg_leyvaBetaR_le_inner_of_mem_box {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (b u : EuclideanSpace ℝ (Fin m))
    (hu : ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i) :
    -leyvaBetaR rNeg rPos b ≤ ⟪b, u⟫ := by
  rw [PiLp.inner_apply, leyvaBetaR_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, leyvaCoordTerm_def]
  rcases le_or_gt 0 (b i) with hge | hlt
  · rw [max_eq_right hge, max_eq_left (neg_nonpos.mpr hge), zero_mul, add_zero]
    nlinarith [(hu i).1]
  · rw [max_eq_left hlt.le, max_eq_right (neg_nonneg.mpr hlt.le), zero_mul, zero_add]
    nlinarith [(hu i).2]

/-- Exact affine minimization formula over the asymmetric hyperbox:
$\inf_{u \in H} (a + \langle b, u \rangle_{\mathbb{R}}) = a - |\beta| r$. -/
theorem sInf_box_eq_sub_leyvaBetaR {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    sInf ((fun u ↦ a + ⟪b, u⟫) '' {u | ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i}) =
      a - leyvaBetaR rNeg rPos b := by
  let H : Set (EuclideanSpace ℝ (Fin m)) := {u | ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i}
  have hω_mem : leyvaOptimalVertex rNeg rPos b ∈ H := leyvaOptimalVertex_mem_box hrNeg hrPos b
  have hne : ((fun u ↦ a + ⟪b, u⟫) '' H).Nonempty := ⟨_, mem_image_of_mem _ hω_mem⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    linarith [neg_leyvaBetaR_le_inner_of_mem_box b u hu]
  · intro w hw
    refine ⟨a + ⟪b, leyvaOptimalVertex rNeg rPos b⟫, mem_image_of_mem _ hω_mem, ?_⟩
    rw [inner_leyvaOptimalVertex]; linarith

/-- Equivalence between `IsCLF` on the asymmetric hyperbox $\prod_{i=1}^m [-r_i^-, r_i^+]$ and the
explicit scalar condition $a(x) - |\beta(x)| r < 0$ for all $x \neq 0$. -/
theorem isCLF_box_iff {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsCLF f G {u | ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i} V ↔
      ∀ x ≠ 0, driftLieDeriv f V x - leyvaBetaR rNeg rPos (inputLieDeriv G V x) < 0 := by
  rw [isCLF_iff]
  constructor
  · intro hclf x hx
    obtain ⟨u, hu, hlt⟩ := hclf x hx
    linarith [neg_leyvaBetaR_le_inner_of_mem_box (inputLieDeriv G V x) u hu]
  · intro h x hx
    refine ⟨leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x),
      leyvaOptimalVertex_mem_box hrNeg hrPos (inputLieDeriv G V x), ?_⟩
    rw [inner_leyvaOptimalVertex]
    linarith [h x hx]

/-- `HasSCP` for any positively homogeneous gauge $\varphi$ whose unit sublevel set lies in the
hyperbox $\prod_{i=1}^m [-r_i^-, r_i^+]$ implies `HasHyperboxSmallControl`. -/
theorem hasHyperboxSmallControl_of_hasSCP {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpos_hom : ∀ c > (0 : ℝ), ∀ u, φ (c • u) = c * φ u)
    (hsub : ∀ u, φ u ≤ 1 → ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i)
    (hscp : HasSCP f G φ V) :
    HasHyperboxSmallControl rNeg rPos f G V := by
  rw [hasSCP_iff] at hscp
  intro η hη
  obtain ⟨δ, hδ, h⟩ := hscp η hη
  refine ⟨δ, hδ, fun x hx0 hxd ↦ ?_⟩
  obtain ⟨u, huφ, hlt⟩ := h x hx0 hxd
  have hinv_mem : ∀ i, -rNeg i ≤ (η⁻¹ • u) i ∧ (η⁻¹ • u) i ≤ rPos i := by
    refine hsub (η⁻¹ • u) ?_
    rw [hpos_hom η⁻¹ (inv_pos.mpr hη) u]
    exact (inv_mul_le_iff₀ hη).mpr (by linarith)
  have hinner_scaled := neg_leyvaBetaR_le_inner_of_mem_box (inputLieDeriv G V x) (η⁻¹ • u) hinv_mem
  rw [inner_smul_right] at hinner_scaled
  have hinner : -(η * leyvaBetaR rNeg rPos (inputLieDeriv G V x)) ≤ ⟪inputLieDeriv G V x, u⟫ := by
    have hm := mul_le_mul_of_nonneg_left hinner_scaled hη.le
    have hcancel : η * (η⁻¹ * ⟪inputLieDeriv G V x, u⟫) = ⟪inputLieDeriv G V x, u⟫ := by
      rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
    linarith
  linarith

/-- Conversely, `HasHyperboxSmallControl` implies `HasSCP` for any positively homogeneous gauge
$\varphi$ bounded by $C > 0$ on the hyperbox $\prod_{i=1}^m [-r_i^-, r_i^+]$. -/
theorem hasSCP_of_hasHyperboxSmallControl {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hpos_hom : ∀ c > (0 : ℝ), ∀ u, φ (c • u) = c * φ u)
    (hbound : ∀ u, (∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i) → φ u ≤ C)
    (hscp : HasHyperboxSmallControl rNeg rPos f G V) :
    HasSCP f G φ V := by
  rw [hasSCP_iff]
  intro ε hε
  let η : ℝ := ε / (2 * C)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, h⟩ := hscp η hη
  refine ⟨δ, hδ, fun x hx0 hxd ↦ ?_⟩
  let ω := leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x)
  refine ⟨η • ω, ?_, ?_⟩
  · rw [hpos_hom η hη ω]
    have hωC : φ ω ≤ C := hbound ω (leyvaOptimalVertex_mem_box hrNeg hrPos _)
    have hle : η * φ ω ≤ ε / 2 := by
      have hm := mul_le_mul_of_nonneg_left hωC hη.le
      have hc : η * C = ε / 2 := by dsimp [η]; field_simp [hC.ne']
      linarith
    linarith
  · rw [inner_smul_right, inner_leyvaOptimalVertex]
    linarith [h x hx0 hxd]

/-- Sufficient limit criterion for `HasHyperboxSmallControl`: if $a(x) / |\beta(x)| r \to 0$ along
$x \to 0$ ($x \neq 0$) and the hyperbox CLF inequality holds, then `HasHyperboxSmallControl`
holds. -/
theorem hasHyperboxSmallControl_of_tendsto_div_zero {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hclf : ∀ x ≠ 0, driftLieDeriv f V x - leyvaBetaR rNeg rPos (inputLieDeriv G V x) < 0)
    (hlim : Tendsto
      (fun x ↦ driftLieDeriv f V x / leyvaBetaR rNeg rPos (inputLieDeriv G V x))
      (𝓝[≠] 0) (𝓝 0)) :
    HasHyperboxSmallControl rNeg rPos f G V := by
  intro η hη
  have hev : ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin n)),
      dist (driftLieDeriv f V x / leyvaBetaR rNeg rPos (inputLieDeriv G V x)) 0 < η :=
    hlim.eventually (Metric.ball_mem_nhds 0 hη)
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun x hx0 hxd ↦ ?_⟩
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx0
  have hd : dist (driftLieDeriv f V x / leyvaBetaR rNeg rPos (inputLieDeriv G V x)) 0 < η :=
    hball (by rwa [dist_zero_right]) hx_ne
  rw [Real.dist_0_eq_abs] at hd
  have hS_nn := leyvaBetaR_nonneg hrNeg hrPos (inputLieDeriv G V x)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0, mul_zero]; linarith [hclf x hx_ne]
  · exact (div_lt_iff₀ hS_pos).mp ((le_abs_self _).trans_lt hd)

/-! ### 2. Bounds on `leyvaLambda`, `leyvaTau`, `leyvaRho`, and Strict Lyapunov Decrease -/

private lemma abs_add_self_div_two (a : ℝ) : (|a| + a) / 2 = max 0 a := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha, max_eq_right ha]; ring
  · rw [abs_of_neg ha, max_eq_left ha.le]; ring

private lemma abs_add_self_div_two_mul (a S : ℝ) : (|a| + a) / (2 * S) = max 0 a / S := by
  rw [show (|a| + a) / (2 * S) = ((|a| + a) / 2) / S by ring, abs_add_self_div_two]

private lemma leyvaLambda_eq_one_sub_max_div (a S : ℝ) :
    leyvaLambda a S = 1 - max 0 a / S := by
  rw [leyvaLambda_def, abs_add_self_div_two_mul]

/-- When $0 < S$ and $a < S$, the margin factor satisfies $0 < \lambda(a, S) \le 1$. -/
theorem leyvaLambda_pos_and_le_one {a S : ℝ} (hS : 0 < S) (haS : a < S) :
    0 < leyvaLambda a S ∧ leyvaLambda a S ≤ 1 := by
  rw [leyvaLambda_eq_one_sub_max_div]
  have hnn : 0 ≤ max 0 a / S := div_nonneg (le_max_left 0 a) hS.le
  have hlt : max 0 a / S < 1 := (div_lt_one hS).mpr (max_lt hS haS)
  exact ⟨by linarith, by linarith⟩

/-- When $a \le S$ and $\varepsilon, q_i \ge 0$, we have $\tau_i^\varepsilon \le 0$. -/
theorem leyvaTau_nonpos (m : ℕ) {ε a S q_i : ℝ}
    (hε : 0 ≤ ε) (hq : 0 ≤ q_i) (haS : a ≤ S) :
    leyvaTau m ε a S q_i ≤ 0 := by
  rw [leyvaTau_def]
  split_ifs with hS
  · rcases eq_or_lt_of_le haS with rfl | hlt
    · have hlam0 : leyvaLambda a a = 0 := by
        rw [leyvaLambda_eq_one_sub_max_div, max_eq_right hS.le, div_self hS.ne', sub_self]
      rw [hlam0, Real.log_zero, zero_div, mul_zero, zero_sub]
      nlinarith
    · obtain ⟨hlam_pos, hlam_le⟩ := leyvaLambda_pos_and_le_one hS hlt
      have hlog_le : Real.log (leyvaLambda a S) ≤ 0 := Real.log_nonpos hlam_pos.le hlam_le
      have hdiv_le : Real.log (leyvaLambda a S) / leyvaLambda a S ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlog_le hlam_pos.le
      have hmul_le : (m : ℝ) * (Real.log (leyvaLambda a S) / leyvaLambda a S) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hdiv_le
      nlinarith
  · exact le_rfl

/-- Strict negativity $\tau_i^\varepsilon < 0$ when $\varepsilon > 0$, $0 < q_i \le S$, and
$a \le S$. -/
theorem leyvaTau_neg (m : ℕ) {ε a S q_i : ℝ}
    (hε : 0 < ε) (hq : 0 < q_i) (hqS : q_i ≤ S) (haS : a ≤ S) :
    leyvaTau m ε a S q_i < 0 := by
  have hS : 0 < S := lt_of_lt_of_le hq hqS
  have h0 : leyvaTau m 0 a S q_i ≤ 0 := leyvaTau_nonpos m le_rfl hq.le haS
  rw [leyvaTau_def, ite_eq_left_iff.mpr (fun h ↦ (h hS).elim)] at h0 ⊢
  rw [zero_mul, sub_zero] at h0
  nlinarith

/-- `leyvaRho` vanishes whenever `q_i ≤ 0`. -/
theorem leyvaRho_eq_zero_of_nonpos (m : ℕ) (ε a S : ℝ) {q_i : ℝ} (hq : q_i ≤ 0) :
    leyvaRho m ε a S q_i = 0 := by
  rw [leyvaRho_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hq h).elim)]

/-- When $\varepsilon > 0$, $0 < q_i \le S$, and $a < S$, we have
$0 < \varrho_i^\varepsilon < 1$. -/
theorem leyvaRho_pos_and_lt_one (m : ℕ) {ε a S q_i : ℝ}
    (hε : 0 < ε) (hq : 0 < q_i) (hqS : q_i ≤ S) (haS : a < S) :
    0 < leyvaRho m ε a S q_i ∧ leyvaRho m ε a S q_i < 1 := by
  have hS : 0 < S := lt_of_lt_of_le hq hqS
  rw [leyvaRho_def, ite_eq_left_iff.mpr (fun h ↦ (h hq).elim), abs_add_self_div_two_mul]
  have hθ_pos : 0 < q_i / S := div_pos hq hS
  have hθ_le : q_i / S ≤ 1 := (div_le_one hS).mpr hqS
  have hα_nn : 0 ≤ max 0 a / S := div_nonneg (le_max_left 0 a) hS.le
  have hα_lt : max 0 a / S < 1 := (div_lt_one hS).mpr (max_lt hS haS)
  have hprod_lt : (max 0 a / S) * (q_i / S) < 1 := by nlinarith
  have h1_pos : 0 < 1 - (max 0 a / S) * (q_i / S) := by linarith
  have h1_le : 1 - (max 0 a / S) * (q_i / S) ≤ 1 := by nlinarith
  have hτ_neg : leyvaTau m ε a S q_i < 0 := leyvaTau_neg m hε hq hqS haS.le
  have hexp_pos : 0 < Real.exp (leyvaTau m ε a S q_i * (q_i / S)) := Real.exp_pos _
  have hexp_lt : Real.exp (leyvaTau m ε a S q_i * (q_i / S)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hτ_neg hθ_pos)
  exact ⟨by nlinarith, by nlinarith⟩

/-- When $\varepsilon > 0$, $0 \le q_i \le S$, and $a \le S$, we have
$0 \le \varrho_i^\varepsilon \le 1$. -/
theorem leyvaRho_nonneg_and_le_one (m : ℕ) {ε a S q_i : ℝ}
    (hε : 0 < ε) (hq : 0 ≤ q_i) (hqS : q_i ≤ S) (haS : a ≤ S) :
    0 ≤ leyvaRho m ε a S q_i ∧ leyvaRho m ε a S q_i ≤ 1 := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [leyvaRho_eq_zero_of_nonpos m ε a S le_rfl]; exact ⟨le_rfl, zero_le_one⟩
  · rcases eq_or_lt_of_le haS with rfl | ha_lt
    · have hS : 0 < a := lt_of_lt_of_le hq_pos hqS
      rw [leyvaRho_def, ite_eq_left_iff.mpr (fun h ↦ (h hq_pos).elim),
        abs_add_self_div_two_mul, max_eq_right hS.le, div_self hS.ne', one_mul]
      have hθ_pos : 0 < q_i / a := div_pos hq_pos hS
      have hθ_le : q_i / a ≤ 1 := (div_le_one hS).mpr hqS
      have hτ_neg : leyvaTau m ε a a q_i < 0 := leyvaTau_neg m hε hq_pos hqS le_rfl
      have hexp_pos : 0 < Real.exp (leyvaTau m ε a a q_i * (q_i / a)) := Real.exp_pos _
      have hexp_lt : Real.exp (leyvaTau m ε a a q_i * (q_i / a)) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hτ_neg hθ_pos)
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hpos, hlt⟩ := leyvaRho_pos_and_lt_one m hε hq_pos hqS ha_lt
      exact ⟨hpos.le, hlt.le⟩

/-- Inner product identity for `leyvaHyperboxControl`:
$\langle \beta(x), u^\varepsilon(x) \rangle_{\mathbb{R}} =
-\sum_{i=1}^m q_i(x) \varrho_i^\varepsilon(x)$. -/
theorem inner_inputLieDeriv_leyvaHyperboxControl_eq {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪inputLieDeriv G V x, leyvaHyperboxControl rNeg rPos f G V ε x⟫ =
      -∑ i : Fin m,
        leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i *
          leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
            (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) := by
  rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, leyvaHyperboxControl_apply]
  have hm := mul_leyvaOptimalVertex_apply rNeg rPos (inputLieDeriv G V x) i
  linear_combination leyvaRho m ε (driftLieDeriv f V x)
    (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
    (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) * hm

/-- Box bounds and nonpositive control inner product for `leyvaHyperboxControl` at any state `x`
satisfying $a(x) \le |\beta(x)| r$. -/
theorem leyvaHyperboxControl_bounds_of_le {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : driftLieDeriv f V x ≤ leyvaBetaR rNeg rPos (inputLieDeriv G V x)) :
    (∀ i, 0 ≤ leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
        (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) ∧
      leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
        (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) ≤ 1) ∧
    (∀ i, -rNeg i ≤ leyvaHyperboxControl rNeg rPos f G V ε x i ∧
      leyvaHyperboxControl rNeg rPos f G V ε x i ≤ rPos i) ∧
    ⟪inputLieDeriv G V x, leyvaHyperboxControl rNeg rPos f G V ε x⟫ ≤ 0 := by
  have hrho : ∀ i,
      0 ≤ leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
        (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) ∧
      leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
        (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) ≤ 1 := fun i ↦
    leyvaRho_nonneg_and_le_one m hε
      (leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) _ i)
      (leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) _ i) hx
  refine ⟨hrho, fun i ↦ ?_, ?_⟩
  · rw [leyvaHyperboxControl_apply]
    obtain ⟨h0, h1⟩ := hrho i
    obtain ⟨hlo, hhi⟩ := leyvaOptimalVertex_mem_box
      (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (inputLieDeriv G V x) i
    exact ⟨by nlinarith [hrNeg i], by nlinarith [hrPos i]⟩
  · rw [inner_inputLieDeriv_leyvaHyperboxControl_eq, neg_nonpos]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) _ i) (hrho i).1

/-- Global hyperbox membership and nonpositive inner product for `leyvaHyperboxControl` for all
$x \in \mathbb{R}^n$ whenever the CLF condition holds on $\mathbb{R}^n \setminus \{0\}$ and
$a(0) \le |\beta(0)| r$ (automatic e.g. when $f(0) = 0$ or $V$ has a minimum at $0$). -/
theorem leyvaHyperboxControl_mem_box {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hclf : ∀ x ≠ 0, driftLieDeriv f V x - leyvaBetaR rNeg rPos (inputLieDeriv G V x) < 0)
    (h0 : driftLieDeriv f V 0 ≤ leyvaBetaR rNeg rPos (inputLieDeriv G V 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ i, -rNeg i ≤ leyvaHyperboxControl rNeg rPos f G V ε x i ∧
      leyvaHyperboxControl rNeg rPos f G V ε x i ≤ rPos i) ∧
    ⟪inputLieDeriv G V x, leyvaHyperboxControl rNeg rPos f G V ε x⟫ ≤ 0 := by
  have hx : driftLieDeriv f V x ≤ leyvaBetaR rNeg rPos (inputLieDeriv G V x) := by
    rcases eq_or_ne x 0 with rfl | hne
    · exact h0
    · linarith [hclf x hne]
  exact (leyvaHyperboxControl_bounds_of_le hrNeg hrPos hε hx).2

/-- Vanishing at the origin: if `V` is differentiable at `0` with `V 0 = 0` and `0 ≤ V` everywhere,
then `leyvaHyperboxControl rNeg rPos f G V ε 0 = 0`. -/
theorem leyvaHyperboxControl_zero {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (ε : ℝ)
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0) (hVnn : ∀ x, 0 ≤ V x) :
    leyvaHyperboxControl rNeg rPos f G V ε 0 = 0 := by
  ext i
  rw [leyvaHyperboxControl_apply, inputLieDeriv_zero_of_nonneg G hV hV0 hVnn,
    leyvaCoordTerm_zero, leyvaRho_eq_zero_of_nonpos m ε _ _ le_rfl, zero_mul, PiLp.zero_apply]

/-- **Strict Lyapunov decrease of Leyva's hyperbox controller**: under the hyperbox CLF inequality
$a(x) - |\beta(x)| r < 0$ ($x \neq 0$) and $\varepsilon > 0$, the closed-loop Lie derivative
satisfies $a(x) + \langle \beta(x), u^\varepsilon(x) \rangle_{\mathbb{R}} < 0$ for every
$x \neq 0$. -/
theorem lieDeriv_leyvaHyperboxControl_neg {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hclf : ∀ x ≠ 0, driftLieDeriv f V x - leyvaBetaR rNeg rPos (inputLieDeriv G V x) < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    driftLieDeriv f V x +
      ⟪inputLieDeriv G V x, leyvaHyperboxControl rNeg rPos f G V ε x⟫ < 0 := by
  let a := driftLieDeriv f V x
  let b := inputLieDeriv G V x
  let q : Fin m → ℝ := fun i ↦ leyvaCoordTerm rNeg rPos b i
  let S := leyvaBetaR rNeg rPos b
  have haS : a < S := by linarith [hclf x hx]
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦
    leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) b i
  have hq_le : ∀ i, q i ≤ S := fun i ↦
    leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) b i
  rw [inner_inputLieDeriv_leyvaHyperboxControl_eq]
  change a + -∑ i : Fin m, q i * leyvaRho m ε a S (q i) < 0
  rcases lt_trichotomy a 0 with ha_neg | ha_zero | ha_pos
  · have hsum_nn : 0 ≤ ∑ i : Fin m, q i * leyvaRho m ε a S (q i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq_nn i)
        (leyvaRho_nonneg_and_le_one m hε (hq_nn i) (hq_le i) haS.le).1
    linarith
  · have hS_pos : 0 < S := by linarith
    have hex_pos : ∃ i : Fin m, 0 < q i := by
      by_contra hall; push Not at hall
      have hS_le : S ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hpos_i₀ : 0 < q i₀ * leyvaRho m ε a S (q i₀) :=
      mul_pos hi₀ (leyvaRho_pos_and_lt_one m hε hi₀ (hq_le i₀) haS).1
    have hsum_pos : 0 < ∑ i : Fin m, q i * leyvaRho m ε a S (q i) :=
      lt_of_lt_of_le hpos_i₀ <| Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (hq_nn i)
          (leyvaRho_nonneg_and_le_one m hε (hq_nn i) (hq_le i) haS.le).1)
        (Finset.mem_univ i₀)
    linarith
  · have hS_pos : 0 < S := lt_trans ha_pos haS
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
      subst hm_eq
      simp [S, leyvaBetaR_def] at hS_pos
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let α : ℝ := a / S
    have hα_pos : 0 < α := div_pos ha_pos hS_pos
    have hα_lt : α < 1 := (div_lt_one hS_pos).mpr haS
    let lam : ℝ := leyvaLambda a S
    have hlam_eq : lam = 1 - α := by
      dsimp [lam, α]; rw [leyvaLambda_eq_one_sub_max_div, max_eq_right ha_pos.le]
    have hlam_pos : 0 < lam := by linarith
    let θ : Fin m → ℝ := fun i ↦ q i / S
    have hθ_sum : ∑ i : Fin m, θ i = 1 := by
      dsimp [θ]; rw [← Finset.sum_div]; exact div_self hS_pos.ne'
    let d : Fin m → ℝ := fun i ↦
      θ i * (1 - α * θ i) * Real.exp (leyvaTau m ε a S (q i) * θ i)
    have hterm_eq : ∀ i : Fin m, q i * leyvaRho m ε a S (q i) = S * (θ i - d i) := by
      intro i
      rcases eq_or_lt_of_le (hq_nn i) with hqi0 | hqi_pos
      · have hθ0 : θ i = 0 := by simp [θ, ← hqi0]
        simp [← hqi0, leyvaRho_eq_zero_of_nonpos m ε a S le_rfl, d, hθ0]
      · have hρ : leyvaRho m ε a S (q i) =
            1 - (1 - α * θ i) * Real.exp (leyvaTau m ε a S (q i) * θ i) := by
          rw [leyvaRho_def, ite_eq_left_iff.mpr (fun h ↦ (h hqi_pos).elim),
            abs_add_self_div_two_mul, max_eq_right ha_pos.le]
        have hSθ : S * θ i = q i := mul_div_cancel₀ (q i) hS_pos.ne'
        rw [hρ]; dsimp [d]
        linear_combination (1 - (1 - α * θ i) * Real.exp (leyvaTau m ε a S (q i) * θ i)) * hSθ.symm
    have hlog_le : Real.log lam ≤ -α := by
      have hexp : lam ≤ Real.exp (-α) := by rw [hlam_eq]; linarith [Real.add_one_le_exp (-α)]
      exact (Real.log_le_iff_le_exp hlam_pos).mpr hexp
    have hd_lt : ∀ i : Fin m, d i < lam * (1 / (m : ℝ) + lam * (θ i - 1 / (m : ℝ))) := by
      intro i
      rcases eq_or_lt_of_le (hq_nn i) with hqi0 | hqi_pos
      · have hθ0 : θ i = 0 := by simp [θ, ← hqi0]
        have hd0 : d i = 0 := by simp [d, hθ0]
        rw [hd0, hθ0, show lam * (1 / (m : ℝ) + lam * (0 - 1 / (m : ℝ))) =
          lam * (1 - lam) / (m : ℝ) by ring, show 1 - lam = α by linarith [hlam_eq]]
        positivity
      · have hθ_pos : 0 < θ i := div_pos hqi_pos hS_pos
        have hθ_le : θ i ≤ 1 := (div_le_one hS_pos).mpr (hq_le i)
        have h1_pos : 0 < 1 - α * θ i := by nlinarith
        have h1_le : 1 - α * θ i ≤ 1 := by nlinarith
        have hlog_div : Real.log lam / lam ≤ -(α / lam) := by
          have h1 := div_le_div_of_nonneg_right hlog_le hlam_pos.le
          rwa [neg_div] at h1
        have hτ_lt : leyvaTau m ε a S (q i) < -(m : ℝ) * (α / lam) := by
          rw [leyvaTau_def, ite_eq_left_iff.mpr (fun h ↦ (h hS_pos).elim)]
          have hm1 : (m : ℝ) * (Real.log lam / lam) ≤ (m : ℝ) * (-(α / lam)) :=
            mul_le_mul_of_nonneg_left hlog_div hm_real.le
          nlinarith
        have hexp_lt : Real.exp (leyvaTau m ε a S (q i) * θ i) <
            lam / (lam + (m : ℝ) * α * θ i) := by
          have hmul_lt : leyvaTau m ε a S (q i) * θ i < -((m : ℝ) * (α / lam) * θ i) := by
            nlinarith
          have he1 : Real.exp (leyvaTau m ε a S (q i) * θ i) <
              (Real.exp ((m : ℝ) * (α / lam) * θ i))⁻¹ := by
            rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr hmul_lt
          let z : ℝ := (m : ℝ) * (α / lam) * θ i
          have hz_pos : 0 < z := by positivity
          have hz1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
          have he2 : (Real.exp z)⁻¹ ≤ (1 + z)⁻¹ := inv_anti₀ (by positivity) hz1
          have hz_eq : (1 + z)⁻¹ = lam / (lam + (m : ℝ) * α * θ i) := by
            dsimp [z]; field_simp [hlam_pos.ne']
          exact lt_of_lt_of_le he1 (he2.trans_eq hz_eq)
        have hden_pos : 0 < lam + (m : ℝ) * α * θ i := by positivity
        have hpoly : θ i ≤ (1 / (m : ℝ) + lam * (θ i - 1 / (m : ℝ))) *
            (lam + (m : ℝ) * α * θ i) := by
          have hid : (1 / (m : ℝ) + lam * (θ i - 1 / (m : ℝ))) * (lam + (m : ℝ) * α * θ i) =
              θ i + (m : ℝ) * α * lam * (θ i - 1 / (m : ℝ)) ^ 2 := by
            rw [hlam_eq]; field_simp [hm_real.ne']; ring
          rw [hid]
          have hsq : 0 ≤ (m : ℝ) * α * lam * (θ i - 1 / (m : ℝ)) ^ 2 := by positivity
          linarith
        have hfrac_le : θ i / (lam + (m : ℝ) * α * θ i) ≤
            1 / (m : ℝ) + lam * (θ i - 1 / (m : ℝ)) :=
          (div_le_iff₀ hden_pos).mpr hpoly
        calc d i < θ i * (1 - α * θ i) * (lam / (lam + (m : ℝ) * α * θ i)) := by
              dsimp [d]; exact mul_lt_mul_of_pos_left hexp_lt (mul_pos hθ_pos h1_pos)
          _ ≤ θ i * 1 * (lam / (lam + (m : ℝ) * α * θ i)) := by gcongr
          _ = lam * (θ i / (lam + (m : ℝ) * α * θ i)) := by ring
          _ ≤ lam * (1 / (m : ℝ) + lam * (θ i - 1 / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hfrac_le hlam_pos.le
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    have hsum_d_lt : ∑ i : Fin m, d i < lam := by
      calc ∑ i : Fin m, d i
          < ∑ i : Fin m, lam * (1 / (m : ℝ) + lam * (θ i - 1 / (m : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ hd_lt i
        _ = lam * ∑ i : Fin m, (1 / (m : ℝ) + lam * (θ i - 1 / (m : ℝ))) :=
            (Finset.mul_sum _ _ _).symm
        _ = lam := by
            have hinner_sum : ∑ i : Fin m, (1 / (m : ℝ) + lam * (θ i - 1 / (m : ℝ))) = 1 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hθ_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one_div_cancel hm_real.ne', sub_self, mul_zero, add_zero]
            rw [hinner_sum, mul_one]
    have htotal : ∑ i : Fin m, q i * leyvaRho m ε a S (q i) = S * (1 - ∑ i : Fin m, d i) := by
      calc ∑ i : Fin m, q i * leyvaRho m ε a S (q i)
          = ∑ i : Fin m, S * (θ i - d i) := Finset.sum_congr rfl fun i _ ↦ hterm_eq i
        _ = S * ∑ i : Fin m, (θ i - d i) := (Finset.mul_sum _ _ _).symm
        _ = S * (1 - ∑ i : Fin m, d i) := by rw [Finset.sum_sub_distrib, hθ_sum]
    have ha_eq : a = S * α := (mul_div_cancel₀ a hS_pos.ne').symm
    rw [htotal, ha_eq]
    have hgt : α < 1 - ∑ i : Fin m, d i := by linarith [hlam_eq]
    nlinarith

/-- Drift-scaled and gauge-normalized Lyapunov decrease inequality (underlying Section 3's
polytope/CVS normalization and instability-margin tradeoff): if $0 < k$, $1 \le s \le k$,
$a + \langle b, u \rangle_{\mathbb{R}} < 0$, and $\langle b, u \rangle_{\mathbb{R}} \le 0$, then
$k^{-1} a + \langle b, s^{-1} \cdot u \rangle_{\mathbb{R}} < 0$. -/
theorem scaled_drift_inner_neg_of_neg {m : ℕ} {k s a : ℝ}
    {b u : EuclideanSpace ℝ (Fin m)}
    (hk : 0 < k) (hs1 : 1 ≤ s) (hsk : s ≤ k)
    (hdec : a + ⟪b, u⟫ < 0) (hinner : ⟪b, u⟫ ≤ 0) :
    k⁻¹ * a + ⟪b, s⁻¹ • u⟫ < 0 := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  rw [inner_smul_right]
  rcases lt_or_ge a 0 with ha_neg | ha_nn
  · have h1 : k⁻¹ * a < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hk) ha_neg
    have h2 : s⁻¹ * ⟪b, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs_pos.le) hinner
    linarith
  · have hinv_le : k⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos hsk
    have hka : k⁻¹ * a ≤ s⁻¹ * a := mul_le_mul_of_nonneg_right hinv_le ha_nn
    have hsum : s⁻¹ * a + s⁻¹ * ⟪b, u⟫ < 0 := by
      rw [← mul_add]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hs_pos) hdec
    linarith

/-! ### 3. Global Continuity of `leyvaHyperboxControl` -/

private lemma leyvaRho_le_upper_bound (m : ℕ) {ε a S q_i : ℝ}
    (hε : 0 < ε) (hq : 0 < q_i) (hqS : q_i ≤ S) (haS : a < S) :
    leyvaRho m ε a S q_i ≤
      ((m : ℝ) * ((1 - leyvaLambda a S) / leyvaLambda a S ^ 2) + ε * q_i + max 0 a / S) *
        (q_i / S) := by
  have hS : 0 < S := lt_of_lt_of_le hq hqS
  let θ : ℝ := q_i / S
  have hθ_pos : 0 < θ := div_pos hq hS
  let αp : ℝ := max 0 a / S
  have hαp_nn : 0 ≤ αp := div_nonneg (le_max_left 0 a) hS.le
  let lam : ℝ := leyvaLambda a S
  obtain ⟨hlam_pos, hlam_le⟩ := leyvaLambda_pos_and_le_one hS haS
  have hneg_log_le : -Real.log lam / lam ≤ (1 - lam) / lam ^ 2 := by
    let y : ℝ := (1 - lam) / lam
    have hy1 : y + 1 = lam⁻¹ := by
      dsimp [y]
      rw [div_add_one hlam_pos.ne', sub_add_cancel, one_div]
    have hexp_y : lam⁻¹ ≤ Real.exp y := by rw [← hy1]; exact Real.add_one_le_exp y
    have hexp_neg : Real.exp (-y) ≤ lam := by
      rw [Real.exp_neg]
      have hi := inv_anti₀ (inv_pos.mpr hlam_pos) hexp_y
      simpa using hi
    have hlog_y : -y ≤ Real.log lam := by
      have hl := Real.log_le_log (Real.exp_pos (-y)) hexp_neg
      rwa [Real.log_exp] at hl
    have hnl : -Real.log lam ≤ y := by linarith
    have hdiv := div_le_div_of_nonneg_right hnl hlam_pos.le
    simpa only [y, div_div, sq] using hdiv
  have hτ_le : -leyvaTau m ε a S q_i ≤ (m : ℝ) * ((1 - lam) / lam ^ 2) + ε * q_i := by
    rw [leyvaTau_def, ite_eq_left_iff.mpr (fun h ↦ (h hS).elim)]
    have h1 : -(m : ℝ) * (Real.log lam / lam) = (m : ℝ) * (-Real.log lam / lam) := by ring
    have h2 : (m : ℝ) * (-Real.log lam / lam) ≤ (m : ℝ) * ((1 - lam) / lam ^ 2) :=
      mul_le_mul_of_nonneg_left hneg_log_le (Nat.cast_nonneg m)
    linarith
  have hτ_neg : leyvaTau m ε a S q_i < 0 := leyvaTau_neg m hε hq hqS haS.le
  let E : ℝ := Real.exp (leyvaTau m ε a S q_i * θ)
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_neg_of_neg_of_pos hτ_neg hθ_pos).le
  have h1_sub_E : 1 - E ≤ (-leyvaTau m ε a S q_i) * θ := by
    have he := Real.add_one_le_exp (leyvaTau m ε a S q_i * θ)
    linarith
  have hAE_le : (αp * θ) * E ≤ αp * θ :=
    mul_le_of_le_one_right (mul_nonneg hαp_nn hθ_pos.le) hE_le
  rw [leyvaRho_def, ite_eq_left_iff.mpr (fun h ↦ (h hq).elim), abs_add_self_div_two_mul]
  change 1 - (1 - αp * θ) * E ≤ ((m : ℝ) * ((1 - lam) / lam ^ 2) + ε * q_i + αp) * θ
  calc 1 - (1 - αp * θ) * E = (1 - E) + (αp * θ) * E := by ring
    _ ≤ (-leyvaTau m ε a S q_i) * θ + αp * θ := add_le_add h1_sub_E hAE_le
    _ = (-leyvaTau m ε a S q_i + αp) * θ := by ring
    _ ≤ ((m : ℝ) * ((1 - lam) / lam ^ 2) + ε * q_i + αp) * θ :=
        mul_le_mul_of_nonneg_right (by linarith) hθ_pos.le

/-- **Global continuity of Leyva's hyperbox feedback controller**: if $f$ and each $G_i$ are
continuous, $V$ is $C^1$ with $V(0) = 0$ and $V \ge 0$, the hyperbox CLF inequality holds away from
$0$, and `HasHyperboxSmallControl` holds at $0$, then `leyvaHyperboxControl rNeg rPos f G V ε` is
continuous on all of $\mathbb{R}^n$. -/
theorem continuous_leyvaHyperboxControl {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : Continuous f) (hG : ∀ i, Continuous (G i))
    (hV : ContDiff ℝ 1 V) (hV0 : V 0 = 0) (hVnn : ∀ x, 0 ≤ V x)
    (hclf : ∀ x ≠ 0, driftLieDeriv f V x - leyvaBetaR rNeg rPos (inputLieDeriv G V x) < 0)
    (hscp : HasHyperboxSmallControl rNeg rPos f G V) :
    Continuous (leyvaHyperboxControl rNeg rPos f G V ε) := by
  let a : EuclideanSpace ℝ (Fin n) → ℝ := driftLieDeriv f V
  let b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := inputLieDeriv G V
  let q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ leyvaCoordTerm rNeg rPos (b x) i
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ leyvaBetaR rNeg rPos (b x)
  let ρ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ leyvaRho m ε (a x) (S x) (q i x)
  let ω : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x ↦ leyvaOptimalVertex rNeg rPos (b x) i
  have ha_cont : Continuous a := continuous_driftLieDeriv hf hV
  have hb_cont : Continuous b := continuous_inputLieDeriv hG hV
  have hq_cont : ∀ i, Continuous (q i) :=
    fun i ↦ (continuous_leyvaCoordTerm rNeg rPos i).comp hb_cont
  have hS_cont : Continuous S := (continuous_leyvaBetaR rNeg rPos).comp hb_cont
  have hV_diff0 : DifferentiableAt ℝ V 0 := hV.differentiable one_ne_zero 0
  have ha0 : a 0 = 0 := driftLieDeriv_zero_of_nonneg f hV_diff0 hV0 hVnn
  have hb0 : b 0 = 0 := inputLieDeriv_zero_of_nonneg G hV_diff0 hV0 hVnn
  have hq0 : ∀ i, q i 0 = 0 := fun i ↦ by simp [q, hb0]
  have ha_le_S : ∀ x, a x ≤ S x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hne
    · simp [ha0, S, hb0]
    · linarith [hclf x hne]
  have hρ_nn : ∀ i x, 0 ≤ ρ i x := fun i x ↦
    (leyvaRho_nonneg_and_le_one m hε
      (leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x) i)
      (leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x) i)
      (ha_le_S x)).1
  have hω_bdd : ∀ i x, |ω i x| ≤ max (rNeg i) (rPos i) := by
    intro i x
    change |leyvaOptimalVertex rNeg rPos (b x) i| ≤ max (rNeg i) (rPos i)
    rw [leyvaOptimalVertex_apply]
    split_ifs
    · rw [abs_neg, abs_of_pos (hrNeg i)]; exact le_max_left _ _
    · rw [abs_of_pos (hrPos i)]; exact le_max_right _ _
    · rw [abs_zero]; exact le_trans (hrNeg i).le (le_max_left _ _)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  rw [continuous_iff_continuousAt]
  intro x₀
  have hzero_of_tendsto_ρ : q i x₀ = 0 → Tendsto (ρ i) (𝓝 x₀) (𝓝 0) →
      ContinuousAt (fun x ↦ ρ i x * ω i x) x₀ := by
    intro hqx₀ hlim
    have hval0 : ρ i x₀ * ω i x₀ = 0 := by
      dsimp [ρ]; rw [hqx₀, leyvaRho_eq_zero_of_nonpos m ε _ _ le_rfl, zero_mul]
    rw [ContinuousAt, hval0]
    refine squeeze_zero_norm (fun x ↦ ?_) (by simpa using hlim.mul_const (max (rNeg i) (rPos i)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn i x)]
    exact mul_le_mul_of_nonneg_left (hω_bdd i x) (hρ_nn i x)
  by_cases hqx₀_pos : 0 < q i x₀
  · have hx₀_ne : x₀ ≠ 0 := by
      intro h0; rw [h0, hq0 i] at hqx₀_pos; exact lt_irrefl 0 hqx₀_pos
    have hSx₀_pos : 0 < S x₀ := lt_of_lt_of_le hqx₀_pos
      (leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x₀) i)
    have haSx₀ : a x₀ < S x₀ := by linarith [hclf x₀ hx₀_ne]
    have hlamx₀_pos : 0 < leyvaLambda (a x₀) (S x₀) :=
      (leyvaLambda_pos_and_le_one hSx₀_pos haSx₀).1
    have hbi_ne : b x₀ i ≠ 0 := (leyvaCoordTerm_pos_iff hrNeg hrPos (b x₀) i).mp hqx₀_pos
    have hlam_contAt : ContinuousAt (fun x ↦ leyvaLambda (a x) (S x)) x₀ := by
      have h2S : ContinuousAt (fun x ↦ 2 * S x) x₀ := continuousAt_const.mul hS_cont.continuousAt
      have hnum : ContinuousAt (fun x ↦ |a x| + a x) x₀ :=
        ha_cont.continuousAt.abs.add ha_cont.continuousAt
      exact continuousAt_const.sub (hnum.div h2S (by positivity))
    have hτ_expr_contAt : ContinuousAt
        (fun x ↦ (m : ℝ) * (Real.log (leyvaLambda (a x) (S x)) / leyvaLambda (a x) (S x)) -
          ε * q i x) x₀ := by
      have hlog : ContinuousAt (fun x ↦ Real.log (leyvaLambda (a x) (S x))) x₀ :=
        ContinuousAt.comp (f := fun x ↦ leyvaLambda (a x) (S x))
          (g := Real.log) (Real.continuousAt_log hlamx₀_pos.ne') hlam_contAt
      exact (continuousAt_const.mul (hlog.div hlam_contAt hlamx₀_pos.ne')).sub
        (continuousAt_const.mul (hq_cont i).continuousAt)
    have hρ_expr_contAt : ContinuousAt
        (fun x ↦ 1 - (1 - ((|a x| + a x) / (2 * S x)) * (q i x / S x)) *
          Real.exp (((m : ℝ) * (Real.log (leyvaLambda (a x) (S x)) / leyvaLambda (a x) (S x)) -
            ε * q i x) * (q i x / S x))) x₀ := by
      have hθ : ContinuousAt (fun x ↦ q i x / S x) x₀ :=
        (hq_cont i).continuousAt.div hS_cont.continuousAt hSx₀_pos.ne'
      have hα : ContinuousAt (fun x ↦ (|a x| + a x) / (2 * S x)) x₀ :=
        (ha_cont.continuousAt.abs.add ha_cont.continuousAt).div
          (continuousAt_const.mul hS_cont.continuousAt) (by positivity)
      have hexp : ContinuousAt (fun x ↦
          Real.exp (((m : ℝ) * (Real.log (leyvaLambda (a x) (S x)) / leyvaLambda (a x) (S x)) -
            ε * q i x) * (q i x / S x))) x₀ :=
        Real.continuous_exp.continuousAt.comp (hτ_expr_contAt.mul hθ)
      exact continuousAt_const.sub ((continuousAt_const.sub (hα.mul hθ)).mul hexp)
    have hρ_contAt : ContinuousAt (ρ i) x₀ := by
      refine hρ_expr_contAt.congr (Eventually.mono
        (Filter.inter_mem ((hq_cont i).continuousAt (Ioi_mem_nhds hqx₀_pos))
          (hS_cont.continuousAt (Ioi_mem_nhds hSx₀_pos))) fun x ⟨hqx, hSx⟩ ↦ ?_)
      have hqx' : 0 < q i x := hqx
      have hSx' : 0 < S x := hSx
      dsimp [ρ]
      rw [leyvaRho_def, ite_eq_left_iff.mpr (fun h ↦ (h hqx').elim),
        leyvaTau_def, ite_eq_left_iff.mpr (fun h ↦ (h hSx').elim)]
    have hω_contAt : ContinuousAt (ω i) x₀ := by
      have hbi_cont : ContinuousAt (fun x ↦ b x i) x₀ :=
        ((PiLp.continuous_apply 2 _ i).comp hb_cont).continuousAt
      rcases lt_or_gt_of_ne hbi_ne with hlt | hgt
      · refine (continuousAt_const (y := rPos i)).congr
          (Eventually.mono (hbi_cont (Iio_mem_nhds hlt)) fun x hx ↦ ?_)
        have hx' : b x i < 0 := hx
        change rPos i = leyvaOptimalVertex rNeg rPos (b x) i
        rw [leyvaOptimalVertex_apply, ite_eq_right_iff.mpr (fun h ↦ (hx'.not_gt h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hx').elim)]
      · refine (continuousAt_const (y := -rNeg i)).congr
          (Eventually.mono (hbi_cont (Ioi_mem_nhds hgt)) fun x hx ↦ ?_)
        have hx' : 0 < b x i := hx
        change -rNeg i = leyvaOptimalVertex rNeg rPos (b x) i
        rw [leyvaOptimalVertex_apply, ite_eq_left_iff.mpr (fun h ↦ (h hx').elim)]
    exact hρ_contAt.mul hω_contAt
  · have hqx₀ : q i x₀ = 0 := le_antisymm (not_lt.mp hqx₀_pos)
      (leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x₀) i)
    refine hzero_of_tendsto_ρ hqx₀ ?_
    rcases eq_or_ne x₀ 0 with rfl | hx₀_ne
    · rw [Metric.tendsto_nhds]
      intro η_out hη_out
      let M_coeff : ℝ := 4 * (m : ℝ) + 2
      have hM_pos : 0 < M_coeff := by positivity
      let η : ℝ := min (1 / 4) (η_out / (2 * M_coeff))
      have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hη_out (by positivity))
      have hη_quarter : η ≤ 1 / 4 := min_le_left _ _
      have hη_out_le : M_coeff * η ≤ η_out / 2 := by
        have hle : η ≤ η_out / (2 * M_coeff) := min_le_right _ _
        have hm := mul_le_mul_of_nonneg_left hle hM_pos.le
        have hc : M_coeff * (η_out / (2 * M_coeff)) = η_out / 2 := by field_simp [hM_pos.ne']
        linarith
      obtain ⟨δ₁, hδ₁, hscp_δ₁⟩ := hscp η hη_pos
      have hq_ev : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ε * q i x < η := by
        have hcont_εq : ContinuousAt (fun x ↦ ε * q i x) 0 :=
          continuousAt_const.mul (hq_cont i).continuousAt
        have hmem : Iio η ∈ 𝓝 (ε * q i 0) := by
          rw [hq0 i, mul_zero]
          exact Iio_mem_nhds hη_pos
        exact hcont_εq hmem
      refine Eventually.mono (Filter.inter_mem (Metric.ball_mem_nhds 0 hδ₁) hq_ev)
        fun x ⟨hx_ball, hεq⟩ ↦ ?_
      have hεq' : ε * q i x < η := hεq
      rw [Real.dist_0_eq_abs, abs_of_nonneg (hρ_nn i x)]
      have hqx_nn : 0 ≤ q i x :=
        leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x) i
      rcases eq_or_lt_of_le hqx_nn with hqx0 | hqx_pos
      · dsimp [ρ]; rw [← hqx0, leyvaRho_eq_zero_of_nonpos m ε _ _ le_rfl]; exact hη_out
      · have hx_ne : x ≠ 0 := by
          intro h0; rw [h0, hq0 i] at hqx_pos; exact lt_irrefl 0 hqx_pos
        have hqxS : q i x ≤ S x :=
          leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x) i
        have hSx_pos : 0 < S x := lt_of_lt_of_le hqx_pos hqxS
        have ha_ηS : a x < η * S x :=
          hscp_δ₁ x (norm_pos_iff.mpr hx_ne) (by rwa [mem_ball, dist_zero_right] at hx_ball)
        have haSx : a x < S x := by nlinarith
        have hαp_le : max 0 (a x) / S x ≤ η :=
          (div_le_iff₀ hSx_pos).mpr (max_le (by positivity) ha_ηS.le)
        have hlam_ge : 1 / 2 ≤ leyvaLambda (a x) (S x) := by
          rw [leyvaLambda_eq_one_sub_max_div]; linarith
        have h1_sub_lam : 1 - leyvaLambda (a x) (S x) ≤ η := by
          rw [leyvaLambda_eq_one_sub_max_div]; linarith
        have hdiv_lam_sq : (1 - leyvaLambda (a x) (S x)) / leyvaLambda (a x) (S x) ^ 2 ≤ 4 * η := by
          have hsq_ge : (1 / 4 : ℝ) ≤ leyvaLambda (a x) (S x) ^ 2 := by nlinarith
          have hlam_sq_pos : 0 < leyvaLambda (a x) (S x) ^ 2 := by positivity
          rw [div_le_iff₀ hlam_sq_pos]; nlinarith
        have hθ_le : q i x / S x ≤ 1 := (div_le_one hSx_pos).mpr hqxS
        have hub := leyvaRho_le_upper_bound m hε hqx_pos hqxS haSx
        have hfac_le :
            (m : ℝ) * ((1 - leyvaLambda (a x) (S x)) / leyvaLambda (a x) (S x) ^ 2) +
              ε * q i x + max 0 (a x) / S x ≤ M_coeff * η := by
          have hm1 : (m : ℝ) * ((1 - leyvaLambda (a x) (S x)) / leyvaLambda (a x) (S x) ^ 2) ≤
              (m : ℝ) * (4 * η) := mul_le_mul_of_nonneg_left hdiv_lam_sq (Nat.cast_nonneg m)
          have hcoeff_eq : M_coeff * η = 4 * (m : ℝ) * η + 2 * η := by dsimp [M_coeff]; ring
          linarith
        have hfac_nn : 0 ≤ (m : ℝ) * ((1 - leyvaLambda (a x) (S x)) /
            leyvaLambda (a x) (S x) ^ 2) + ε * q i x + max 0 (a x) / S x := by
          have h1_nn : 0 ≤ 1 - leyvaLambda (a x) (S x) := by
            linarith [(leyvaLambda_pos_and_le_one hSx_pos haSx).2]
          positivity
        have hρ_le : ρ i x ≤ M_coeff * η := by
          calc ρ i x ≤ ((m : ℝ) * ((1 - leyvaLambda (a x) (S x)) /
                leyvaLambda (a x) (S x) ^ 2) + ε * q i x + max 0 (a x) / S x) * (q i x / S x) := hub
            _ ≤ ((m : ℝ) * ((1 - leyvaLambda (a x) (S x)) /
                leyvaLambda (a x) (S x) ^ 2) + ε * q i x + max 0 (a x) / S x) * 1 :=
                mul_le_mul_of_nonneg_left hθ_le hfac_nn
            _ ≤ M_coeff * η := by linarith
        linarith
    · have hSx₀_nn : 0 ≤ S x₀ :=
        leyvaBetaR_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x₀)
      rcases eq_or_lt_of_le hSx₀_nn with hSx₀_zero | hSx₀_pos
      · have hax₀_neg : a x₀ < 0 := by linarith [hclf x₀ hx₀_ne]
        have ha_ev : ∀ᶠ x in 𝓝 x₀, a x < 0 := ha_cont.continuousAt (Iio_mem_nhds hax₀_neg)
        have hlim_εq : Tendsto (fun x ↦ ε * q i x) (𝓝 x₀) (𝓝 0) := by
          have hc : ContinuousAt (fun x ↦ ε * q i x) x₀ :=
            continuousAt_const.mul (hq_cont i).continuousAt
          simpa [hqx₀] using hc.tendsto
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_εq
          (Eventually.of_forall (hρ_nn i)) (Eventually.mono ha_ev fun x hax ↦ ?_)
        have hqx_nn : 0 ≤ q i x :=
          leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x) i
        rcases eq_or_lt_of_le hqx_nn with hqx0 | hqx_pos
        · dsimp [ρ]; rw [← hqx0, leyvaRho_eq_zero_of_nonpos m ε _ _ le_rfl, mul_zero]
        · have hqxS : q i x ≤ S x :=
            leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x) i
          have hSx_pos : 0 < S x := lt_of_lt_of_le hqx_pos hqxS
          have haSx : a x < S x := lt_trans hax hSx_pos
          have hub := leyvaRho_le_upper_bound m hε hqx_pos hqxS haSx
          have hmax0 : max 0 (a x) = 0 := max_eq_left hax.le
          have hlam1 : leyvaLambda (a x) (S x) = 1 := by
            rw [leyvaLambda_eq_one_sub_max_div, hmax0, zero_div, sub_zero]
          rw [hlam1, hmax0, sub_self, zero_div, mul_zero, zero_add, zero_div, add_zero] at hub
          exact hub.trans (mul_le_of_le_one_right (by positivity) ((div_le_one hSx_pos).mpr hqxS))
      · have haSx₀ : a x₀ < S x₀ := by linarith [hclf x₀ hx₀_ne]
        have hlamx₀_pos : 0 < leyvaLambda (a x₀) (S x₀) :=
          (leyvaLambda_pos_and_le_one hSx₀_pos haSx₀).1
        have hlam_contAt : ContinuousAt (fun x ↦ leyvaLambda (a x) (S x)) x₀ :=
          continuousAt_const.sub ((ha_cont.continuousAt.abs.add ha_cont.continuousAt).div
            (continuousAt_const.mul hS_cont.continuousAt) (by positivity))
        let B : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
          ((m : ℝ) * ((1 - leyvaLambda (a x) (S x)) / leyvaLambda (a x) (S x) ^ 2) +
            ε * q i x + max 0 (a x) / S x) * (q i x / S x)
        have hB_contAt : ContinuousAt B x₀ := by
          have h1 : ContinuousAt (fun x ↦
              (1 - leyvaLambda (a x) (S x)) / leyvaLambda (a x) (S x) ^ 2) x₀ :=
            (continuousAt_const.sub hlam_contAt).div
              (hlam_contAt.pow 2) (pow_ne_zero 2 hlamx₀_pos.ne')
          have h2 : ContinuousAt (fun x ↦ max 0 (a x) / S x) x₀ :=
            (continuousAt_const.max ha_cont.continuousAt).div hS_cont.continuousAt hSx₀_pos.ne'
          have h3 : ContinuousAt (fun x ↦ q i x / S x) x₀ :=
            (hq_cont i).continuousAt.div hS_cont.continuousAt hSx₀_pos.ne'
          exact (((continuousAt_const.mul h1).add
            (continuousAt_const.mul (hq_cont i).continuousAt)).add h2).mul h3
        have hBx₀ : B x₀ = 0 := by simp [B, hqx₀]
        have hB_tendsto : Tendsto B (𝓝 x₀) (𝓝 0) := hBx₀ ▸ hB_contAt.tendsto
        have hevS : ∀ᶠ x in 𝓝 x₀, 0 < S x := hS_cont.continuousAt (Ioi_mem_nhds hSx₀_pos)
        have hevaS : ∀ᶠ x in 𝓝 x₀, a x < S x := by
          have hsub : ContinuousAt (fun x ↦ a x - S x) x₀ :=
            ha_cont.continuousAt.sub hS_cont.continuousAt
          have hlt : ∀ᶠ x in 𝓝 x₀, a x - S x < 0 := hsub (Iio_mem_nhds (sub_neg.mpr haSx₀))
          exact Eventually.mono hlt fun _ hx ↦ sub_neg.mp hx
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto
          (Eventually.of_forall (hρ_nn i))
          (Eventually.mono (Filter.inter_mem hevS hevaS) fun x ⟨hSx, haSx⟩ ↦ ?_)
        have hqx_nn : 0 ≤ q i x :=
          leyvaCoordTerm_nonneg (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x) i
        rcases eq_or_lt_of_le hqx_nn with hqx0 | hqx_pos
        · dsimp [ρ, B]; rw [← hqx0, leyvaRho_eq_zero_of_nonpos m ε _ _ le_rfl, zero_div, mul_zero]
        · exact leyvaRho_le_upper_bound m hε hqx_pos
            (leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) (b x) i)
            haSx

end LeyvaHyperbox

end Papers.arxiv_2112_02451
