module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.MatrixBounds
public import Papers.arxiv_2111_09250.PlantedDistribution
public import Papers.arxiv_2111_09250.RibbonsAndShapes

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgraph Sparsity of `G_{n,p}`, Projectors `π, Π`, Augmented Ribbons, and Conditioning Bounds

Formalization of Section 6.3 (`psdness.tex:467-629`), Section 6.4 (`psdness.tex:630-880`), and
projector identities from `well-conditioned-L.tex:17-22`:

- `indepProjMatrix` (`π`), `indepProjMatrixCard` (`π_j`), `rescaledIndepProjMatrix` (`Π`),
  `rescaledIndepProjSqrt` (`Π^{1/2}`), with symmetry, idempotency, decomposition
  `π = ∑_j π_j`, and `𝔼[Π[S, S]] = 1`.
- `AugRibbon`, `augRibbonMatrix`, `AugRibbon.IsPermissible`, `permissible_has_pi`
  (`lem:permissible-has-pi`), `mFactor` (`m(R)`), and `mFactor_le` (`lem:bound-m`).
- `IsSparseGraph`, `IsSparseRibbon`, `erdosRenyi_subgraph_density_bound` (`lem:density-bound`),
  and `erdosRenyi_seven_sparse` (`cor:2-sparse`).
- `conditioning_is_negligible` (`lem:conditioning-is-negligible`, `psdness.tex:854-879`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset Matrix Real
open scoped BigOperators

/-! ### Independent-set projectors `π`, `π_j`, `Π`, `Π^{1/2}` (`psdness.tex:476-495`) -/

/-- **Definition (`psdness.tex:477-480`)**:
diagonal projector `π` onto independent sets of size `≤ d` in the graph `ω`. -/
@[expose]
noncomputable def indepProjMatrix (n d : ℕ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.diagonal fun S ↦ indSetIndicator (edgesInside S.1) ω

/-- **Definition (`well-conditioned-L.tex:17-19`)**:
level-`j` diagonal projector `π_j` onto independent sets of exact cardinality `j`. -/
@[expose]
noncomputable def indepProjMatrixCard (n d j : ℕ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.diagonal fun S ↦ if S.1.card = j then indSetIndicator (edgesInside S.1) ω else 0

/-- **Definition (`psdness.tex:482-486`)**:
rescaled independent-set projector `Π[S, S] = (1 - p)^{-C(|S|, 2)} · 1_{S indep}`. -/
@[expose]
noncomputable def rescaledIndepProjMatrix (n d : ℕ) (p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.diagonal fun S ↦
    ((1 - p)⁻¹) ^ (S.1.card.choose 2) * indSetIndicator (edgesInside S.1) ω

/-- Square root `Π^{1/2}[S, S] = (1 - p)^{-C(|S|, 2)/2} · 1_{S indep}` (`psdness.tex:494`). -/
@[expose]
noncomputable def rescaledIndepProjSqrt (n d : ℕ) (p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.diagonal fun S ↦
    (Real.sqrt (1 - p)⁻¹) ^ (S.1.card.choose 2) * indSetIndicator (edgesInside S.1) ω

/-- Diagonal matrix formula for `indepProjMatrix`. -/
theorem indepProjMatrix_eq_diagonal (n d : ℕ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω = Matrix.diagonal fun S ↦ indSetIndicator (edgesInside S.1) ω :=
  rfl

/-- Diagonal matrix formula for `indepProjMatrixCard`. -/
theorem indepProjMatrixCard_eq_diagonal (n d j : ℕ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrixCard n d j ω =
      Matrix.diagonal fun S ↦ if S.1.card = j then indSetIndicator (edgesInside S.1) ω else 0 :=
  rfl

/-- Diagonal matrix formula for `rescaledIndepProjSqrt`. -/
theorem rescaledIndepProjSqrt_eq_diagonal (n d : ℕ) (p : ℝ) (ω : NonDiagEdge n → Bool) :
    rescaledIndepProjSqrt n d p ω =
      Matrix.diagonal fun S ↦
        (Real.sqrt (1 - p)⁻¹) ^ (S.1.card.choose 2) * indSetIndicator (edgesInside S.1) ω :=
  rfl

/-- `π` is symmetric. -/
theorem indepProjMatrix_transpose (n d : ℕ) (ω : NonDiagEdge n → Bool) :
    (indepProjMatrix n d ω)ᵀ = indepProjMatrix n d ω := by
  simp [indepProjMatrix]

/-- `π` is idempotent (`π * π = π`). -/
theorem indepProjMatrix_mul_self (n d : ℕ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * indepProjMatrix n d ω = indepProjMatrix n d ω := by
  simp only [indepProjMatrix, Matrix.diagonal_mul_diagonal]
  congr 1; funext S
  rw [indSetIndicator_eq_ite]
  by_cases h : ∀ e ∈ edgesInside S.1, ω e = false
  · rw [ite_eq_left h, mul_one]
  · rw [ite_eq_right h, mul_zero]

/-- `π_j` is symmetric. -/
theorem indepProjMatrixCard_transpose (n d j : ℕ) (ω : NonDiagEdge n → Bool) :
    (indepProjMatrixCard n d j ω)ᵀ = indepProjMatrixCard n d j ω := by
  simp [indepProjMatrixCard]

/-- `π_j` is idempotent (`π_j * π_j = π_j`). -/
theorem indepProjMatrixCard_mul_self (n d j : ℕ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrixCard n d j ω * indepProjMatrixCard n d j ω =
      indepProjMatrixCard n d j ω := by
  simp only [indepProjMatrixCard, Matrix.diagonal_mul_diagonal]
  congr 1; funext S
  by_cases hcard : S.1.card = j
  · simp only [hcard, ↓reduceIte, indSetIndicator_eq_ite]
    by_cases hind : ∀ e ∈ edgesInside S.1, ω e = false
    · rw [ite_eq_left hind, mul_one]
    · rw [ite_eq_right hind, mul_zero]
  · simp [hcard]

/-- **Proposition (`well-conditioned-L.tex:20-22`)**:
`π = ∑_{j=0}^{d} π_j`. -/
theorem indepProjMatrix_eq_sum_card (n d : ℕ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω = ∑ j ∈ Finset.range (d + 1), indepProjMatrixCard n d j ω := by
  ext I J
  simp only [indepProjMatrix, indepProjMatrixCard, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single I.1.card]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le I.2))).elim
  · simp [hIJ]

/-- `Π^{1/2}` is symmetric. -/
theorem rescaledIndepProjSqrt_transpose (n d : ℕ) (p : ℝ) (ω : NonDiagEdge n → Bool) :
    (rescaledIndepProjSqrt n d p ω)ᵀ = rescaledIndepProjSqrt n d p ω := by
  simp [rescaledIndepProjSqrt]

/-- `Π^{1/2} * Π^{1/2} = Π` for `p < 1`. -/
theorem rescaledIndepProjSqrt_mul_self {n d : ℕ} {p : ℝ} (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    rescaledIndepProjSqrt n d p ω * rescaledIndepProjSqrt n d p ω =
      rescaledIndepProjMatrix n d p ω := by
  have h1p : 0 ≤ (1 - p)⁻¹ := inv_nonneg.mpr (by linarith)
  simp only [rescaledIndepProjSqrt, rescaledIndepProjMatrix, Matrix.diagonal_mul_diagonal]
  congr 1; funext S
  have hsq : Real.sqrt (1 - p)⁻¹ ^ S.1.card.choose 2 *
      Real.sqrt (1 - p)⁻¹ ^ S.1.card.choose 2 = ((1 - p)⁻¹) ^ S.1.card.choose 2 := by
    rw [← mul_pow, Real.mul_self_sqrt h1p]
  by_cases h : ∀ e ∈ edgesInside S.1, ω e = false
  · rw [indSetIndicator_eq_ite, ite_eq_left h, mul_one, mul_one]; exact hsq
  · rw [indSetIndicator_eq_ite, ite_eq_right h]; ring

/-- `Π^{1/2} * π * Π^{1/2} = Π` for `p < 1`. -/
theorem rescaledIndepProjSqrt_mul_proj_mul_self {n d : ℕ} {p : ℝ} (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    rescaledIndepProjSqrt n d p ω * indepProjMatrix n d ω * rescaledIndepProjSqrt n d p ω =
      rescaledIndepProjMatrix n d p ω := by
  have h1 : rescaledIndepProjSqrt n d p ω * indepProjMatrix n d ω =
      rescaledIndepProjSqrt n d p ω := by
    simp only [rescaledIndepProjSqrt, indepProjMatrix, Matrix.diagonal_mul_diagonal]
    congr 1; funext S
    rw [indSetIndicator_eq_ite]
    by_cases h : ∀ e ∈ edgesInside S.1, ω e = false
    · rw [ite_eq_left h, mul_one]
    · rw [ite_eq_right h]; ring
  rw [h1, rescaledIndepProjSqrt_mul_self hp1]

/-- **Fact (`psdness.tex:487`)**: `𝔼_{G ~ G_{n,p}}[Π[S, S]] = 1` for every `S`. -/
theorem expect_rescaledIndepProj_diag {n d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S : SubsetsLe n d) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      rescaledIndepProjMatrix n d p ω S S) = 1 := by
  have h1p : 0 < 1 - p := by linarith
  have hcard : (edgesInside S.1).card = S.1.card.choose 2 := card_edgesInside S.1
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      rescaledIndepProjMatrix n d p ω S S =
        ∑ H ∈ (edgesInside S.1).powerset,
          (Real.sqrt (p / (1 - p))) ^ H.card * pBiasedCharSet p H ω := fun ω ↦ by
    simp only [rescaledIndepProjMatrix, Matrix.diagonal_apply_eq, ← hcard]
    have hsum := sum_powerset_pBiasedCharSet hp0 hp1 (edgesInside S.1) ω
    rw [one_div] at hsum
    exact hsum.symm
  simp_rw [hpt]
  rw [Cslib.BitString.bernoulliAverage_sum]
  rw [Finset.sum_eq_single (∅ : Finset (NonDiagEdge n))]
  · rw [Cslib.BitString.bernoulliAverage_const_mul]
    simp [bernoulliAverage_pBiasedCharSet hp0 hp1]
  · intro H _ hHne
    rw [Cslib.BitString.bernoulliAverage_const_mul,
      bernoulliAverage_pBiasedCharSet hp0 hp1 H]
    simp [hHne]
  · intro hnot
    exact (hnot (Finset.empty_mem_powerset _)).elim

/-! ### Augmented ribbons, permissibility, and `m(R)` (`psdness.tex:538-629`) -/

/-- **Definition (`def:augmented-ribbon`, `psdness.tex:538-541`)**:
an augmented ribbon on `[n]` carries Fourier character edges `E`, single-edge missing-edge
indicators `F_miss`, and quasi-missing-edge indicator families `Q_quasi`. -/
@[ext]
structure AugRibbon (n : ℕ) where
  /-- Underlying vertex set `V(R) ⊆ [n]`. -/
  V : Finset (Fin n)
  /-- Left boundary `A_R ⊆ V(R)`. -/
  A : Finset (Fin n)
  /-- Right boundary `B_R ⊆ V(R)`. -/
  B : Finset (Fin n)
  /-- Multiset of Fourier-character edges `E(R)`. -/
  E : Multiset (NonDiagEdge n)
  /-- Set of single-edge missing-edge indicators. -/
  F_miss : Finset (NonDiagEdge n)
  /-- Multiset of edge subsets carrying quasi-missing-edge indicators `q_S`. -/
  Q_quasi : Multiset (Finset (NonDiagEdge n))
  /-- `A_R ⊆ V(R)`. -/
  hA : A ⊆ V
  /-- `B_R ⊆ V(R)`. -/
  hB : B ⊆ V
  /-- All Fourier edges lie inside `V(R)`. -/
  hE : ∀ e ∈ E, ∀ v ∈ e.1, v ∈ V
  /-- All missing-edge indicators lie inside `V(R)`. -/
  hF : ∀ e ∈ F_miss, ∀ v ∈ e.1, v ∈ V
  /-- All quasi-indicator edge sets lie inside `V(R)`. -/
  hQ : ∀ S ∈ Q_quasi, ∀ e ∈ S, ∀ v ∈ e.1, v ∈ V

namespace AugRibbon

/-- Underlying Fourier ribbon (forgetting missing and quasi-missing indicators). -/
@[expose, simps]
def toRibbon {n : ℕ} (R : AugRibbon n) : Ribbon n where
  V := R.V
  E := R.E
  A := R.A
  B := R.B
  hA := R.hA
  hB := R.hB
  hE := R.hE

/-- **Definition (`psdness.tex:542-548`)**:
matrix `M_R` of an augmented ribbon restricted to `SubsetsLe n d`. -/
@[expose]
noncomputable def subMatrix {n : ℕ} (d : ℕ) (p : ℝ) (R : AugRibbon n)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.of fun I J ↦
    if I.1 = R.A ∧ J.1 = R.B then
      pBiasedCharMultiset p R.E ω * indSetIndicator R.F_miss ω *
        (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod
    else 0

/-- Entry evaluation formula for `AugRibbon.subMatrix`. -/
theorem subMatrix_apply {n : ℕ} (d : ℕ) (p : ℝ) (R : AugRibbon n)
    (ω : NonDiagEdge n → Bool) (I J : SubsetsLe n d) :
    R.subMatrix d p ω I J =
      if I.1 = R.A ∧ J.1 = R.B then
        pBiasedCharMultiset p R.E ω * indSetIndicator R.F_miss ω *
          (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod
      else 0 :=
  rfl

/-- **Definition (`def:permissible-ribbon`, `psdness.tex:555-566`)**:
permissibility predicate on an augmented ribbon `R`. -/
@[expose]
def IsPermissible {n : ℕ} (R : AugRibbon n) : Prop :=
  (∀ v ∈ R.V, ∃ u ∈ R.A ∪ R.B, R.toRibbon.simpleGraph.Reachable v u) ∧
  edgesInside R.A ⊆ R.F_miss ∧
  edgesInside R.B ⊆ R.F_miss ∧
  (∀ e ∈ R.F_miss, e ∉ R.E) ∧
  (∀ S ∈ R.Q_quasi, ∀ e ∈ S, e ∉ R.E)

/-- **Lemma (`lem:permissible-has-pi`, `psdness.tex:575-581`)**:
for any permissible augmented ribbon `R`, `π * M_R = M_R` and `M_R * π = M_R`. -/
theorem permissible_has_pi {n d : ℕ} (p : ℝ) {R : AugRibbon n} (hperm : R.IsPermissible)
    (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * R.subMatrix d p ω = R.subMatrix d p ω ∧
    R.subMatrix d p ω * indepProjMatrix n d ω = R.subMatrix d p ω := by
  have hmiss_sub : ∀ H : Finset (NonDiagEdge n), H ⊆ R.F_miss →
      indSetIndicator H ω * indSetIndicator R.F_miss ω = indSetIndicator R.F_miss ω := by
    intro H hsub
    by_cases hF : ∀ e ∈ R.F_miss, ω e = false
    · have hH : ∀ e ∈ H, ω e = false := fun e he ↦ hF e (hsub he)
      rw [indSetIndicator_eq_ite, indSetIndicator_eq_ite, ite_eq_left hH, ite_eq_left hF, mul_one]
    · rw [indSetIndicator_eq_ite, indSetIndicator_eq_ite, ite_eq_right hF, mul_zero]
  constructor
  · ext I J
    simp only [indepProjMatrix, Matrix.diagonal_mul, subMatrix, Matrix.of_apply]
    by_cases h : I.1 = R.A ∧ J.1 = R.B
    · rw [ite_eq_left h, h.1]
      have h1 := hmiss_sub (edgesInside R.A) hperm.2.1
      calc indSetIndicator (edgesInside R.A) ω *
            (pBiasedCharMultiset p R.E ω * indSetIndicator R.F_miss ω *
              (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod)
          = pBiasedCharMultiset p R.E ω *
              (indSetIndicator (edgesInside R.A) ω * indSetIndicator R.F_miss ω) *
              (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod := by ring
        _ = _ := by rw [h1]
    · rw [ite_eq_right h, mul_zero]
  · ext I J
    simp only [indepProjMatrix, Matrix.mul_diagonal, subMatrix, Matrix.of_apply]
    by_cases h : I.1 = R.A ∧ J.1 = R.B
    · rw [ite_eq_left h, h.2]
      have h1 := hmiss_sub (edgesInside R.B) hperm.2.2.1
      calc (pBiasedCharMultiset p R.E ω * indSetIndicator R.F_miss ω *
              (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod) *
            indSetIndicator (edgesInside R.B) ω
          = pBiasedCharMultiset p R.E ω *
              (indSetIndicator (edgesInside R.B) ω * indSetIndicator R.F_miss ω) *
              (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod := by ring
        _ = _ := by rw [h1]
    · rw [ite_eq_right h, zero_mul]

/-- **Definition (`psdness.tex:585-592`)**:
the factor `m(R) = (1 - p)^{-(C(|A|,2)/2 + C(|B|,2)/2 - C(|A∩B|,2) + |V \ (A∪B)| · |A∩B|)}`. -/
@[expose]
noncomputable def mFactor {n : ℕ} (p : ℝ) (R : Ribbon n) : ℝ :=
  ((1 - p)⁻¹) ^
    (((R.A.card.choose 2 : ℝ) / 2 + (R.B.card.choose 2 : ℝ) / 2 -
        ((R.A ∩ R.B).card.choose 2 : ℝ)) +
      (((R.V \ (R.A ∪ R.B)).card * (R.A ∩ R.B).card : ℕ) : ℝ))

/-- Closed-form power formula for `AugRibbon.mFactor`. -/
theorem mFactor_eq {n : ℕ} (p : ℝ) (R : Ribbon n) :
    mFactor p R = ((1 - p)⁻¹) ^
      (((R.A.card.choose 2 : ℝ) / 2 + (R.B.card.choose 2 : ℝ) / 2 -
          ((R.A ∩ R.B).card.choose 2 : ℝ)) +
        (((R.V \ (R.A ∪ R.B)).card * (R.A ∩ R.B).card : ℕ) : ℝ)) :=
  rfl

/-- **Lemma (`lem:bound-m`, `psdness.tex:619-627`)**:
for any ribbon `R` with `|A_R| ≤ D_SoS` and `|B_R| ≤ D_SoS` and `0 ≤ p < 1`,
`m(R) ≤ ((1 - p)^{-2 D_SoS})^{|V(R) \ (A_R ∩ B_R)|}`. -/
theorem mFactor_le {n D_SoS : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (R : Ribbon n) (hA : R.A.card ≤ D_SoS) (hB : R.B.card ≤ D_SoS) :
    mFactor p R ≤ ((1 - p)⁻¹ ^ (2 * D_SoS : ℝ)) ^ ((R.V \ (R.A ∩ R.B)).card : ℝ) := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hbase_ge1 : 1 ≤ (1 - p)⁻¹ := (one_le_inv₀ h1p_pos).mpr (by linarith)
  have hbase_pos : 0 < (1 - p)⁻¹ := by positivity
  rw [mFactor, ← Real.rpow_mul hbase_pos.le]
  refine Real.rpow_le_rpow_of_exponent_le hbase_ge1 ?_
  -- Step 1: `C(a, 2) - C(c, 2) ≤ a * (a - c)` for `c ≤ a`
  have hchoose_diff : ∀ a c : ℕ, c ≤ a →
      (a.choose 2 : ℝ) - (c.choose 2 : ℝ) ≤ (a : ℝ) * ((a - c : ℕ) : ℝ) := by
    intro a c hca
    have h1 : 2 * a.choose 2 = a * (a - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
    have h2 : 2 * c.choose 2 = c * (c - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self c).two_dvd
    have hnat : 2 * a.choose 2 - 2 * c.choose 2 ≤ 2 * (a * (a - c)) := by
      rw [h1, h2]
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp only [Nat.sub_zero]
        have : a * (a - 1) ≤ a * a := Nat.mul_le_mul_left a (Nat.sub_le a 1)
        omega
      · have ha1 : 1 ≤ a := by omega
        have hac1 : 1 ≤ a + c := by omega
        have hstep : a * (a - 1) - c * (c - 1) = (a - c) * (a + c - 1) := by
          zify [ha1, hc, hca, hac1, show c * (c - 1) ≤ a * (a - 1) from
            Nat.mul_le_mul hca (Nat.sub_le_sub_right hca 1)]
          ring
        rw [hstep]
        have hle : a + c - 1 ≤ 2 * a := by omega
        calc (a - c) * (a + c - 1) ≤ (a - c) * (2 * a) := Nat.mul_le_mul_left _ hle
          _ = 2 * (a * (a - c)) := by ring
    have hle_ch : c.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 hca
    have hreal : (2 : ℝ) * (a.choose 2 : ℝ) - 2 * (c.choose 2 : ℝ) ≤
        2 * ((a : ℝ) * ((a - c : ℕ) : ℝ)) := by
      have : (2 * a.choose 2 - 2 * c.choose 2 : ℕ) ≤ 2 * (a * (a - c)) := hnat
      have hcast : ((2 * a.choose 2 - 2 * c.choose 2 : ℕ) : ℝ) ≤ (2 * (a * (a - c)) : ℕ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (Nat.mul_le_mul_left 2 hle_ch)] at hcast
      push_cast at hcast
      exact hcast
    linarith
  have hcA : (R.A ∩ R.B).card ≤ R.A.card := Finset.card_le_card Finset.inter_subset_left
  have hcB : (R.A ∩ R.B).card ≤ R.B.card := Finset.card_le_card Finset.inter_subset_right
  have h1 := hchoose_diff R.A.card (R.A ∩ R.B).card hcA
  have h2 := hchoose_diff R.B.card (R.A ∩ R.B).card hcB
  have hAsdiff : (R.A \ (R.A ∩ R.B)).card = R.A.card - (R.A ∩ R.B).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := R.A) (s₂ := R.B))
    omega
  have hBsdiff : (R.B \ (R.A ∩ R.B)).card = R.B.card - (R.A ∩ R.B).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := R.A) (s₂ := R.B))
    omega
  have hA_sub : (R.A \ (R.A ∩ R.B)).card ≤ (R.V \ (R.A ∩ R.B)).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff R.hA (Finset.Subset.refl _))
  have hB_sub : (R.B \ (R.A ∩ R.B)).card ≤ (R.V \ (R.A ∩ R.B)).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff R.hB (Finset.Subset.refl _))
  have hC_sub : (R.V \ (R.A ∪ R.B)).card ≤ (R.V \ (R.A ∩ R.B)).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
      (Finset.inter_subset_left.trans Finset.subset_union_left))
  have hAB_le : (R.A ∩ R.B).card ≤ D_SoS := hcA.trans hA
  have hD_A : (R.A.card : ℝ) ≤ D_SoS := by exact_mod_cast hA
  have hD_B : (R.B.card : ℝ) ≤ D_SoS := by exact_mod_cast hB
  have hD_AB : ((R.A ∩ R.B).card : ℝ) ≤ D_SoS := by exact_mod_cast hAB_le
  have hVA : ((R.A.card - (R.A ∩ R.B).card : ℕ) : ℝ) ≤ ((R.V \ (R.A ∩ R.B)).card : ℝ) := by
    rw [← hAsdiff]; exact_mod_cast hA_sub
  have hVB : ((R.B.card - (R.A ∩ R.B).card : ℕ) : ℝ) ≤ ((R.V \ (R.A ∩ R.B)).card : ℝ) := by
    rw [← hBsdiff]; exact_mod_cast hB_sub
  have hVC : ((R.V \ (R.A ∪ R.B)).card : ℝ) ≤ ((R.V \ (R.A ∩ R.B)).card : ℝ) := by
    exact_mod_cast hC_sub
  have hpart1 : (R.A.card.choose 2 : ℝ) / 2 + (R.B.card.choose 2 : ℝ) / 2 -
        ((R.A ∩ R.B).card.choose 2 : ℝ) ≤
      (D_SoS : ℝ) * ((R.V \ (R.A ∩ R.B)).card : ℝ) := by
    have h1' : (R.A.card.choose 2 : ℝ) - ((R.A ∩ R.B).card.choose 2 : ℝ) ≤
        (D_SoS : ℝ) * ((R.V \ (R.A ∩ R.B)).card : ℝ) :=
      h1.trans (mul_le_mul hD_A hVA (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h2' : (R.B.card.choose 2 : ℝ) - ((R.A ∩ R.B).card.choose 2 : ℝ) ≤
        (D_SoS : ℝ) * ((R.V \ (R.A ∩ R.B)).card : ℝ) :=
      h2.trans (mul_le_mul hD_B hVB (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    linarith
  have hpart2 : (((R.V \ (R.A ∪ R.B)).card * (R.A ∩ R.B).card : ℕ) : ℝ) ≤
      (D_SoS : ℝ) * ((R.V \ (R.A ∩ R.B)).card : ℝ) := by
    push_cast
    calc ((R.V \ (R.A ∪ R.B)).card : ℝ) * ((R.A ∩ R.B).card : ℝ)
        ≤ ((R.V \ (R.A ∩ R.B)).card : ℝ) * (D_SoS : ℝ) :=
          mul_le_mul hVC hD_AB (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (D_SoS : ℝ) * ((R.V \ (R.A ∩ R.B)).card : ℝ) := mul_comm _ _
  linarith

end AugRibbon

/-! ### Sparsity of small subgraphs of `G_{n,p}` (`lem:density-bound`, `cor:2-sparse`) -/

/-- **Definition (`psdness.tex:778-782`)**:
a graph `ω` is `(v_max, C')`-locally sparse iff every vertex subset `V` with `|V| ≤ v_max` spans
at most `C' * |V|` edges in `ω`. -/
@[expose]
def IsLocallySparse {n : ℕ} (v_max C' : ℕ) (ω : NonDiagEdge n → Bool) : Prop :=
  ∀ V : Finset (Fin n), V.card ≤ v_max →
    ((edgesInside V).filter fun e ↦ ω e = true).card ≤ C' * V.card

/-- **Definition (`psdness.tex:780`)**:
a ribbon `R` is `C'`-sparse iff its underlying simple graph has at most `C' * |V(R)|` edges. -/
@[expose]
def IsSparseRibbon {n : ℕ} (C' : ℕ) (R : Ribbon n) : Prop :=
  R.edgeSupport.card ≤ C' * R.V.card

/-- Helper: `2^(k - 1) ≤ k!` for all `k ≥ 1`. -/
private lemma two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, h => (Nat.not_succ_le_zero 0 h).elim
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul (by omega) ih
      _ = (k + 2).factorial := rfl

/-- Helper: probability that all edges in a fixed finset `H` are present in `G_{n,p}` is `p^|H|`. -/
private lemma bernoulliAverage_all_edges_true {n : ℕ} {p : ℝ}
    (H : Finset (NonDiagEdge n)) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      if ∀ e ∈ H, ω e = true then (1 : ℝ) else 0) = p ^ H.card := by
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      (if ∀ e ∈ H, ω e = true then (1 : ℝ) else 0) =
        ∏ e : NonDiagEdge n, if e ∈ H then (if ω e = true then (1 : ℝ) else 0) else 1 := fun ω ↦ by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    by_cases h : ∀ e ∈ H, ω e = true
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun e he ↦ ite_eq_left (h e he)).symm
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨e, he, hne⟩ := h
      exact (Finset.prod_eq_zero he (by simp [hne])).symm
  simp_rw [hpt]
  rw [Cslib.BitString.bernoulliAverage_prod
    (g := fun e b ↦ if e ∈ H then (if b = true then (1 : ℝ) else 0) else 1)]
  calc ∏ e : NonDiagEdge n,
        ((1 - p) * (if e ∈ H then (if false = true then (1 : ℝ) else 0) else 1) +
          p * (if e ∈ H then (if true = true then (1 : ℝ) else 0) else 1))
      = ∏ e : NonDiagEdge n, if e ∈ H then p else 1 := by
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        by_cases he : e ∈ H <;> simp [he]
    _ = ∏ _e ∈ H, p := by rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = p ^ H.card := by simp

/-- **Proposition (`lem:density-bound`, `psdness.tex:759-776`)**:
for `0 < p ≤ 1/2`, `η : ℝ`, `n ≥ 2`, and `v_max : ℕ` with `(v_max : ℝ)^3 ≤ 1 / p`, the
probability that `G_{n,p}` contains a vertex subset `V` with `2 ≤ |V| ≤ v_max` and at least
`e ≥ 3 (|V| + η) log(n) / log(1/p)` internal edges is at most `5 / n^η`. -/
theorem erdosRenyi_subgraph_density_bound {n v_max : ℕ} {p η : ℝ}
    (hn : 2 ≤ n) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hvmax : (v_max : ℝ) ^ 3 ≤ p⁻¹) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      if ∃ V : Finset (Fin n), 2 ≤ V.card ∧ V.card ≤ v_max ∧
          3 * ((V.card : ℝ) + η) * (Real.log n / Real.log p⁻¹) ≤
            (((edgesInside V).filter fun e ↦ ω e = true).card : ℝ)
      then (1 : ℝ) else 0) ≤
      5 / (n : ℝ) ^ η := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hpinv_ge2 : (2 : ℝ) ≤ p⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hp0]; linarith
  have hlog_pinv_pos : 0 < Real.log p⁻¹ := Real.log_pos (by linarith)
  -- For each `v`, let `eStar v = Nat.ceil (3 * (v + η) * log n / log p⁻¹)`
  let eStar : ℕ → ℕ := fun v ↦ Nat.ceil (3 * ((v : ℝ) + η) * (Real.log n / Real.log p⁻¹))
  -- Union bound over `v ∈ Icc 2 v_max`, `V ∈ powersetCard v univ`, `H` of size `eStar v`
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      (if ∃ V : Finset (Fin n), 2 ≤ V.card ∧ V.card ≤ v_max ∧
          3 * ((V.card : ℝ) + η) * (Real.log n / Real.log p⁻¹) ≤
            (((edgesInside V).filter fun e ↦ ω e = true).card : ℝ)
        then (1 : ℝ) else 0) ≤
      ∑ v ∈ Finset.Icc 2 v_max,
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
          ∑ H ∈ (edgesInside V).powersetCard (eStar v),
            if ∀ e ∈ H, ω e = true then (1 : ℝ) else 0 := by
    intro ω
    by_cases hex : ∃ V : Finset (Fin n), 2 ≤ V.card ∧ V.card ≤ v_max ∧
        3 * ((V.card : ℝ) + η) * (Real.log n / Real.log p⁻¹) ≤
          (((edgesInside V).filter fun e ↦ ω e = true).card : ℝ)
    · rw [ite_eq_left hex]
      obtain ⟨V, hV2, hVmax, hEge⟩ := hex
      have hge_ceil : eStar V.card ≤ ((edgesInside V).filter fun e ↦ ω e = true).card :=
        Nat.ceil_le.mpr hEge
      obtain ⟨H, hHsub, hHcard⟩ := Finset.exists_subset_card_eq hge_ceil
      have hH_mem : H ∈ (edgesInside V).powersetCard (eStar V.card) :=
        Finset.mem_powersetCard.mpr ⟨hHsub.trans (Finset.filter_subset _ _), hHcard⟩
      have hH_true : ∀ e ∈ H, ω e = true := fun e he ↦ (Finset.mem_filter.mp (hHsub he)).2
      have hV_mem : V ∈ (Finset.univ : Finset (Fin n)).powersetCard V.card :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
      have hv_mem : V.card ∈ Finset.Icc 2 v_max := Finset.mem_Icc.mpr ⟨hV2, hVmax⟩
      have h1 : (1 : ℝ) ≤ ∑ H' ∈ (edgesInside V).powersetCard (eStar V.card),
          if ∀ e ∈ H', ω e = true then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = if ∀ e ∈ H, ω e = true then (1 : ℝ) else 0 := (ite_eq_left hH_true).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun H' ↦ if ∀ e ∈ H', ω e = true then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> norm_num) hH_mem
      have h2 : (1 : ℝ) ≤ ∑ V' ∈ (Finset.univ : Finset (Fin n)).powersetCard V.card,
          ∑ H' ∈ (edgesInside V').powersetCard (eStar V.card),
            if ∀ e ∈ H', ω e = true then (1 : ℝ) else 0 :=
        h1.trans (Finset.single_le_sum
          (f := fun V' ↦ ∑ H' ∈ (edgesInside V').powersetCard (eStar V.card),
            if ∀ e ∈ H', ω e = true then (1 : ℝ) else 0)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hV_mem)
      exact h2.trans (Finset.single_le_sum
        (f := fun v ↦ ∑ V' ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
          ∑ H' ∈ (edgesInside V').powersetCard (eStar v),
            if ∀ e ∈ H', ω e = true then (1 : ℝ) else 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hv_mem)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have havg := Cslib.BitString.bernoulliAverage_mono hp0.le hp1 hpt
  rw [Cslib.BitString.bernoulliAverage_sum] at havg
  simp_rw [Cslib.BitString.bernoulliAverage_sum, bernoulliAverage_all_edges_true] at havg
  -- Bound each `v`-term by `(1 / v!) * n^{-η}`!
  have hv_bound : ∀ v ∈ Finset.Icc 2 v_max,
      ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
        ∑ H ∈ (edgesInside V).powersetCard (eStar v), p ^ H.card ≤
      ((n : ℝ) ^ η)⁻¹ / (v.factorial : ℝ) := by
    intro v hv
    obtain ⟨hv2, hvle⟩ := Finset.mem_Icc.mp hv
    have hV_sum : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
        ∑ H ∈ (edgesInside V).powersetCard (eStar v), p ^ H.card =
          ((v.choose 2).choose (eStar v) : ℝ) * p ^ (eStar v) := by
      intro V hV
      have hVcard : V.card = v := (Finset.mem_powersetCard.mp hV).2
      have hEcard : (edgesInside V).card = v.choose 2 := by rw [card_edgesInside, hVcard]
      calc ∑ H ∈ (edgesInside V).powersetCard (eStar v), p ^ H.card
          = ∑ _H ∈ (edgesInside V).powersetCard (eStar v), p ^ (eStar v) :=
            Finset.sum_congr rfl fun H hH ↦ by rw [(Finset.mem_powersetCard.mp hH).2]
        _ = ((edgesInside V).powersetCard (eStar v)).card * p ^ (eStar v) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((v.choose 2).choose (eStar v) : ℝ) * p ^ (eStar v) := by
            rw [Finset.card_powersetCard, hEcard]
    rw [Finset.sum_congr rfl hV_sum, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Bound `n.choose v ≤ n^v / v!` and `(v.choose 2).choose e ≤ v^{2e}`
    have hch1 : (n.choose v : ℝ) ≤ (n : ℝ) ^ v / (v.factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < v.factorial := Nat.cast_pos.mpr (Nat.factorial_pos v)
      rw [le_div_iff₀ hfac_pos]
      have hnat : n.choose v * v.factorial ≤ n ^ v := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n v
      exact_mod_cast hnat
    have hch2 : ((v.choose 2).choose (eStar v) : ℝ) ≤ ((v : ℝ) ^ 2) ^ (eStar v) := by
      have h1 : (v.choose 2).choose (eStar v) ≤ (v.choose 2) ^ (eStar v) := by
        have hm := Nat.descFactorial_le_pow (v.choose 2) (eStar v)
        rw [Nat.descFactorial_eq_factorial_mul_choose] at hm
        exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hm
      have h2 : v.choose 2 ≤ v ^ 2 := by
        have := Nat.choose_two_right v
        calc v.choose 2 = v * (v - 1) / 2 := this
          _ ≤ v * (v - 1) := Nat.div_le_self _ _
          _ ≤ v * v := Nat.mul_le_mul_left v (Nat.sub_le v 1)
          _ = v ^ 2 := (sq v).symm
      have h3 : (v.choose 2).choose (eStar v) ≤ (v ^ 2) ^ (eStar v) :=
        h1.trans (Nat.pow_le_pow_left h2 _)
      exact_mod_cast h3
    -- Since `v ≤ v_max` and `v_max^3 ≤ p⁻¹`, `v^2 * p ≤ p^(1/3)`!
    have hv_p : (v : ℝ) ^ 2 * p ≤ p ^ ((1 : ℝ) / 3) := by
      have hv_real : (v : ℝ) ≤ v_max := by exact_mod_cast hvle
      have hv3 : (v : ℝ) ^ 3 ≤ p⁻¹ :=
        (pow_le_pow_left₀ (Nat.cast_nonneg v) hv_real 3).trans hvmax
      have hv3p : (v : ℝ) ^ 3 * p ≤ 1 := by
        calc (v : ℝ) ^ 3 * p ≤ p⁻¹ * p := mul_le_mul_of_nonneg_right hv3 hp0.le
          _ = 1 := inv_mul_cancel₀ hp0.ne'
      have hcube : ((v : ℝ) ^ 2 * p) ^ 3 ≤ (p ^ ((1 : ℝ) / 3)) ^ 3 := by
        have hrhs : (p ^ ((1 : ℝ) / 3)) ^ 3 = p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          norm_num
        rw [hrhs]
        calc ((v : ℝ) ^ 2 * p) ^ 3 = ((v : ℝ) ^ 3 * p) ^ 2 * p := by ring
          _ ≤ 1 ^ 2 * p := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hv3p 2) hp0.le
          _ = p := by ring
      have hnn1 : 0 ≤ (v : ℝ) ^ 2 * p := by positivity
      have hnn2 : 0 ≤ p ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hp0.le _
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt hnn2 (by norm_num : 3 ≠ 0)
      linarith
    -- And `(p^(1/3))^(eStar v) ≤ n^(-v - η)`!
    have hpow_le : (p ^ ((1 : ℝ) / 3)) ^ (eStar v) ≤ (n : ℝ) ^ (-(v : ℝ) - η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      have hexp_ge : 3 * ((v : ℝ) + η) * (Real.log n / Real.log p⁻¹) ≤ (eStar v : ℝ) :=
        Nat.le_ceil _
      have hlog_lhs : ((1 : ℝ) / 3 * (eStar v : ℝ)) * Real.log p ≤
          (-(v : ℝ) - η) * Real.log n := by
        rw [show Real.log p = -Real.log p⁻¹ by rw [Real.log_inv]; ring]
        have h1 : ((v : ℝ) + η) * Real.log n ≤ ((eStar v : ℝ) / 3) * Real.log p⁻¹ := by
          have := (mul_le_mul_of_nonneg_right hexp_ge hlog_pinv_pos.le)
          rw [mul_assoc, div_mul_cancel₀ _ hlog_pinv_pos.ne'] at this
          linarith
        linarith
      rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod_le : ((v : ℝ) ^ 2) ^ (eStar v) * p ^ (eStar v) ≤ (n : ℝ) ^ (-(v : ℝ) - η) := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hv_p (eStar v)).trans hpow_le
    calc (n.choose v : ℝ) * (((v.choose 2).choose (eStar v) : ℝ) * p ^ (eStar v))
        ≤ ((n : ℝ) ^ v / (v.factorial : ℝ)) * (((v : ℝ) ^ 2) ^ (eStar v) * p ^ (eStar v)) :=
          mul_le_mul hch1 (mul_le_mul_of_nonneg_right hch2 (pow_nonneg hp0.le _))
            (by positivity) (by positivity)
      _ ≤ ((n : ℝ) ^ v / (v.factorial : ℝ)) * (n : ℝ) ^ (-(v : ℝ) - η) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = ((n : ℝ) ^ (v : ℝ) * (n : ℝ) ^ (-(v : ℝ) - η)) / (v.factorial : ℝ) := by
          rw [Real.rpow_natCast]; ring
      _ = ((n : ℝ) ^ η)⁻¹ / (v.factorial : ℝ) := by
          rw [← Real.rpow_add hn_pos, show (v : ℝ) + (-(v : ℝ) - η) = -η by ring,
            Real.rpow_neg hn_pos.le]
  -- Sum `1 / v!` over `v ∈ Icc 2 v_max` (bounded by `1`, hence `≤ 5 / n^η`!)
  have hsum_inv_fact : ∑ v ∈ Finset.Icc 2 v_max, (1 : ℝ) / (v.factorial : ℝ) ≤ 1 := by
    have hle : ∀ v ∈ Finset.Icc 2 v_max,
        (1 : ℝ) / (v.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (v - 1) := by
      intro v hv
      have hv1 : 1 ≤ v := by have := (Finset.mem_Icc.mp hv).1; omega
      have h2f : (2 : ℝ) ^ (v - 1) ≤ (v.factorial : ℝ) := by
        exact_mod_cast two_pow_pred_le_factorial v hv1
      rw [_root_.one_div_pow, one_div, one_div]
      exact inv_anti₀ (by positivity) h2f
    calc ∑ v ∈ Finset.Icc 2 v_max, (1 : ℝ) / (v.factorial : ℝ)
        ≤ ∑ v ∈ Finset.Icc 2 v_max, (1 / 2 : ℝ) ^ (v - 1) := Finset.sum_le_sum hle
      _ ≤ ∑ j ∈ Finset.range v_max, (1 / 2 : ℝ) ^ (j + 1) := by
          have hsub : (Finset.Icc 2 v_max).image (fun v ↦ v - 2) ⊆ Finset.range v_max := by
            intro j hj
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
            rw [Finset.mem_range]
            have hv1 := (Finset.mem_Icc.mp hv).1
            have hv2 := (Finset.mem_Icc.mp hv).2
            omega
          have heq : ∑ v ∈ Finset.Icc 2 v_max, (1 / 2 : ℝ) ^ (v - 1) =
              ∑ j ∈ (Finset.Icc 2 v_max).image (fun v ↦ v - 2), (1 / 2 : ℝ) ^ (j + 1) := by
            refine Finset.sum_bij (fun v _ ↦ v - 2) (fun v hv ↦ Finset.mem_image_of_mem _ hv)
              ?_ ?_ ?_
            · intro a ha b hb hEq
              have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
            · intro j hj
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj; exact ⟨v, hv, rfl⟩
            · intro v hv
              have := (Finset.mem_Icc.mp hv).1; congr 1; omega
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range v_max, (1 / 2 : ℝ) ^ j := by
          simp_rw [pow_succ', Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v_max := by positivity
          have : ((1 / 2 : ℝ) ^ v_max - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ v_max := by ring
          linarith
      _ = 1 := by norm_num
  calc _ ≤ ∑ v ∈ Finset.Icc 2 v_max,
          ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
            ∑ H ∈ (edgesInside V).powersetCard (eStar v), p ^ H.card := havg
    _ ≤ ∑ v ∈ Finset.Icc 2 v_max, ((n : ℝ) ^ η)⁻¹ / (v.factorial : ℝ) :=
        Finset.sum_le_sum hv_bound
    _ = ((n : ℝ) ^ η)⁻¹ * ∑ v ∈ Finset.Icc 2 v_max, (1 : ℝ) / (v.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ ≤ ((n : ℝ) ^ η)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum_inv_fact (by positivity)
    _ ≤ 5 / (n : ℝ) ^ η := by
        rw [mul_one, div_eq_mul_inv]
        have : (0 : ℝ) ≤ ((n : ℝ) ^ η)⁻¹ := by positivity
        linarith

/-- **Corollary (`cor:2-sparse`, `psdness.tex:784-787`)**:
for `n ≥ 4`, `0 < p ≤ n^{-1/2}` (i.e. `d = n * p ≤ n^{1/2}`), and `v_max ≤ n^{1/6}` (which
includes `n^{0.16}`), every subgraph of `G_{n,p}` of size `≤ v_max` is `7`-sparse with failure
probability at most `5 / n^2`. -/
theorem erdosRenyi_seven_sparse {n v_max : ℕ} {p : ℝ}
    (hn : 4 ≤ n) (hp0 : 0 < p) (hp_le : p ≤ (n : ℝ) ^ (-(1 : ℝ) / 2))
    (hvmax : (v_max : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 2)) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      @ite ℝ (IsLocallySparse v_max 7 ω) (Classical.propDecidable _) 0 1) ≤
      5 / (n : ℝ) ^ (2 : ℕ) := by
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hp12 : p ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h4
    calc p ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := hp_le
      _ = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le]
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hsqrt
      _ = 1 / 2 := by norm_num
  have hpinv_ge : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ p⁻¹ := by
    have h1 : p ≤ ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
      simpa [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le] using hp_le
    rw [le_inv_comm₀ (by positivity) hp0]
    exact h1
  have hvmax_p : (v_max : ℝ) ^ 3 ≤ p⁻¹ := hvmax.trans hpinv_ge
  have hlog_ratio : Real.log (n : ℝ) / Real.log p⁻¹ ≤ 2 := by
    have hlog_ge : (1 / 2 : ℝ) * Real.log n ≤ Real.log p⁻¹ := by
      have := Real.log_le_log (by positivity) hpinv_ge
      rwa [Real.log_rpow hn_pos] at this
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbound := erdosRenyi_subgraph_density_bound (n := n) (v_max := v_max) (p := p) (η := 2)
    (by omega) hp0 hp12 hvmax_p
  rw [Real.rpow_two] at hbound
  refine (Cslib.BitString.bernoulliAverage_mono hp0.le (by linarith) fun ω ↦ ?_).trans hbound
  by_cases hsp : IsLocallySparse v_max 7 ω
  · rw [ite_eq_left hsp]; split_ifs <;> norm_num
  · rw [ite_eq_right hsp]
    have hex : ∃ V : Finset (Fin n), 2 ≤ V.card ∧ V.card ≤ v_max ∧
        3 * ((V.card : ℝ) + 2) * (Real.log n / Real.log p⁻¹) ≤
          (((edgesInside V).filter fun e ↦ ω e = true).card : ℝ) := by
      unfold IsLocallySparse at hsp
      push Not at hsp
      obtain ⟨V, hVle, hEgt⟩ := hsp
      have hEle_choose : ((edgesInside V).filter fun e ↦ ω e = true).card ≤ V.card.choose 2 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_edgesInside V)
      have hVge16 : 16 ≤ V.card := by
        by_contra hlt
        have hch_le : V.card.choose 2 ≤ 7 * V.card := by
          rw [Nat.choose_two_right]
          have h1 : V.card * (V.card - 1) ≤ V.card * 14 := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      refine ⟨V, by omega, hVle, ?_⟩
      have h7V : (7 * V.card : ℝ) ≤ (((edgesInside V).filter fun e ↦ ω e = true).card : ℝ) := by
        exact_mod_cast hEgt.le
      have hV16 : (16 : ℝ) ≤ V.card := by exact_mod_cast hVge16
      calc 3 * ((V.card : ℝ) + 2) * (Real.log n / Real.log p⁻¹)
          ≤ 3 * ((V.card : ℝ) + 2) * 2 :=
            mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
        _ = 6 * (V.card : ℝ) + 12 := by ring
        _ ≤ 7 * (V.card : ℝ) := by linarith
        _ ≤ _ := h7V
    rw [ite_eq_left hex]

/-! ### Conditioning negligibility (`lem:conditioning-is-negligible`, `psdness.tex:854`) -/

/-- **Lemma (`lem:conditioning-is-negligible`, `psdness.tex:854-879`)**:
for any proper ribbon `R` with `|V(R)| ≤ D_V`, `0 < p ≤ 1/2`, and `8 * D_V^4 * p ≤ 1`,
summing over all proper superribbons `U ⊃ R` on the same vertex set `V(R)` with `1 ≤ k` extra
edges gives total relative perturbation at most `8 * D_V^4 * p` (specifically `≤ 1` when
`8 * D_V^4 * p ≤ 1`, and `o(1)` under the conditions of Theorem 1.1). -/
theorem conditioning_is_negligible {n D_V : ℕ} {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (R : Ribbon n) (hRV : R.V.card ≤ D_V)
    (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (c : Finset (NonDiagEdge n) → ℝ)
    (hc : ∀ E_extra : Finset (NonDiagEdge n),
      |c E_extra| ≤ (2 * ((R.V.card : ℝ) ^ 2) * Real.sqrt p) ^ E_extra.card) :
    ∑ E_extra ∈ ((edgesInside R.V \ R.edgeSupport).powerset.filter fun S ↦ S.Nonempty),
        (Real.sqrt (p / (1 - p))) ^ E_extra.card * |c E_extra| ≤
      8 * (D_V : ℝ) ^ 4 * p := by
  classical
  set A := edgesInside R.V \ R.edgeSupport
  have h1p : 1 / 2 ≤ 1 - p := by linarith
  have hsqrt_le : Real.sqrt (p / (1 - p)) ≤ 2 * Real.sqrt p := by
    have h1 : p / (1 - p) ≤ 2 * p := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (2 * p) = Real.sqrt 2 * Real.sqrt p := Real.sqrt_mul (by norm_num) p
    have h4 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg p)]
  have hA_card : (A.card : ℝ) ≤ (D_V : ℝ) ^ 2 := by
    have h1 : A.card ≤ R.V.card.choose 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans_eq (card_edgesInside R.V)
    have h2 : R.V.card.choose 2 ≤ R.V.card ^ 2 := by
      rw [Nat.choose_two_right]
      calc R.V.card * (R.V.card - 1) / 2 ≤ R.V.card * (R.V.card - 1) := Nat.div_le_self _ _
        _ ≤ R.V.card * R.V.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = R.V.card ^ 2 := (sq _).symm
    have h3 : A.card ≤ D_V ^ 2 := h1.trans (h2.trans (Nat.pow_le_pow_left hRV 2))
    exact_mod_cast h3
  set r : ℝ := 4 * (D_V : ℝ) ^ 4 * p
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 2 := by linarith
  -- Bound each term by `(4 * D_V^2 * p)^|S|`, then group by `m = |S| ≥ 1`!
  have hterm : ∀ S ∈ A.powerset.filter Finset.Nonempty,
      (Real.sqrt (p / (1 - p))) ^ S.card * |c S| ≤ (4 * (D_V : ℝ) ^ 2 * p) ^ S.card := by
    intro S _
    have hRV_r : (R.V.card : ℝ) ≤ D_V := by exact_mod_cast hRV
    have hc' : |c S| ≤ (2 * (D_V : ℝ) ^ 2 * Real.sqrt p) ^ S.card :=
      (hc S).trans (pow_le_pow_left₀ (by positivity)
        (by gcongr) S.card)
    calc (Real.sqrt (p / (1 - p))) ^ S.card * |c S|
        ≤ (2 * Real.sqrt p) ^ S.card * (2 * (D_V : ℝ) ^ 2 * Real.sqrt p) ^ S.card :=
          mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _) hc'
            (abs_nonneg _) (by positivity)
      _ = (2 * Real.sqrt p * (2 * (D_V : ℝ) ^ 2 * Real.sqrt p)) ^ S.card := (mul_pow _ _ _).symm
      _ = (4 * (D_V : ℝ) ^ 2 * (Real.sqrt p * Real.sqrt p)) ^ S.card := by congr 1; ring
      _ = (4 * (D_V : ℝ) ^ 2 * p) ^ S.card := by rw [Real.mul_self_sqrt hp0.le]
  have hsum_bin : ∑ S ∈ A.powerset.filter Finset.Nonempty, (4 * (D_V : ℝ) ^ 2 * p) ^ S.card =
      ∑ m ∈ Finset.Icc 1 A.card, (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m := by
    have hfiber : A.powerset.filter Finset.Nonempty =
        (Finset.Icc 1 A.card).biUnion fun m ↦ A.powersetCard m := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSA, hSne⟩
        exact ⟨S.card, ⟨Finset.card_pos.mpr hSne, Finset.card_le_card hSA⟩, hSA, rfl⟩
      · rintro ⟨m, ⟨hm1, _⟩, hSA, hScard⟩
        exact ⟨hSA, Finset.card_pos.mp (by omega)⟩
    rw [hfiber, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      calc ∑ S ∈ A.powersetCard m, (4 * (D_V : ℝ) ^ 2 * p) ^ S.card
          = ∑ _S ∈ A.powersetCard m, (4 * (D_V : ℝ) ^ 2 * p) ^ m :=
            Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
        _ = (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m := by
            simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hm_le : ∀ m ∈ Finset.Icc 1 A.card,
      (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m ≤ r ^ m := by
    intro m _
    have hch : (A.card.choose m : ℝ) ≤ (A.card : ℝ) ^ m := by
      have hm := Nat.descFactorial_le_pow A.card m
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hm
      exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hm
    calc (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m
        ≤ ((D_V : ℝ) ^ 2) ^ m * (4 * (D_V : ℝ) ^ 2 * p) ^ m :=
          mul_le_mul_of_nonneg_right (hch.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_card m))
            (by positivity)
      _ = ((D_V : ℝ) ^ 2 * (4 * (D_V : ℝ) ^ 2 * p)) ^ m := (mul_pow _ _ _).symm
      _ = r ^ m := by congr 1; simp only [r]; ring
  calc ∑ S ∈ A.powerset.filter Finset.Nonempty, (Real.sqrt (p / (1 - p))) ^ S.card * |c S|
      ≤ ∑ S ∈ A.powerset.filter Finset.Nonempty, (4 * (D_V : ℝ) ^ 2 * p) ^ S.card :=
        Finset.sum_le_sum hterm
    _ = ∑ m ∈ Finset.Icc 1 A.card, (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m := hsum_bin
    _ ≤ ∑ m ∈ Finset.Icc 1 A.card, r ^ m := Finset.sum_le_sum hm_le
    _ ≤ r * ∑ j ∈ Finset.range A.card, r ^ j := by
        rw [Finset.mul_sum]
        have heq : ∑ m ∈ Finset.Icc 1 A.card, r ^ m =
            ∑ j ∈ (Finset.Icc 1 A.card).image (fun m ↦ m - 1), r * r ^ j := by
          refine Finset.sum_bij (fun m _ ↦ m - 1) (fun m hm ↦ Finset.mem_image_of_mem _ hm)
            ?_ ?_ ?_
          · intro a ha b hb hEq
            have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
          · intro j hj; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj; exact ⟨m, hm, rfl⟩
          · intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [← pow_succ', Nat.sub_add_cancel hm1]
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro j hj
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_range]
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hm2 := (Finset.mem_Icc.mp hm).2
        omega
    _ ≤ r * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hr_nn
        calc ∑ j ∈ Finset.range A.card, r ^ j
            ≤ ∑ j ∈ Finset.range A.card, (1 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_nn hr_le j
          _ ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ A.card := by positivity
              have : ((1 / 2 : ℝ) ^ A.card - 1) / (1 / 2 - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ A.card := by ring
              linarith
    _ = 8 * (D_V : ℝ) ^ 4 * p := by simp only [r]; ring

end Papers.arxiv_2111_09250
