module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xenia Fisenko, Sotiris Konstantinou-Rizos,
   Pavlos Xenitidis, "A discrete Darboux-Lax scheme for integrable difference equations",
   arXiv:2109.10372 (v1), https://arxiv.org/abs/2109.10372, DOI:
   https://doi.org/10.1016/j.chaos.2022.112059. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10372.AdlerYamilov
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Auto-Bäcklund Transformations and Bianchi Superposition for the Adler-Yamilov System

Formalization of Subsection 4.1 (Darboux-Lax scheme for the Adler-Yamilov system, Cases 1 and 2,
and Bianchi superposition) of Fisenko, Konstantinou-Rizos, and Xenitidis (`arXiv:2109.10372v1`).

## Main declarations

- `Papers.arxiv_2109_10372.ayDarbouxB`, `Papers.arxiv_2109_10372.ayDarbouxB_det`: first-case
  Darboux matrix Eq. (27) (`c₁ = 0, c₂ = 1`) and its determinant `λ + ε`.
- `Papers.arxiv_2109_10372.IsAYBacklund1Nondeg`, `Papers.arxiv_2109_10372.IsAYBacklund1`:
  auto-Bäcklund transformation Eq. (28) (Eq. (28a), Eq. (28b)).
- `Papers.arxiv_2109_10372.ayDarbouxB_determining_iff_backlund1`,
  `Papers.arxiv_2109_10372.ayDarbouxB_isDarbouxTransform`,
  `Papers.arxiv_2109_10372.ayDarbouxB_maps_fundamental_solutions`,
  `Papers.arxiv_2109_10372.ayDarbouxB_preserves_compatibility_at`,
  `Papers.arxiv_2109_10372.ayDarbouxB_preserves_compatibility`,
  `Papers.arxiv_2109_10372.ayDarbouxB_det_const`: instantiation of Section 3's Darboux
  framework on `ayDarbouxB`.
- `Papers.arxiv_2109_10372.isAdlerYamilovSolution_of_backlund1`: forward preservation of
  Adler-Yamilov solutions under Eq. (28).
- `Papers.arxiv_2109_10372.IsAYBacklund1InvNondeg`, `Papers.arxiv_2109_10372.IsAYBacklund1Inv`,
  `Papers.arxiv_2109_10372.isAYBacklund1_iff_inv`,
  `Papers.arxiv_2109_10372.isAdlerYamilovSolution_of_backlund1Inv`: rearranged inverse form
  Eq. (29) and converse preservation of Adler-Yamilov solutions.
- `Papers.arxiv_2109_10372.ayDarbouxB_bianchi_iff`: Bianchi four-matrix permutability equivalence
  deriving the nonlinear superposition principle Eq. (30).
- `Papers.arxiv_2109_10372.ayDarbouxC`, `Papers.arxiv_2109_10372.ayDarbouxC_mul_ayDarbouxB`,
  `Papers.arxiv_2109_10372.ayDarbouxC_determining_iff`,
  `Papers.arxiv_2109_10372.ayDarbouxC_isDarbouxTransform`: second-case Darboux matrix
  Eq. (31) (`c₁ = 1, c₂ = 0`) and its inverse Bäcklund relation.

## Source correspondence

- `FKX_2021.tex` (`arXiv:2109.10372v1`), Subsection 4.1 (Cases 1 and 2):
  Eq. (27), Eq. (28), Eq. (29), Eq. (30), and Eq. (31).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10372

section Case1AndCase2Darboux

variable {𝕜 : Type*} [Field 𝕜]

/-- First-case discrete Darboux matrix `B(q_{00}, p̃_{00}; ε, λ)` (`c₁ = 0, c₂ = 1, g⁽¹⁾ = 1`)
from Eq. (27) (Subsection 4.1, lines 374-385). -/
@[expose, nolint defsWithUnderscore]
def ayDarbouxB (q₀₀ ptilde₀₀ ε lam : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  lam • mat2 0 0 0 1 + mat2 1 (-ptilde₀₀) (-q₀₀) (ε + ptilde₀₀ * q₀₀)

theorem ayDarbouxB_eq (q₀₀ ptilde₀₀ ε lam : 𝕜) :
    ayDarbouxB q₀₀ ptilde₀₀ ε lam =
      mat2 1 (-ptilde₀₀) (-q₀₀) (lam + ε + ptilde₀₀ * q₀₀) := by
  simp only [ayDarbouxB, mat2_smul, smul_eq_mul, mul_zero, mul_one, mat2_add, zero_add]
  rw [mat2_eq_iff]
  refine ⟨rfl, rfl, rfl, by ring⟩

/-- Constant-in-lattice determinant `det B(q_{00}, p̃_{00}; ε, λ) = λ + ε` (Subsection 4.1,
line 371). -/
@[simp]
theorem ayDarbouxB_det (q₀₀ ptilde₀₀ ε lam : 𝕜) :
    (ayDarbouxB q₀₀ ptilde₀₀ ε lam).det = lam + ε := by
  rw [ayDarbouxB_eq, mat2_det]
  ring

/-- Nondegeneracy condition for the first auto-Bäcklund transformation Eq. (28):
`1 + p̃_{00} q_{10} ≠ 0` and `1 + p̃_{00} q_{01} ≠ 0` on every lattice site. -/
@[expose, nolint defsWithUnderscore]
def IsAYBacklund1Nondeg (q ptilde : ℤ × ℤ → 𝕜) : Prop :=
  ∀ n m : ℤ, 1 + ptilde (n, m) * q (n + 1, m) ≠ 0 ∧ 1 + ptilde (n, m) * q (n, m + 1) ≠ 0

/-- First auto-Bäcklund transformation Eq. (28) (Eq. (28a) and Eq. (28b),
Subsection 4.1, lines 387-396) with Bäcklund parameter `ε`. -/
@[expose, nolint defsWithUnderscore]
def IsAYBacklund1 (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜) : Prop :=
  IsAYBacklund1Nondeg q ptilde ∧
  (∀ n m : ℤ,
    ptilde (n + 1, m) = p (n, m) + (α - ε) / (1 + ptilde (n, m) * q (n + 1, m)) * ptilde (n, m) ∧
    qtilde (n + 1, m) = q (n, m) - (α - ε) / (1 + ptilde (n, m) * q (n + 1, m)) * q (n + 1, m)) ∧
  (∀ n m : ℤ,
    ptilde (n, m + 1) = p (n, m) + (β - ε) / (1 + ptilde (n, m) * q (n, m + 1)) * ptilde (n, m) ∧
    qtilde (n, m + 1) = q (n, m) - (β - ε) / (1 + ptilde (n, m) * q (n, m + 1)) * q (n, m + 1))

private theorem ayDarbouxB_edge_iff (a ε p0 q0 q1 pt0 pt1 qt1 : 𝕜) (hd : 1 + pt0 * q1 ≠ 0) :
    (∀ lam : 𝕜,
      ayLaxMatrix pt0 qt1 a lam * ayDarbouxB q0 pt0 ε lam =
        ayDarbouxB q1 pt1 ε lam * ayLaxMatrix p0 q1 a lam) ↔
      pt1 = p0 + (a - ε) / (1 + pt0 * q1) * pt0 ∧
      qt1 = q0 - (a - ε) / (1 + pt0 * q1) * q1 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [ayLaxMatrix_eq, ayDarbouxB_eq, zero_add, mat2_mul, mat2_eq_iff,
      one_mul, mul_one] at h0
    rcases h0 with ⟨h11, h12, h21, _⟩
    have hqt1 : qt1 = q0 - (a - ε) / (1 + pt0 * q1) * q1 := by
      apply mul_right_cancel₀ hd
      rw [sub_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd]
      linear_combination h21 + q1 * h11
    have hdenQ : qt1 * (1 + pt0 * q1) = q0 * (1 + pt0 * q1) - (a - ε) * q1 := by
      rw [hqt1, sub_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd]
      ring
    have hmul :
        ((a + pt0 * qt1) * -pt0 + pt0 * (ε + pt0 * q0)) * (1 + pt0 * q1) =
          -(a * (1 + pt0 * q1) + pt0 * (qt1 * (1 + pt0 * q1))) * pt0 +
            pt0 * (ε + pt0 * q0) * (1 + pt0 * q1) := by
      ring
    have h12' := congrArg (· * (1 + pt0 * q1)) h12
    rw [hmul, hdenQ] at h12'
    refine ⟨?_, hqt1⟩
    apply mul_right_cancel₀ hd
    rw [add_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd]
    linear_combination h12'
  · rintro ⟨hp1, hq1⟩ lam
    have hdenP : pt1 * (1 + pt0 * q1) = p0 * (1 + pt0 * q1) + (a - ε) * pt0 := by
      rw [hp1, add_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd]
      ring
    have hdenQ : qt1 * (1 + pt0 * q1) = q0 * (1 + pt0 * q1) - (a - ε) * q1 := by
      rw [hq1, sub_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd]
      ring
    simp only [ayLaxMatrix_eq, ayDarbouxB_eq, mat2_mul, mat2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply mul_right_cancel₀ hd
      have lhs1 :
          ((lam + a + pt0 * qt1) * 1 + pt0 * -q0) * (1 + pt0 * q1) =
            (lam + a) * (1 + pt0 * q1) + pt0 * (qt1 * (1 + pt0 * q1)) -
              pt0 * q0 * (1 + pt0 * q1) := by ring
      have rhs1 :
          (1 * (lam + a + p0 * q1) + -pt1 * q1) * (1 + pt0 * q1) =
            (lam + a + p0 * q1) * (1 + pt0 * q1) - q1 * (pt1 * (1 + pt0 * q1)) := by ring
      rw [lhs1, rhs1, hdenP, hdenQ]; ring
    · apply mul_right_cancel₀ hd
      have lhs2 :
          ((lam + a + pt0 * qt1) * -pt0 + pt0 * (lam + ε + pt0 * q0)) * (1 + pt0 * q1) =
            -(lam + a) * pt0 * (1 + pt0 * q1) - pt0 ^ 2 * (qt1 * (1 + pt0 * q1)) +
              pt0 * (lam + ε + pt0 * q0) * (1 + pt0 * q1) := by ring
      have rhs2 :
          (1 * p0 + -pt1 * 1) * (1 + pt0 * q1) =
            p0 * (1 + pt0 * q1) - pt1 * (1 + pt0 * q1) := by ring
      rw [lhs2, rhs2, hdenP, hdenQ]; ring
    · apply mul_right_cancel₀ hd
      have lhs3 :
          (qt1 * 1 + 1 * -q0) * (1 + pt0 * q1) =
            qt1 * (1 + pt0 * q1) - q0 * (1 + pt0 * q1) := by ring
      have rhs3 :
          (-q1 * (lam + a + p0 * q1) + (lam + ε + pt1 * q1) * q1) * (1 + pt0 * q1) =
            (-q1 * (lam + a + p0 * q1) + (lam + ε) * q1) * (1 + pt0 * q1) +
              q1 ^ 2 * (pt1 * (1 + pt0 * q1)) := by ring
      rw [lhs3, rhs3, hdenP, hdenQ]; ring
    · apply mul_right_cancel₀ hd
      have lhs4 :
          (qt1 * -pt0 + 1 * (lam + ε + pt0 * q0)) * (1 + pt0 * q1) =
            -pt0 * (qt1 * (1 + pt0 * q1)) + (lam + ε + pt0 * q0) * (1 + pt0 * q1) := by ring
      have rhs4 :
          (-q1 * p0 + (lam + ε + pt1 * q1) * 1) * (1 + pt0 * q1) =
            (-q1 * p0 + lam + ε) * (1 + pt0 * q1) + q1 * (pt1 * (1 + pt0 * q1)) := by ring
      rw [lhs4, rhs4, hdenP, hdenQ]; ring

/-- Equivalence between the Darboux covariance equations Eq. (17) for `ayDarbouxB`
and the auto-Bäcklund system Eq. (28) (Subsection 4.1, lines 386-397). -/
theorem ayDarbouxB_determining_iff_backlund1 (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hnd : IsAYBacklund1Nondeg q ptilde) :
    ((∀ (lam : 𝕜) (n m : ℤ),
        ayLaxMatrix (ptilde (n, m)) (qtilde (n + 1, m)) α lam *
          ayDarbouxB (q (n, m)) (ptilde (n, m)) ε lam =
        ayDarbouxB (q (n + 1, m)) (ptilde (n + 1, m)) ε lam *
          ayLaxMatrix (p (n, m)) (q (n + 1, m)) α lam) ∧
     (∀ (lam : 𝕜) (n m : ℤ),
        ayLaxMatrix (ptilde (n, m)) (qtilde (n, m + 1)) β lam *
          ayDarbouxB (q (n, m)) (ptilde (n, m)) ε lam =
        ayDarbouxB (q (n, m + 1)) (ptilde (n, m + 1)) ε lam *
          ayLaxMatrix (p (n, m)) (q (n, m + 1)) β lam)) ↔
      IsAYBacklund1 α β ε p q ptilde qtilde := by
  constructor
  · rintro ⟨hN, hM⟩
    refine ⟨hnd, fun n m ↦ ?_, fun n m ↦ ?_⟩
    · exact (ayDarbouxB_edge_iff α ε _ _ _ _ _ _ (hnd n m).1).mp (fun lam ↦ hN lam n m)
    · exact (ayDarbouxB_edge_iff β ε _ _ _ _ _ _ (hnd n m).2).mp (fun lam ↦ hM lam n m)
  · rintro ⟨_, hBn, hBm⟩
    refine ⟨fun lam n m ↦ ?_, fun lam n m ↦ ?_⟩
    · exact (ayDarbouxB_edge_iff α ε _ _ _ _ _ _ (hnd n m).1).mpr (hBn n m) lam
    · exact (ayDarbouxB_edge_iff β ε _ _ _ _ _ _ (hnd n m).2).mpr (hBm n m) lam

/-- Instantiation of Definition 3.1 (`DiscreteLaxPair.IsDarbouxTransform`) for the Case 1
Adler-Yamilov Darboux matrix `ayDarbouxB` (with determinant `λ + ε`, invertible for all
`λ ≠ -ε`). -/
theorem ayDarbouxB_isDarbouxTransform (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hBT : IsAYBacklund1 α β ε p q ptilde qtilde) :
    (ayLaxPair α β).IsDarbouxTransform (fun x ↦ (p x, q x)) (fun x ↦ (ptilde x, qtilde x))
      (fun lam x ↦ ayDarbouxB (q x) (ptilde x) ε lam) := by
  refine ⟨?_, ⟨1 - ε, fun n m ↦ ?_⟩, ?_⟩
  · have hcov := (ayDarbouxB_determining_iff_backlund1 α β ε p q ptilde qtilde hBT.1).mpr hBT
    exact ⟨fun lam n m ↦ hcov.1 lam n m, fun lam n m ↦ hcov.2 lam n m⟩
  · simp [ayDarbouxB_det]
  · refine (Set.finite_singleton (-ε)).subset fun lam hlam ↦ ?_
    change ¬ ∀ n m : ℤ, IsUnit (ayDarbouxB (q (n, m)) (ptilde (n, m)) ε lam).det at hlam
    by_contra hne
    apply hlam
    intro n m
    rw [ayDarbouxB_det]
    exact Ne.isUnit fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)

/-- Instantiation of the Proposition after Definition 3.1 (`maps_fundamental_solutions`) for
the Case 1 Adler-Yamilov Darboux matrix `ayDarbouxB` at any `λ` with `λ + ε ≠ 0`. -/
theorem ayDarbouxB_maps_fundamental_solutions (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hBT : IsAYBacklund1 α β ε p q ptilde qtilde) {lam : 𝕜} (hlam : lam + ε ≠ 0)
    {Ψ : ℤ × ℤ → Matrix (Fin 2) (Fin 2) 𝕜}
    (hΨ : (ayLaxPair α β).IsFundamentalSolution (fun x ↦ (p x, q x)) lam Ψ) :
    (ayLaxPair α β).IsFundamentalSolution (fun x ↦ (ptilde x, qtilde x)) lam
      (fun x ↦ ayDarbouxB (q x) (ptilde x) ε lam * Ψ x) :=
  (ayDarbouxB_isDarbouxTransform α β ε p q ptilde qtilde hBT).maps_fundamental_solutions
    (fun n m ↦ by rw [ayDarbouxB_det]; exact Ne.isUnit hlam) hΨ

/-- Instantiation of `DiscreteLaxPair.IsDarbouxTransform.preserves_compatibility_at` for Case 1
`ayDarbouxB` at any `λ` with `λ + ε ≠ 0`. -/
theorem ayDarbouxB_preserves_compatibility_at (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hBT : IsAYBacklund1 α β ε p q ptilde qtilde) {lam : 𝕜} (hlam : lam + ε ≠ 0)
    (hf : (ayLaxPair α β).SatisfiesCompatibilityAt (fun x ↦ (p x, q x)) lam) :
    (ayLaxPair α β).SatisfiesCompatibilityAt (fun x ↦ (ptilde x, qtilde x)) lam :=
  (ayDarbouxB_isDarbouxTransform α β ε p q ptilde qtilde hBT).preserves_compatibility_at
    (fun n m ↦ by rw [ayDarbouxB_det]; exact Ne.isUnit hlam) hf

/-- Instantiation of `DiscreteLaxPair.IsDarbouxTransform.preserves_compatibility`
for Case 1 `ayDarbouxB` over any infinite field `𝕜`. -/
theorem ayDarbouxB_preserves_compatibility [Infinite 𝕜] (α β ε : 𝕜)
    (p q ptilde qtilde : ℤ × ℤ → 𝕜) (hBT : IsAYBacklund1 α β ε p q ptilde qtilde)
    (hf : (ayLaxPair α β).SatisfiesCompatibility (fun x ↦ (p x, q x))) :
    (ayLaxPair α β).SatisfiesCompatibility (fun x ↦ (ptilde x, qtilde x)) :=
  (ayDarbouxB_isDarbouxTransform α β ε p q ptilde qtilde hBT).preserves_compatibility
    hf (ayLaxPair_commutator_poly α β (fun x ↦ (ptilde x, qtilde x)))

/-- Instantiation of `DiscreteLaxPair.IsDarbouxTransform.det_const` (Section 3, line 203) for
Case 1 `ayDarbouxB` at any spectral parameter `λ` with `λ + α ≠ 0` and `λ + β ≠ 0`. -/
theorem ayDarbouxB_det_const (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hBT : IsAYBacklund1 α β ε p q ptilde qtilde) {lam : 𝕜}
    (hα : lam + α ≠ 0) (hβ : lam + β ≠ 0) (n m : ℤ) :
    (ayDarbouxB (q (n, m)) (ptilde (n, m)) ε lam).det =
      (ayDarbouxB (q (0, 0)) (ptilde (0, 0)) ε lam).det :=
  (ayDarbouxB_isDarbouxTransform α β ε p q ptilde qtilde hBT).det_const
    (dL := fun l ↦ l + α) (dM := fun l ↦ l + β) (Ne.isUnit hα) (Ne.isUnit hβ)
    (fun g i j ↦ ayLaxMatrix_det (g (i, j)).1 (g (i + 1, j)).2 α lam)
    (fun g i j ↦ ayLaxMatrix_det (g (i, j)).1 (g (i, j + 1)).2 β lam) n m

/-- Verification of the claim in Subsection 4.1 (line 397): with `g⁽⁴⁾_{00} = p̃_{00} q_{00} + ε`
and `c₂ = 1`, Eq. (22) holds identically under Eq. (28). -/
theorem ayDarbouxB_det_B_3_satisfied (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hBT : IsAYBacklund1 α β ε p q ptilde qtilde) (n m : ℤ) :
    let g₄ : ℤ × ℤ → 𝕜 := fun x ↦ ptilde x * q x + ε
    diffN g₄ (n, m) = p (n, m) * q (n + 1, m) - ptilde (n, m) * qtilde (n + 1, m) ∧
    diffM g₄ (n, m) = p (n, m) * q (n, m + 1) - ptilde (n, m) * qtilde (n, m + 1) := by
  rcases hBT with ⟨_, hBn, hBm⟩
  dsimp only
  simp only [diffN_apply, diffM_apply]
  refine ⟨?_, ?_⟩
  · rcases hBn n m with ⟨hp1, hq1⟩
    rw [hp1, hq1]
    ring
  · rcases hBm n m with ⟨hp2, hq2⟩
    rw [hp2, hq2]
    ring

private theorem ayBacklund1_den_rel
    {pt00 pt01 q01 q10 q11 qt11 p00 α β ε : 𝕜}
    (hq10 : (q10 - q01) * (1 + p00 * q11) = -(α - β) * q11)
    (hpt01 : (pt01 - p00) * (1 + pt00 * q01) = (β - ε) * pt00)
    (hqt11 : (qt11 - q01) * (1 + pt01 * q11) = -(α - ε) * q11) :
    (1 + pt00 * qt11) * (1 + pt01 * q11) = (1 + pt00 * q10) * (1 + p00 * q11) := by
  have hid1 :
      (1 + pt00 * qt11) * (1 + pt01 * q11) =
        (1 + pt00 * q01) * (1 + pt01 * q11) + pt00 * ((qt11 - q01) * (1 + pt01 * q11)) := by
    ring
  have hid2 :
      (1 + pt00 * q01) * (1 + pt01 * q11) =
        (1 + pt00 * q01) * (1 + p00 * q11) + q11 * ((pt01 - p00) * (1 + pt00 * q01)) := by
    ring
  rw [hid1, hid2, hqt11, hpt01]
  linear_combination -pt00 * hq10

/-- Forward auto-Bäcklund theorem for Eq. (28) (Subsection 4.1, lines 399-400): if `(p, q)`
solves the Adler-Yamilov system Eq. (14) and `(p̃, q̃)` is related to `(p, q)` via Eq. (28)
with nondegenerate denominators, then `(p̃, q̃)` also solves the Adler-Yamilov system Eq. (14). -/
theorem isAdlerYamilovSolution_of_backlund1 (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hpq : IsAdlerYamilovSolution α β p q) (hBT : IsAYBacklund1 α β ε p q ptilde qtilde)
    (hnd_tilde : IsAdlerYamilovNondeg ptilde qtilde) :
    IsAdlerYamilovSolution α β ptilde qtilde := by
  rcases hpq with ⟨hnd, hp, hq⟩
  rcases hBT with ⟨hndB, hBn, hBm⟩
  refine ⟨hnd_tilde, fun n m ↦ ?_, fun n m ↦ ?_⟩
  · have d0 := hnd n m
    have dn0 := (hndB n m).1
    have dm0 := (hndB n m).2
    have dn1 := (hndB n (m + 1)).1
    have dtilde := hnd_tilde n m
    have hq10 : (q (n + 1, m) - q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) =
        -(α - β) * q (n + 1, m + 1) := by
      have h1 : q (n + 1, m) - q (n, m + 1) =
          -((α - β) / (1 + p (n, m) * q (n + 1, m + 1)) * q (n + 1, m + 1)) := by
        linear_combination hq n m
      rw [h1, neg_mul, mul_comm ((α - β) / (1 + p (n, m) * q (n + 1, m + 1))), mul_assoc,
        div_mul_cancel₀ _ d0]
      ring
    have hpt10 :
        (ptilde (n + 1, m) - p (n, m)) * (1 + ptilde (n, m) * q (n + 1, m)) =
          (α - ε) * ptilde (n, m) := by
      rw [(hBn n m).1, add_sub_cancel_left,
        mul_comm ((α - ε) / (1 + ptilde (n, m) * q (n + 1, m))), mul_assoc, div_mul_cancel₀ _ dn0]
      ring
    have hpt01 :
        (ptilde (n, m + 1) - p (n, m)) * (1 + ptilde (n, m) * q (n, m + 1)) =
          (β - ε) * ptilde (n, m) := by
      rw [(hBm n m).1, add_sub_cancel_left,
        mul_comm ((β - ε) / (1 + ptilde (n, m) * q (n, m + 1))), mul_assoc, div_mul_cancel₀ _ dm0]
      ring
    have hqt11 :
        (qtilde (n + 1, m + 1) - q (n, m + 1)) * (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) =
          -(α - ε) * q (n + 1, m + 1) := by
      rw [(hBn n (m + 1)).2, sub_sub_cancel_left, neg_mul,
        mul_comm ((α - ε) / (1 + ptilde (n, m + 1) * q (n + 1, m + 1))),
        mul_assoc, div_mul_cancel₀ _ dn1]
      ring
    have hd_rel := ayBacklund1_den_rel hq10 hpt01 hqt11
    have hmul :
        ((ptilde (n + 1, m) - ptilde (n, m + 1)) * (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) -
            (α - β) * ptilde (n, m)) *
          ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) *
            (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) = 0 := by
      have hLHS :
          (ptilde (n + 1, m) - ptilde (n, m + 1)) *
              (1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) =
            ((ptilde (n + 1, m) - p (n, m)) * (1 + ptilde (n, m) * q (n + 1, m))) *
                (1 + ptilde (n, m) * q (n, m + 1)) -
              ((ptilde (n, m + 1) - p (n, m)) * (1 + ptilde (n, m) * q (n, m + 1))) *
                (1 + ptilde (n, m) * q (n + 1, m)) := by ring
      rw [hpt10, hpt01] at hLHS
      have hterm1 :
          (ptilde (n + 1, m) - ptilde (n, m + 1)) *
              (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) *
              ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) *
                (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) =
            ((ptilde (n + 1, m) - ptilde (n, m + 1)) * (1 + ptilde (n, m) * q (n + 1, m)) *
                (1 + ptilde (n, m) * q (n, m + 1))) *
              ((1 + ptilde (n, m) * qtilde (n + 1, m + 1)) *
                (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) := by ring
      rw [sub_mul, hterm1, hLHS, hd_rel]
      have hdiff_d :
          (1 + ptilde (n, m) * q (n + 1, m)) * (1 + p (n, m) * q (n + 1, m + 1)) =
            (1 + ptilde (n, m) * q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) -
              (α - β) * ptilde (n, m) * q (n + 1, m + 1) := by
        linear_combination ptilde (n, m) * hq10
      have hdn1_exp :
          (1 + ptilde (n, m) * q (n, m + 1)) * (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) =
            (1 + ptilde (n, m) * q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) +
              (β - ε) * ptilde (n, m) * q (n + 1, m + 1) := by
        linear_combination q (n + 1, m + 1) * hpt01
      calc
        ((α - ε) * ptilde (n, m) * (1 + ptilde (n, m) * q (n, m + 1)) -
              (β - ε) * ptilde (n, m) * (1 + ptilde (n, m) * q (n + 1, m))) *
            ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + p (n, m) * q (n + 1, m + 1))) -
          (α - β) * ptilde (n, m) *
            ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) *
              (1 + ptilde (n, m + 1) * q (n + 1, m + 1)))
          = ptilde (n, m) * (1 + ptilde (n, m) * q (n + 1, m)) *
              ((α - ε) * ((1 + ptilde (n, m) * q (n, m + 1)) *
                  (1 + p (n, m) * q (n + 1, m + 1))) -
                (β - ε) * ((1 + ptilde (n, m) * q (n + 1, m)) *
                  (1 + p (n, m) * q (n + 1, m + 1))) -
                (α - β) * ((1 + ptilde (n, m) * q (n, m + 1)) *
                  (1 + ptilde (n, m + 1) * q (n + 1, m + 1)))) := by ring
        _ = 0 := by rw [hdiff_d, hdn1_exp]; ring
    have hpoly :
        (ptilde (n + 1, m) - ptilde (n, m + 1)) * (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) =
          (α - β) * ptilde (n, m) := by
      have hne : (1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) *
          (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero dn0 dm0) dn1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
    rw [sub_eq_zero]
    apply mul_right_cancel₀ dtilde
    rw [sub_mul, mul_comm ((α - β) / (1 + ptilde (n, m) * qtilde (n + 1, m + 1))),
      mul_assoc, div_mul_cancel₀ _ dtilde]
    linear_combination hpoly
  · have d0 := hnd n m
    have dn0 := (hndB n m).1
    have dm0 := (hndB n m).2
    have dn1 := (hndB n (m + 1)).1
    have dtilde := hnd_tilde n m
    have hq10 : (q (n + 1, m) - q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) =
        -(α - β) * q (n + 1, m + 1) := by
      have h1 : q (n + 1, m) - q (n, m + 1) =
          -((α - β) / (1 + p (n, m) * q (n + 1, m + 1)) * q (n + 1, m + 1)) := by
        linear_combination hq n m
      rw [h1, neg_mul, mul_comm ((α - β) / (1 + p (n, m) * q (n + 1, m + 1))), mul_assoc,
        div_mul_cancel₀ _ d0]
      ring
    have hpt01 :
        (ptilde (n, m + 1) - p (n, m)) * (1 + ptilde (n, m) * q (n, m + 1)) =
          (β - ε) * ptilde (n, m) := by
      rw [(hBm n m).1, add_sub_cancel_left,
        mul_comm ((β - ε) / (1 + ptilde (n, m) * q (n, m + 1))), mul_assoc, div_mul_cancel₀ _ dm0]
      ring
    have hqt10 :
        (qtilde (n + 1, m) - q (n, m)) * (1 + ptilde (n, m) * q (n + 1, m)) =
          -(α - ε) * q (n + 1, m) := by
      rw [(hBn n m).2, sub_sub_cancel_left, neg_mul,
        mul_comm ((α - ε) / (1 + ptilde (n, m) * q (n + 1, m))),
        mul_assoc, div_mul_cancel₀ _ dn0]
      ring
    have hqt01 :
        (qtilde (n, m + 1) - q (n, m)) * (1 + ptilde (n, m) * q (n, m + 1)) =
          -(β - ε) * q (n, m + 1) := by
      rw [(hBm n m).2, sub_sub_cancel_left, neg_mul,
        mul_comm ((β - ε) / (1 + ptilde (n, m) * q (n, m + 1))),
        mul_assoc, div_mul_cancel₀ _ dm0]
      ring
    have hqt11 :
        (qtilde (n + 1, m + 1) - q (n, m + 1)) * (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) =
          -(α - ε) * q (n + 1, m + 1) := by
      rw [(hBn n (m + 1)).2, sub_sub_cancel_left, neg_mul,
        mul_comm ((α - ε) / (1 + ptilde (n, m + 1) * q (n + 1, m + 1))),
        mul_assoc, div_mul_cancel₀ _ dn1]
      ring
    have hd_rel := ayBacklund1_den_rel hq10 hpt01 hqt11
    have hmul :
        ((qtilde (n + 1, m) - qtilde (n, m + 1)) * (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) +
            (α - β) * qtilde (n + 1, m + 1)) *
          ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) *
            (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) = 0 := by
      have hqdiff :
          (qtilde (n + 1, m) - qtilde (n, m + 1)) * (1 + ptilde (n, m) * q (n + 1, m)) *
              (1 + ptilde (n, m) * q (n, m + 1)) =
            ((qtilde (n + 1, m) - q (n, m)) * (1 + ptilde (n, m) * q (n + 1, m))) *
                (1 + ptilde (n, m) * q (n, m + 1)) -
              ((qtilde (n, m + 1) - q (n, m)) * (1 + ptilde (n, m) * q (n, m + 1))) *
                (1 + ptilde (n, m) * q (n + 1, m)) := by ring
      rw [hqt10, hqt01] at hqdiff
      have hqt11' :
          qtilde (n + 1, m + 1) * (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) =
            q (n, m + 1) * (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) -
              (α - ε) * q (n + 1, m + 1) := by
        linear_combination hqt11
      have hterm1 :
          (qtilde (n + 1, m) - qtilde (n, m + 1)) *
              (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) *
              ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) *
                (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) =
            ((qtilde (n + 1, m) - qtilde (n, m + 1)) * (1 + ptilde (n, m) * q (n + 1, m)) *
                (1 + ptilde (n, m) * q (n, m + 1))) *
              ((1 + ptilde (n, m) * qtilde (n + 1, m + 1)) *
                (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) := by ring
      have hterm2 :
          (α - β) * qtilde (n + 1, m + 1) *
              ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) *
                (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) =
            (α - β) * (qtilde (n + 1, m + 1) * (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) *
              (1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) := by ring
      rw [add_mul, hterm1, hqdiff, hd_rel, hterm2, hqt11']
      have hq10_exp :
          q (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1)) =
            q (n, m + 1) * (1 + p (n, m) * q (n + 1, m + 1)) - (α - β) * q (n + 1, m + 1) := by
        linear_combination hq10
      have hdn0_exp :
          (1 + ptilde (n, m) * q (n + 1, m)) * (1 + p (n, m) * q (n + 1, m + 1)) =
            (1 + ptilde (n, m) * q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) -
              (α - β) * ptilde (n, m) * q (n + 1, m + 1) := by
        linear_combination ptilde (n, m) * hq10
      have hdn1_exp :
          (1 + ptilde (n, m) * q (n, m + 1)) * (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) =
            (1 + ptilde (n, m) * q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) +
              (β - ε) * ptilde (n, m) * q (n + 1, m + 1) := by
        linear_combination q (n + 1, m + 1) * hpt01
      have hstep :
          (-(α - ε) * q (n + 1, m) * (1 + ptilde (n, m) * q (n, m + 1)) -
                -(β - ε) * q (n, m + 1) * (1 + ptilde (n, m) * q (n + 1, m))) *
              ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + p (n, m) * q (n + 1, m + 1))) +
            (α - β) * (q (n, m + 1) * (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) -
                (α - ε) * q (n + 1, m + 1)) *
              (1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) =
            (1 + ptilde (n, m) * q (n + 1, m)) *
              (-(α - ε) * (q (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1))) *
                  (1 + ptilde (n, m) * q (n, m + 1)) +
                (β - ε) * q (n, m + 1) *
                  ((1 + ptilde (n, m) * q (n + 1, m)) * (1 + p (n, m) * q (n + 1, m + 1))) +
                (α - β) * q (n, m + 1) *
                  ((1 + ptilde (n, m) * q (n, m + 1)) *
                    (1 + ptilde (n, m + 1) * q (n + 1, m + 1))) -
                (α - β) * (α - ε) * q (n + 1, m + 1) *
                  (1 + ptilde (n, m) * q (n, m + 1))) := by ring
      rw [hstep, hq10_exp, hdn0_exp, hdn1_exp]
      ring
    have hpoly :
        (qtilde (n + 1, m) - qtilde (n, m + 1)) * (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) =
          -(α - β) * qtilde (n + 1, m + 1) := by
      have hne : (1 + ptilde (n, m) * q (n + 1, m)) * (1 + ptilde (n, m) * q (n, m + 1)) *
          (1 + ptilde (n, m + 1) * q (n + 1, m + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero dn0 dm0) dn1
      exact eq_of_sub_eq_zero (by linear_combination (mul_eq_zero.mp hmul).resolve_right hne)
    rw [add_eq_zero_iff_eq_neg]
    apply mul_right_cancel₀ dtilde
    rw [neg_mul, mul_comm ((α - β) / (1 + ptilde (n, m) * qtilde (n + 1, m + 1))),
      mul_assoc, div_mul_cancel₀ _ dtilde]
    linear_combination hpoly

/-- Nondegeneracy condition for the rearranged inverse Bäcklund equations Eq. (29):
`α - ε - p̃_{00}(q_{00} - q̃_{10}) ≠ 0` and `β - ε - p̃_{00}(q_{00} - q̃_{01}) ≠ 0`. -/
@[expose, nolint defsWithUnderscore]
def IsAYBacklund1InvNondeg (α β ε : 𝕜) (q ptilde qtilde : ℤ × ℤ → 𝕜) : Prop :=
  ∀ n m : ℤ,
    α - ε - ptilde (n, m) * (q (n, m) - qtilde (n + 1, m)) ≠ 0 ∧
    β - ε - ptilde (n, m) * (q (n, m) - qtilde (n, m + 1)) ≠ 0

/-- Rearranged inverse form Eq. (29) (Eq. (29a) and Eq. (29b),
Subsection 4.1, lines 400-409) solving for `q_{10}, q_{01}, p_{00}`. -/
@[expose, nolint defsWithUnderscore]
def IsAYBacklund1Inv (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜) : Prop :=
  IsAYBacklund1InvNondeg α β ε q ptilde qtilde ∧
  (∀ n m : ℤ,
    q (n + 1, m) =
      (q (n, m) - qtilde (n + 1, m)) /
        (α - ε - ptilde (n, m) * (q (n, m) - qtilde (n + 1, m))) ∧
    p (n, m) =
      ptilde (n + 1, m) -
        ptilde (n, m) * (α - ε - ptilde (n, m) * (q (n, m) - qtilde (n + 1, m)))) ∧
  (∀ n m : ℤ,
    q (n, m + 1) =
      (q (n, m) - qtilde (n, m + 1)) /
        (β - ε - ptilde (n, m) * (q (n, m) - qtilde (n, m + 1))) ∧
    p (n, m) =
      ptilde (n, m + 1) -
        ptilde (n, m) * (β - ε - ptilde (n, m) * (q (n, m) - qtilde (n, m + 1))))

private theorem ayBacklund1_edge_iff_inv (a ε p0 q0 q1 pt0 pt1 qt1 : 𝕜)
    (hd1 : 1 + pt0 * q1 ≠ 0) (hd2 : a - ε - pt0 * (q0 - qt1) ≠ 0) :
    (pt1 = p0 + (a - ε) / (1 + pt0 * q1) * pt0 ∧
      qt1 = q0 - (a - ε) / (1 + pt0 * q1) * q1) ↔
      (q1 = (q0 - qt1) / (a - ε - pt0 * (q0 - qt1)) ∧
        p0 = pt1 - pt0 * (a - ε - pt0 * (q0 - qt1))) := by
  constructor
  · rintro ⟨hp1, hq1⟩
    have hdenQ : qt1 * (1 + pt0 * q1) = q0 * (1 + pt0 * q1) - (a - ε) * q1 := by
      rw [hq1, sub_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd1]
      ring
    have hdiff : (q0 - qt1) * (1 + pt0 * q1) = (a - ε) * q1 := by linear_combination -hdenQ
    have hq' : q1 = (q0 - qt1) / (a - ε - pt0 * (q0 - qt1)) :=
      (eq_div_iff hd2).mpr (by linear_combination -hdiff)
    refine ⟨hq', ?_⟩
    have hdenP : pt1 * (1 + pt0 * q1) = p0 * (1 + pt0 * q1) + (a - ε) * pt0 := by
      rw [hp1, add_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd1]
      ring
    have hid : pt0 * (a - ε - pt0 * (q0 - qt1)) * (1 + pt0 * q1) = (a - ε) * pt0 := by
      have h1 :
          pt0 * (a - ε - pt0 * (q0 - qt1)) * (1 + pt0 * q1) =
            (a - ε) * pt0 * (1 + pt0 * q1) - pt0 ^ 2 * ((q0 - qt1) * (1 + pt0 * q1)) := by
        ring
      rw [h1, hdiff]; ring
    apply mul_right_cancel₀ hd1
    have hmul :
        (pt1 - pt0 * (a - ε - pt0 * (q0 - qt1))) * (1 + pt0 * q1) =
          pt1 * (1 + pt0 * q1) - pt0 * (a - ε - pt0 * (q0 - qt1)) * (1 + pt0 * q1) := by ring
    rw [hmul, hdenP, hid]; ring
  · rintro ⟨hq1, hp1⟩
    have hmulQ : q1 * (a - ε - pt0 * (q0 - qt1)) = q0 - qt1 := by rw [hq1, div_mul_cancel₀ _ hd2]
    have hdiff : (q0 - qt1) * (1 + pt0 * q1) = (a - ε) * q1 := by linear_combination -hmulQ
    have hq' : qt1 = q0 - (a - ε) / (1 + pt0 * q1) * q1 := by
      apply mul_right_cancel₀ hd1
      rw [sub_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd1]
      linear_combination -hdiff
    refine ⟨?_, hq'⟩
    have hid : pt0 * (a - ε - pt0 * (q0 - qt1)) * (1 + pt0 * q1) = (a - ε) * pt0 := by
      have h1 :
          pt0 * (a - ε - pt0 * (q0 - qt1)) * (1 + pt0 * q1) =
            (a - ε) * pt0 * (1 + pt0 * q1) - pt0 ^ 2 * ((q0 - qt1) * (1 + pt0 * q1)) := by
        ring
      rw [h1, hdiff]; ring
    apply mul_right_cancel₀ hd1
    have hmul :
        (p0 + (a - ε) / (1 + pt0 * q1) * pt0) * (1 + pt0 * q1) =
          p0 * (1 + pt0 * q1) + (a - ε) * pt0 := by
      rw [add_mul, mul_comm ((a - ε) / (1 + pt0 * q1)), mul_assoc, div_mul_cancel₀ _ hd1]
      ring
    rw [hmul, ← hid, hp1]; ring

/-- Equivalence between Eq. (28) and its rearranged inverse form Eq. (29) when
both denominator families are nonvanishing (Subsection 4.1, lines 399-409). -/
theorem isAYBacklund1_iff_inv (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hnd1 : IsAYBacklund1Nondeg q ptilde) (hnd2 : IsAYBacklund1InvNondeg α β ε q ptilde qtilde) :
    IsAYBacklund1 α β ε p q ptilde qtilde ↔ IsAYBacklund1Inv α β ε p q ptilde qtilde := by
  constructor
  · rintro ⟨_, hBn, hBm⟩
    exact ⟨hnd2,
      fun n m ↦ (ayBacklund1_edge_iff_inv α ε _ _ _ _ _ _ (hnd1 n m).1 (hnd2 n m).1).mp (hBn n m),
      fun n m ↦ (ayBacklund1_edge_iff_inv β ε _ _ _ _ _ _ (hnd1 n m).2 (hnd2 n m).2).mp (hBm n m)⟩
  · rintro ⟨_, hIn, hIm⟩
    exact ⟨hnd1,
      fun n m ↦ (ayBacklund1_edge_iff_inv α ε _ _ _ _ _ _ (hnd1 n m).1 (hnd2 n m).1).mpr (hIn n m),
      fun n m ↦ (ayBacklund1_edge_iff_inv β ε _ _ _ _ _ _ (hnd1 n m).2 (hnd2 n m).2).mpr (hIm n m)⟩

/-- Eliminating `p_{00}` between the two inverse equations Eq. (29) yields
`p̃_{10} - p̃_{01} - p̃_{00}(p̃_{00}(q̃_{10} - q̃_{01}) + α - β) = 0` (Subsection 4.1, line 411). -/
theorem ayBacklund1Inv_p_diff (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hInv : IsAYBacklund1Inv α β ε p q ptilde qtilde) (n m : ℤ) :
    ptilde (n + 1, m) - ptilde (n, m + 1) -
      ptilde (n, m) * (ptilde (n, m) * (qtilde (n + 1, m) - qtilde (n, m + 1)) + α - β) = 0 := by
  have h1 := (hInv.2.1 n m).2
  have h2 := (hInv.2.2 n m).2
  linear_combination h2 - h1

private theorem ayBacklund1Inv_den_ids
    {α β ε p00 q00 q01 q10 q11 pt00 pt01 pt10 qt01 qt10 qt11 : 𝕜}
    (hqt0 : (qt10 - qt01) * (1 + pt00 * qt11) = -(α - β) * qt11)
    (hq10 : q10 * (α - ε - pt00 * (q00 - qt10)) = q00 - qt10)
    (hq01 : q01 * (β - ε - pt00 * (q00 - qt01)) = q00 - qt01)
    (hq11_n : q11 * (α - ε - pt01 * (q01 - qt11)) = q01 - qt11)
    (hq11_m : q11 * (β - ε - pt10 * (q10 - qt11)) = q10 - qt11)
    (hp0_n : p00 = pt10 - pt00 * (α - ε - pt00 * (q00 - qt10)))
    (hp0_m : p00 = pt01 - pt00 * (β - ε - pt00 * (q00 - qt01))) :
    let en0 := α - ε - pt00 * (q00 - qt10)
    let em0 := β - ε - pt00 * (q00 - qt01)
    let en1 := α - ε - pt01 * (q01 - qt11)
    let em1 := β - ε - pt10 * (q10 - qt11)
    en1 * (1 + p00 * q11) = (α - β) + em0 * (1 + pt00 * qt11) ∧
    em1 * (1 + p00 * q11) = -(α - β) + en0 * (1 + pt00 * qt11) ∧
    (en0 - em0) * (1 + pt00 * qt11) = α - β := by
  set en0 := α - ε - pt00 * (q00 - qt10)
  set em0 := β - ε - pt00 * (q00 - qt01)
  set en1 := α - ε - pt01 * (q01 - qt11)
  set em1 := β - ε - pt10 * (q10 - qt11)
  refine ⟨?_, ?_, ?_⟩
  · have h1 :
        en1 * (1 + p00 * q11) =
          en1 + pt01 * (q11 * en1) - pt00 * em0 * (q11 * en1) := by rw [hp0_m]; ring
    have h2 :
        pt00 * em0 * (q01 - qt11) = pt00 * (q01 * em0) - pt00 * em0 * qt11 := by ring
    have hptq0 : pt00 * (q00 - qt01) = β - ε - em0 := by dsimp only [em0]; ring
    rw [h1, hq11_n, h2, hq01, hptq0]; dsimp only [en1]; ring
  · have h1 :
        em1 * (1 + p00 * q11) =
          em1 + pt10 * (q11 * em1) - pt00 * en0 * (q11 * em1) := by rw [hp0_n]; ring
    have h2 :
        pt00 * en0 * (q10 - qt11) = pt00 * (q10 * en0) - pt00 * en0 * qt11 := by ring
    have hptq0 : pt00 * (q00 - qt10) = α - ε - en0 := by dsimp only [en0]; ring
    rw [h1, hq11_m, h2, hq10, hptq0]; dsimp only [em1]; ring
  · have hid : en0 - em0 = (α - β) + pt00 * (qt10 - qt01) := by dsimp only [en0, em0]; ring
    rw [hid, add_mul, mul_assoc, hqt0]; ring

/-- Converse auto-Bäcklund theorem (Subsection 4.1, lines 410-413): if `(p̃, q̃)` solves the
Adler-Yamilov system Eq. (14) and `(p, q)` satisfies Eq. (29) (with nonvanishing denominators),
then `(p, q)` solves the Adler-Yamilov system Eq. (14). -/
theorem isAdlerYamilovSolution_of_backlund1Inv (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hptq : IsAdlerYamilovSolution α β ptilde qtilde)
    (hInv : IsAYBacklund1Inv α β ε p q ptilde qtilde)
    (hnd_pq : IsAdlerYamilovNondeg p q) :
    IsAdlerYamilovSolution α β p q := by
  rcases hptq with ⟨hnd_tilde, hpt, hqt⟩
  rcases hInv with ⟨hnd2, hIn, hIm⟩
  refine ⟨hnd_pq, fun n m ↦ ?_, fun n m ↦ ?_⟩
  · have d0 := hnd_pq n m
    have hd_tilde := hnd_tilde n m
    have hpt0 :
        (ptilde (n + 1, m) - ptilde (n, m + 1)) * (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) =
          (α - β) * ptilde (n, m) := by
      have h1 :
          ptilde (n + 1, m) - ptilde (n, m + 1) =
            (α - β) / (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) * ptilde (n, m) := by
        linear_combination hpt n m
      rw [h1, mul_comm ((α - β) / (1 + ptilde (n, m) * qtilde (n + 1, m + 1))),
        mul_assoc, div_mul_cancel₀ _ hd_tilde]
      ring
    have hqt0 :
        (qtilde (n + 1, m) - qtilde (n, m + 1)) * (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) =
          -(α - β) * qtilde (n + 1, m + 1) := by
      have h1 :
          qtilde (n + 1, m) - qtilde (n, m + 1) =
            -((α - β) / (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) * qtilde (n + 1, m + 1)) := by
        linear_combination hqt n m
      rw [h1, neg_mul, mul_comm ((α - β) / (1 + ptilde (n, m) * qtilde (n + 1, m + 1))),
        mul_assoc, div_mul_cancel₀ _ hd_tilde]
      ring
    set en0 := α - ε - ptilde (n, m) * (q (n, m) - qtilde (n + 1, m))
    set em0 := β - ε - ptilde (n, m) * (q (n, m) - qtilde (n, m + 1))
    set en1 := α - ε - ptilde (n, m + 1) * (q (n, m + 1) - qtilde (n + 1, m + 1))
    set em1 := β - ε - ptilde (n + 1, m) * (q (n + 1, m) - qtilde (n + 1, m + 1))
    have hq10 : q (n + 1, m) * en0 = q (n, m) - qtilde (n + 1, m) := by
      rw [(hIn n m).1, div_mul_cancel₀ _ (hnd2 n m).1]
    have hq01 : q (n, m + 1) * em0 = q (n, m) - qtilde (n, m + 1) := by
      rw [(hIm n m).1, div_mul_cancel₀ _ (hnd2 n m).2]
    have hq11_n : q (n + 1, m + 1) * en1 = q (n, m + 1) - qtilde (n + 1, m + 1) := by
      rw [(hIn n (m + 1)).1, div_mul_cancel₀ _ (hnd2 n (m + 1)).1]
    have hq11_m : q (n + 1, m + 1) * em1 = q (n + 1, m) - qtilde (n + 1, m + 1) := by
      rw [(hIm (n + 1) m).1, div_mul_cancel₀ _ (hnd2 (n + 1) m).2]
    rcases ayBacklund1Inv_den_ids hqt0 hq10 hq01 hq11_n hq11_m (hIn n m).2 (hIm n m).2 with
      ⟨hen1_D0, hem1_D0, he_diff⟩
    have hpoly :
        (p (n + 1, m) - p (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) =
          (α - β) * p (n, m) := by
      have hstep :
          (p (n + 1, m) - p (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) =
            ptilde (n, m + 1) * (en1 * (1 + p (n, m) * q (n + 1, m + 1))) -
              ptilde (n + 1, m) * (em1 * (1 + p (n, m) * q (n + 1, m + 1))) := by
        rw [(hIm (n + 1) m).2, (hIn n (m + 1)).2]; ring
      rw [hstep, hen1_D0, hem1_D0, (hIm n m).2]
      linear_combination -em0 * hpt0 - ptilde (n + 1, m) * he_diff
    rw [sub_eq_zero]
    apply mul_right_cancel₀ d0
    rw [mul_comm ((α - β) / (1 + p (n, m) * q (n + 1, m + 1))), mul_assoc, div_mul_cancel₀ _ d0]
    linear_combination hpoly
  · have d0 := hnd_pq n m
    have hd_tilde := hnd_tilde n m
    have hqt0 :
        (qtilde (n + 1, m) - qtilde (n, m + 1)) * (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) =
          -(α - β) * qtilde (n + 1, m + 1) := by
      have h1 :
          qtilde (n + 1, m) - qtilde (n, m + 1) =
            -((α - β) / (1 + ptilde (n, m) * qtilde (n + 1, m + 1)) * qtilde (n + 1, m + 1)) := by
        linear_combination hqt n m
      rw [h1, neg_mul, mul_comm ((α - β) / (1 + ptilde (n, m) * qtilde (n + 1, m + 1))),
        mul_assoc, div_mul_cancel₀ _ hd_tilde]
      ring
    set en0 := α - ε - ptilde (n, m) * (q (n, m) - qtilde (n + 1, m))
    set em0 := β - ε - ptilde (n, m) * (q (n, m) - qtilde (n, m + 1))
    set en1 := α - ε - ptilde (n, m + 1) * (q (n, m + 1) - qtilde (n + 1, m + 1))
    set em1 := β - ε - ptilde (n + 1, m) * (q (n + 1, m) - qtilde (n + 1, m + 1))
    have hq10 : q (n + 1, m) * en0 = q (n, m) - qtilde (n + 1, m) := by
      rw [(hIn n m).1, div_mul_cancel₀ _ (hnd2 n m).1]
    have hq01 : q (n, m + 1) * em0 = q (n, m) - qtilde (n, m + 1) := by
      rw [(hIm n m).1, div_mul_cancel₀ _ (hnd2 n m).2]
    have hq11_n : q (n + 1, m + 1) * en1 = q (n, m + 1) - qtilde (n + 1, m + 1) := by
      rw [(hIn n (m + 1)).1, div_mul_cancel₀ _ (hnd2 n (m + 1)).1]
    have hq11_m : q (n + 1, m + 1) * em1 = q (n + 1, m) - qtilde (n + 1, m + 1) := by
      rw [(hIm (n + 1) m).1, div_mul_cancel₀ _ (hnd2 (n + 1) m).2]
    rcases ayBacklund1Inv_den_ids hqt0 hq10 hq01 hq11_n hq11_m (hIn n m).2 (hIm n m).2 with
      ⟨hen1_D0, hem1_D0, he_diff⟩
    have hqdiff : q (n + 1, m) - q (n, m + 1) = q (n + 1, m + 1) * (em1 - en1) := by
      linear_combination hq11_n - hq11_m
    have hpoly :
        (q (n + 1, m) - q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) =
          -(α - β) * q (n + 1, m + 1) := by
      have hstep :
          (q (n + 1, m) - q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) =
            q (n + 1, m + 1) * (em1 * (1 + p (n, m) * q (n + 1, m + 1)) -
              en1 * (1 + p (n, m) * q (n + 1, m + 1))) := by
        rw [hqdiff]; ring
      rw [hstep, hen1_D0, hem1_D0]
      linear_combination q (n + 1, m + 1) * he_diff
    rw [add_eq_zero_iff_eq_neg]
    apply mul_right_cancel₀ d0
    rw [neg_mul, mul_comm ((α - β) / (1 + p (n, m) * q (n + 1, m + 1))), mul_assoc,
      div_mul_cancel₀ _ d0]
    linear_combination hpoly

/-- Nonlinear superposition principle Eq. (30) (Subsection 4.1, lines 414-419):
when `ε₁ ≠ ε₂` and `ε₁ - ε₂ + (p̃ - p̂) q ≠ 0`, four-matrix Bianchi permutability
`B(q̃, p*; ε₂, λ) B(q, p̃; ε₁, λ) = B(q̂, p*; ε₁, λ) B(q, p̂; ε₂, λ)` for all `λ ∈ 𝕜` holds if
and only if
`p* = -(p̃ - p̂) / (ε₁ - ε₂ + (p̃ - p̂) q)` and
`q̃ - q̂ = (ε₁ - ε₂ + (p̃ - p̂) q) q`. -/
theorem ayDarbouxB_bianchi_iff (q ptilde qtilde phat qhat pstar ε₁ ε₂ : 𝕜)
    (hε : ε₁ ≠ ε₂) (hden : ε₁ - ε₂ + (ptilde - phat) * q ≠ 0) :
    SatisfiesBianchiPermutability
      (ayDarbouxB q ptilde ε₁) (ayDarbouxB q phat ε₂)
      (ayDarbouxB qtilde pstar ε₂) (ayDarbouxB qhat pstar ε₁) ↔
      pstar = -((ptilde - phat) / (ε₁ - ε₂ + (ptilde - phat) * q)) ∧
      qtilde - qhat = (ε₁ - ε₂ + (ptilde - phat) * q) * q := by
  have hε' : ε₁ - ε₂ ≠ 0 := sub_ne_zero.mpr hε
  constructor
  · intro hperm
    have h0 := hperm 0
    simp only [ayDarbouxB_eq, zero_add, mat2_mul, mat2_eq_iff] at h0
    rcases h0 with ⟨_, h12, h21, _⟩
    have hp : pstar = -((ptilde - phat) / (ε₁ - ε₂ + (ptilde - phat) * q)) := by
      rw [← neg_div, eq_div_iff hden]
      linear_combination -h12
    refine ⟨hp, ?_⟩
    have h21' := congrArg (· * (ε₁ - ε₂ + (ptilde - phat) * q)) h21
    have hdenP :
        pstar * (ε₁ - ε₂ + (ptilde - phat) * q) = -(ptilde - phat) := by
      rw [hp, neg_mul, div_mul_cancel₀ _ hden]
    have hmul :
        (-qtilde * 1 + (ε₂ + pstar * qtilde) * -q) * (ε₁ - ε₂ + (ptilde - phat) * q) =
          (-qtilde - ε₂ * q) * (ε₁ - ε₂ + (ptilde - phat) * q) -
            q * qtilde * (pstar * (ε₁ - ε₂ + (ptilde - phat) * q)) := by ring
    have hmulR :
        (-qhat * 1 + (ε₁ + pstar * qhat) * -q) * (ε₁ - ε₂ + (ptilde - phat) * q) =
          (-qhat - ε₁ * q) * (ε₁ - ε₂ + (ptilde - phat) * q) -
            q * qhat * (pstar * (ε₁ - ε₂ + (ptilde - phat) * q)) := by ring
    rw [hmul, hmulR, hdenP] at h21'
    have hq : (ε₁ - ε₂) * (qtilde - qhat - (ε₁ - ε₂ + (ptilde - phat) * q) * q) = 0 := by
      linear_combination -h21'
    have hq0 := (mul_eq_zero.mp hq).resolve_left hε'
    linear_combination hq0
  · rintro ⟨hp, hq⟩ lam
    simp only [ayDarbouxB_eq, mat2_mul, mat2_eq_iff]
    have hdenP : pstar * (ε₁ - ε₂ + (ptilde - phat) * q) = -(ptilde - phat) := by
      rw [hp, neg_mul, div_mul_cancel₀ _ hden]
    have hq' : qtilde = qhat + (ε₁ - ε₂ + (ptilde - phat) * q) * q := by linear_combination hq
    refine ⟨trivial, ?_, ?_, ?_⟩
    · apply mul_right_cancel₀ hden
      have hs1 :
          (1 * -ptilde + -pstar * (lam + ε₁ + ptilde * q)) *
              (ε₁ - ε₂ + (ptilde - phat) * q) =
            -ptilde * (ε₁ - ε₂ + (ptilde - phat) * q) -
              (lam + ε₁ + ptilde * q) * (pstar * (ε₁ - ε₂ + (ptilde - phat) * q)) := by ring
      have hs2 :
          (1 * -phat + -pstar * (lam + ε₂ + phat * q)) *
              (ε₁ - ε₂ + (ptilde - phat) * q) =
            -phat * (ε₁ - ε₂ + (ptilde - phat) * q) -
              (lam + ε₂ + phat * q) * (pstar * (ε₁ - ε₂ + (ptilde - phat) * q)) := by ring
      rw [hs1, hs2, hdenP]; ring
    · apply mul_right_cancel₀ hden
      have hs1 :
          (-qtilde * 1 + (lam + ε₂ + pstar * qtilde) * -q) *
              (ε₁ - ε₂ + (ptilde - phat) * q) =
            (-qtilde - (lam + ε₂) * q) * (ε₁ - ε₂ + (ptilde - phat) * q) -
              q * qtilde * (pstar * (ε₁ - ε₂ + (ptilde - phat) * q)) := by ring
      have hs2 :
          (-qhat * 1 + (lam + ε₁ + pstar * qhat) * -q) *
              (ε₁ - ε₂ + (ptilde - phat) * q) =
            (-qhat - (lam + ε₁) * q) * (ε₁ - ε₂ + (ptilde - phat) * q) -
              q * qhat * (pstar * (ε₁ - ε₂ + (ptilde - phat) * q)) := by ring
      rw [hs1, hs2, hdenP, hq']; ring
    · apply mul_right_cancel₀ hden
      have hs1 :
          (-qtilde * -ptilde + (lam + ε₂ + pstar * qtilde) * (lam + ε₁ + ptilde * q)) *
              (ε₁ - ε₂ + (ptilde - phat) * q) =
            (qtilde * ptilde + (lam + ε₂) * (lam + ε₁ + ptilde * q)) *
                (ε₁ - ε₂ + (ptilde - phat) * q) +
              qtilde * (lam + ε₁ + ptilde * q) * (pstar * (ε₁ - ε₂ + (ptilde - phat) * q)) := by
        ring
      have hs2 :
          (-qhat * -phat + (lam + ε₁ + pstar * qhat) * (lam + ε₂ + phat * q)) *
              (ε₁ - ε₂ + (ptilde - phat) * q) =
            (qhat * phat + (lam + ε₁) * (lam + ε₂ + phat * q)) *
                (ε₁ - ε₂ + (ptilde - phat) * q) +
              qhat * (lam + ε₂ + phat * q) * (pstar * (ε₁ - ε₂ + (ptilde - phat) * q)) := by
        ring
      rw [hs1, hs2, hdenP, hq']; ring

/-- Second-case discrete Darboux matrix `C(p_{00}, q̃_{00}; ε, λ)` (`c₁ = 1, c₂ = 0, g⁽⁴⁾ = 1`)
from Eq. (31) (Subsection 4.1, lines 422-428). -/
@[expose, nolint defsWithUnderscore]
def ayDarbouxC (p₀₀ qtilde₀₀ ε lam : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  lam • mat2 1 0 0 0 + mat2 (p₀₀ * qtilde₀₀ + ε) p₀₀ qtilde₀₀ 1

theorem ayDarbouxC_eq (p₀₀ qtilde₀₀ ε lam : 𝕜) :
    ayDarbouxC p₀₀ qtilde₀₀ ε lam =
      mat2 (lam + ε + p₀₀ * qtilde₀₀) p₀₀ qtilde₀₀ 1 := by
  simp only [ayDarbouxC, mat2_smul, smul_eq_mul, mul_one, mul_zero, mat2_add]
  rw [mat2_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Constant-in-lattice determinant `det C(p_{00}, q̃_{00}; ε, λ) = λ + ε` (Subsection 4.1,
lines 424-426). -/
@[simp]
theorem ayDarbouxC_det (p₀₀ qtilde₀₀ ε lam : 𝕜) :
    (ayDarbouxC p₀₀ qtilde₀₀ ε lam).det = lam + ε := by
  rw [ayDarbouxC_eq, mat2_det]
  ring

/-- Eq. (31) (Subsection 4.1, line 426):
`C(p_{00}, q̃_{00}; ε, λ) B(q̃_{00}, p_{00}; ε, λ) = (λ + ε) I₂`. -/
theorem ayDarbouxC_mul_ayDarbouxB (p₀₀ qtilde₀₀ ε lam : 𝕜) :
    ayDarbouxC p₀₀ qtilde₀₀ ε lam * ayDarbouxB qtilde₀₀ p₀₀ ε lam = (lam + ε) • 1 := by
  rw [ayDarbouxC_eq, ayDarbouxB_eq, mat2_mul, mat2_one, mat2_smul, smul_eq_mul, mat2_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Eq. (31) (Subsection 4.1, line 426):
`C(p_{00}, q̃_{00}; ε, λ) = (λ + ε) (B(q̃_{00}, p_{00}; ε, λ))⁻¹` whenever `λ + ε ≠ 0`. -/
theorem ayDarbouxC_eq_smul_inv_ayDarbouxB (p₀₀ qtilde₀₀ ε lam : 𝕜) (h : lam + ε ≠ 0) :
    ayDarbouxC p₀₀ qtilde₀₀ ε lam = (lam + ε) • (ayDarbouxB qtilde₀₀ p₀₀ ε lam)⁻¹ := by
  have hu : IsUnit (ayDarbouxB qtilde₀₀ p₀₀ ε lam).det := by
    rw [ayDarbouxB_det]
    exact Ne.isUnit h
  have hinv := Matrix.mul_nonsing_inv (ayDarbouxB qtilde₀₀ p₀₀ ε lam) hu
  calc
    ayDarbouxC p₀₀ qtilde₀₀ ε lam
      = ayDarbouxC p₀₀ qtilde₀₀ ε lam *
          (ayDarbouxB qtilde₀₀ p₀₀ ε lam * (ayDarbouxB qtilde₀₀ p₀₀ ε lam)⁻¹) := by
        rw [hinv, Matrix.mul_one]
    _ = (ayDarbouxC p₀₀ qtilde₀₀ ε lam * ayDarbouxB qtilde₀₀ p₀₀ ε lam) *
          (ayDarbouxB qtilde₀₀ p₀₀ ε lam)⁻¹ := by
        rw [Matrix.mul_assoc]
    _ = ((lam + ε) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * (ayDarbouxB qtilde₀₀ p₀₀ ε lam)⁻¹ := by
        rw [ayDarbouxC_mul_ayDarbouxB]
    _ = (lam + ε) • (ayDarbouxB qtilde₀₀ p₀₀ ε lam)⁻¹ := by
        rw [Matrix.smul_mul, Matrix.one_mul]

private theorem ayDarbouxC_edge_iff (a ε p0 p1 q1 pt0 qt0 qt1 : 𝕜)
    (hd : a - ε - p0 * (qt0 - q1) ≠ 0) :
    (∀ lam : 𝕜,
      ayLaxMatrix pt0 qt1 a lam * ayDarbouxC p0 qt0 ε lam =
        ayDarbouxC p1 qt1 ε lam * ayLaxMatrix p0 q1 a lam) ↔
      qt1 = (qt0 - q1) / (a - ε - p0 * (qt0 - q1)) ∧
      pt0 = p1 - p0 * (a - ε - p0 * (qt0 - q1)) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [ayLaxMatrix_eq, ayDarbouxC_eq, zero_add, mat2_mul, mat2_eq_iff] at h0 h1
    rcases h0 with ⟨h0_11, h12, h21, _⟩
    rcases h1 with ⟨h1_11, _, _, _⟩
    have hq : qt1 = (qt0 - q1) / (a - ε - p0 * (qt0 - q1)) := by
      rw [eq_div_iff hd]
      linear_combination -h21
    exact ⟨hq, by linear_combination h12 - p0 * (h1_11 - h0_11)⟩
  · rintro ⟨hq, hp⟩ lam
    have hdenQ : qt1 * (a - ε - p0 * (qt0 - q1)) = qt0 - q1 := by rw [hq, div_mul_cancel₀ _ hd]
    simp only [ayLaxMatrix_eq, ayDarbouxC_eq, mat2_mul, mat2_eq_iff]
    refine ⟨?_, ?_, ?_, trivial⟩
    · apply mul_right_cancel₀ hd
      have hs1 :
          ((lam + a + pt0 * qt1) * (lam + ε + p0 * qt0) + pt0 * qt0) *
              (a - ε - p0 * (qt0 - q1)) =
            (lam + a) * (lam + ε + p0 * qt0) * (a - ε - p0 * (qt0 - q1)) +
              pt0 * (lam + ε + p0 * qt0) * (qt1 * (a - ε - p0 * (qt0 - q1))) +
              pt0 * qt0 * (a - ε - p0 * (qt0 - q1)) := by ring
      have hs2 :
          ((lam + ε + p1 * qt1) * (lam + a + p0 * q1) + p1 * q1) *
              (a - ε - p0 * (qt0 - q1)) =
            ((lam + ε) * (lam + a + p0 * q1) + p1 * q1) * (a - ε - p0 * (qt0 - q1)) +
              p1 * (lam + a + p0 * q1) * (qt1 * (a - ε - p0 * (qt0 - q1))) := by ring
      rw [hs1, hs2, hdenQ, hp]; ring
    · apply mul_right_cancel₀ hd
      have hs1 :
          ((lam + a + pt0 * qt1) * p0 + pt0 * 1) * (a - ε - p0 * (qt0 - q1)) =
            ((lam + a) * p0 + pt0) * (a - ε - p0 * (qt0 - q1)) +
              pt0 * p0 * (qt1 * (a - ε - p0 * (qt0 - q1))) := by ring
      have hs2 :
          ((lam + ε + p1 * qt1) * p0 + p1 * 1) * (a - ε - p0 * (qt0 - q1)) =
            ((lam + ε) * p0 + p1) * (a - ε - p0 * (qt0 - q1)) +
              p1 * p0 * (qt1 * (a - ε - p0 * (qt0 - q1))) := by ring
      rw [hs1, hs2, hdenQ, hp]; ring
    · apply mul_right_cancel₀ hd
      have hs1 :
          (qt1 * (lam + ε + p0 * qt0) + 1 * qt0) * (a - ε - p0 * (qt0 - q1)) =
            (lam + ε + p0 * qt0) * (qt1 * (a - ε - p0 * (qt0 - q1))) +
              qt0 * (a - ε - p0 * (qt0 - q1)) := by ring
      have hs2 :
          (qt1 * (lam + a + p0 * q1) + 1 * q1) * (a - ε - p0 * (qt0 - q1)) =
            (lam + a + p0 * q1) * (qt1 * (a - ε - p0 * (qt0 - q1))) +
              q1 * (a - ε - p0 * (qt0 - q1)) := by ring
      rw [hs1, hs2, hdenQ]; ring

/-- Second-case Darboux covariance yields the inverse auto-Bäcklund transformation Eq. (29)
with `(p, q) ↔ (p̃, q̃)` (Subsection 4.1, lines 424-428). -/
theorem ayDarbouxC_determining_iff (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hnd : IsAYBacklund1InvNondeg α β ε qtilde p q) :
    ((∀ (lam : 𝕜) (n m : ℤ),
        ayLaxMatrix (ptilde (n, m)) (qtilde (n + 1, m)) α lam *
          ayDarbouxC (p (n, m)) (qtilde (n, m)) ε lam =
        ayDarbouxC (p (n + 1, m)) (qtilde (n + 1, m)) ε lam *
          ayLaxMatrix (p (n, m)) (q (n + 1, m)) α lam) ∧
     (∀ (lam : 𝕜) (n m : ℤ),
        ayLaxMatrix (ptilde (n, m)) (qtilde (n, m + 1)) β lam *
          ayDarbouxC (p (n, m)) (qtilde (n, m)) ε lam =
        ayDarbouxC (p (n, m + 1)) (qtilde (n, m + 1)) ε lam *
          ayLaxMatrix (p (n, m)) (q (n, m + 1)) β lam)) ↔
      IsAYBacklund1Inv α β ε ptilde qtilde p q := by
  constructor
  · rintro ⟨hN, hM⟩
    refine ⟨hnd, fun n m ↦ ?_, fun n m ↦ ?_⟩
    · exact (ayDarbouxC_edge_iff α ε _ _ _ _ _ _ (hnd n m).1).mp (fun lam ↦ hN lam n m)
    · exact (ayDarbouxC_edge_iff β ε _ _ _ _ _ _ (hnd n m).2).mp (fun lam ↦ hM lam n m)
  · rintro ⟨_, hIn, hIm⟩
    refine ⟨fun lam n m ↦ ?_, fun lam n m ↦ ?_⟩
    · exact (ayDarbouxC_edge_iff α ε _ _ _ _ _ _ (hnd n m).1).mpr (hIn n m) lam
    · exact (ayDarbouxC_edge_iff β ε _ _ _ _ _ _ (hnd n m).2).mpr (hIm n m) lam

/-- Instantiation of Definition 3.1 (`DiscreteLaxPair.IsDarbouxTransform`) for the Case 2
Adler-Yamilov Darboux matrix `ayDarbouxC` (with determinant `λ + ε`, invertible for all
`λ ≠ -ε`). -/
theorem ayDarbouxC_isDarbouxTransform (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hInv : IsAYBacklund1Inv α β ε ptilde qtilde p q) :
    (ayLaxPair α β).IsDarbouxTransform (fun x ↦ (p x, q x)) (fun x ↦ (ptilde x, qtilde x))
      (fun lam x ↦ ayDarbouxC (p x) (qtilde x) ε lam) := by
  refine ⟨?_, ⟨1 - ε, fun n m ↦ ?_⟩, ?_⟩
  · have hcov := (ayDarbouxC_determining_iff α β ε p q ptilde qtilde hInv.1).mpr hInv
    exact ⟨fun lam n m ↦ hcov.1 lam n m, fun lam n m ↦ hcov.2 lam n m⟩
  · simp [ayDarbouxC_det]
  · refine (Set.finite_singleton (-ε)).subset fun lam hlam ↦ ?_
    change ¬ ∀ n m : ℤ, IsUnit (ayDarbouxC (p (n, m)) (qtilde (n, m)) ε lam).det at hlam
    by_contra hne
    apply hlam
    intro n m
    rw [ayDarbouxC_det]
    exact Ne.isUnit fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)

/-- Instantiation of the Proposition after Definition 3.1 (`maps_fundamental_solutions`) for
the Case 2 Adler-Yamilov Darboux matrix `ayDarbouxC` at any `λ` with `λ + ε ≠ 0`. -/
theorem ayDarbouxC_maps_fundamental_solutions (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hInv : IsAYBacklund1Inv α β ε ptilde qtilde p q) {lam : 𝕜} (hlam : lam + ε ≠ 0)
    {Ψ : ℤ × ℤ → Matrix (Fin 2) (Fin 2) 𝕜}
    (hΨ : (ayLaxPair α β).IsFundamentalSolution (fun x ↦ (p x, q x)) lam Ψ) :
    (ayLaxPair α β).IsFundamentalSolution (fun x ↦ (ptilde x, qtilde x)) lam
      (fun x ↦ ayDarbouxC (p x) (qtilde x) ε lam * Ψ x) :=
  (ayDarbouxC_isDarbouxTransform α β ε p q ptilde qtilde hInv).maps_fundamental_solutions
    (fun n m ↦ by rw [ayDarbouxC_det]; exact Ne.isUnit hlam) hΨ

/-- Instantiation of `DiscreteLaxPair.IsDarbouxTransform.preserves_compatibility_at` for Case 2
`ayDarbouxC` at any `λ` with `λ + ε ≠ 0`. -/
theorem ayDarbouxC_preserves_compatibility_at (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hInv : IsAYBacklund1Inv α β ε ptilde qtilde p q) {lam : 𝕜} (hlam : lam + ε ≠ 0)
    (hf : (ayLaxPair α β).SatisfiesCompatibilityAt (fun x ↦ (p x, q x)) lam) :
    (ayLaxPair α β).SatisfiesCompatibilityAt (fun x ↦ (ptilde x, qtilde x)) lam :=
  (ayDarbouxC_isDarbouxTransform α β ε p q ptilde qtilde hInv).preserves_compatibility_at
    (fun n m ↦ by rw [ayDarbouxC_det]; exact Ne.isUnit hlam) hf

/-- Instantiation of `DiscreteLaxPair.IsDarbouxTransform.preserves_compatibility`
for Case 2 `ayDarbouxC` over any infinite field `𝕜`. -/
theorem ayDarbouxC_preserves_compatibility [Infinite 𝕜] (α β ε : 𝕜)
    (p q ptilde qtilde : ℤ × ℤ → 𝕜) (hInv : IsAYBacklund1Inv α β ε ptilde qtilde p q)
    (hf : (ayLaxPair α β).SatisfiesCompatibility (fun x ↦ (p x, q x))) :
    (ayLaxPair α β).SatisfiesCompatibility (fun x ↦ (ptilde x, qtilde x)) :=
  (ayDarbouxC_isDarbouxTransform α β ε p q ptilde qtilde hInv).preserves_compatibility
    hf (ayLaxPair_commutator_poly α β (fun x ↦ (ptilde x, qtilde x)))

/-- Instantiation of `DiscreteLaxPair.IsDarbouxTransform.det_const` (Section 3, line 203) for
Case 2 `ayDarbouxC` at any spectral parameter `λ` with `λ + α ≠ 0` and `λ + β ≠ 0`. -/
theorem ayDarbouxC_det_const (α β ε : 𝕜) (p q ptilde qtilde : ℤ × ℤ → 𝕜)
    (hInv : IsAYBacklund1Inv α β ε ptilde qtilde p q) {lam : 𝕜}
    (hα : lam + α ≠ 0) (hβ : lam + β ≠ 0) (n m : ℤ) :
    (ayDarbouxC (p (n, m)) (qtilde (n, m)) ε lam).det =
      (ayDarbouxC (p (0, 0)) (qtilde (0, 0)) ε lam).det :=
  (ayDarbouxC_isDarbouxTransform α β ε p q ptilde qtilde hInv).det_const
    (dL := fun l ↦ l + α) (dM := fun l ↦ l + β) (Ne.isUnit hα) (Ne.isUnit hβ)
    (fun g i j ↦ ayLaxMatrix_det (g (i, j)).1 (g (i + 1, j)).2 α lam)
    (fun g i j ↦ ayLaxMatrix_det (g (i, j)).1 (g (i, j + 1)).2 β lam) n m

end Case1AndCase2Darboux

end Papers.arxiv_2109_10372
