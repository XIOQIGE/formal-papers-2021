module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Greif, Yunhui He, "A note on using the
   mass matrix as a preconditioner for the Poisson equation", arXiv:2111.03191 (v1),
   https://arxiv.org/abs/2111.03191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03191.Spectrum

/-!
# Condition Number Analysis of the Preconditioned Operators `T_d = M_d A_d`

Formalization of the continuous polynomial extremal bounds (`mass_CG.tex:199-253`) and the
condition-number formulas (`\label{eq:kap-1d}`,
`mass_CG.tex:174-193`) of Theorem 2.1 of Greif and He (`arXiv:2111.03191v1`), together with exact
finite-grid alignment conditions and small-mesh discretization witnesses
(`README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2111_03191.poly1D`, `Papers.arxiv_2111_03191.poly2D`,
  `Papers.arxiv_2111_03191.poly3D`: continuous trigonometric-polynomial objectives `f₁, f₂, f₃`
  on `[-1, 1]^d` from Theorem 2.1's proof (`mass_CG.tex:203, 215, 235`).
* `Papers.arxiv_2111_03191.poly1D_le_nine_fourths`,
  `Papers.arxiv_2111_03191.poly2D_le_eight`,
  `Papers.arxiv_2111_03191.poly3D_le_max`:
  exact global maxima `9/4`, `8`, and `(9/4)^4` on `[-1, 1]^d`, with boundary face checks.
* `Papers.arxiv_2111_03191.iInf_precondLaplacian1DEig`,
  `Papers.arxiv_2111_03191.iInf_precondLaplacian2DEig`,
  `Papers.arxiv_2111_03191.iInf_precondLaplacian3DEig`:
  exact minimum eigenvalues of `T₁, T₂, T₃` at mode `k = (1, ..., 1)`.
* `Papers.arxiv_2111_03191.paperKappaP1`, `Papers.arxiv_2111_03191.paperKappaP2`,
  `Papers.arxiv_2111_03191.paperKappaP3`:
  floor-indexed condition-number expressions, exact
  alignment theorems (`n % 3 = 2` in 1D, `Odd n` in 2D), universal upper bounds, and explicit
  coarse-grid counterexamples (`n = 3` in 1D, `n = 2` in 2D, `n = 1` in 3D).

## Source correspondence

* `mass_CG.tex`, `\label{sec:convergence}`:
  * 1D continuous objective `f₁(x) = (2 + x)(1 - x)` (`mass_CG.tex:203-209`):
    `poly1D`, `poly1D_le_nine_fourths`, `iInf_precondLaplacian1DEig`.
  * 2D continuous objective `f₂(x, y) = (2 + x)(2 + y)(2 - x - y)` (`mass_CG.tex:215-229`):
    `poly2D`, `poly2D_le_eight`, `poly2D_boundary_max`, `iInf_precondLaplacian2DEig`.
  * 3D continuous objective `f₃(x, y, z) = (2 + x)(2 + y)(2 + z)(3 - x - y - z)`
    (`mass_CG.tex:235-253`): `poly3D`, `poly3D_le_max`, `poly3D_boundary_faces`,
    `iInf_precondLaplacian3DEig`.
  * Condition-number formulas (`\label{eq:kap-1d,eq:kap-2d,eq:kap-3d}`, `mass_CG.tex:176-193`):
    `paperIndex1D`, `paperIndex2D`, `paperIndex3D`, `paperKappaP1`, `paperKappaP2`, `paperKappaP3`.

## Formalization Notes

* `\label{eq:kap-1d,eq:kap-2d,eq:kap-3d}` (`mass_CG.tex:178, 185, 190, 251`): substituting the
  floor-rounded mode indices `⌊2/(3h)⌋`, `⌊1/(2h)⌋`, `⌊arccos(1/4)/(π h)⌋` into `λ_max(T_d)`
  and `k = (1, ..., 1)` into `λ_min(T_d)` can underestimate `λ_max(T_d)` when the ceiling index
  lies closer to the continuous maximizer (witnessed at `n = 3` in 1D, `n = 2` in 2D, `n = 1` in
  3D) and overestimates `λ_min(T_3)` on coarse 3D meshes `2 ≤ n ≤ 5` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_03191

/-! ### Continuous Polynomial Extrema on `[-1, 1]^d` (`mass_CG.tex:199-253`) -/

section ContinuousPolynomials

/-- 1D continuous objective `f₁(x) = (2 + x)(1 - x)` (`mass_CG.tex:203`). -/
def poly1D (x : ℝ) : ℝ :=
  (2 + x) * (1 - x)

/-- Definitional unfolding of `poly1D`. -/
theorem poly1D_def (x : ℝ) : poly1D x = (2 + x) * (1 - x) := by
  unfold poly1D; rfl

/-- Evaluation lemma for `poly1D`. -/
@[simp, grind =]
theorem poly1D_apply (x : ℝ) : poly1D x = (2 + x) * (1 - x) := by
  unfold poly1D; rfl

/-- Completed-square identity `f₁(x) = 9/4 - (x + 1/2)²` (`mass_CG.tex:203`). -/
theorem poly1D_eq_sub_sq (x : ℝ) : poly1D x = 9 / 4 - (x + 1 / 2) ^ 2 := by
  rw [poly1D_apply]; ring

/-- Global upper bound `f₁(x) ≤ 9/4`, achieved at `x = -1/2` (`mass_CG.tex:203`). -/
theorem poly1D_le_nine_fourths (x : ℝ) : poly1D x ≤ 9 / 4 := by
  rw [poly1D_eq_sub_sq]; nlinarith [sq_nonneg (x + 1 / 2)]

/-- Nonnegativity `0 ≤ f₁(x)` on `[-1, 1]`, with minimum `0` at `x = 1` (`mass_CG.tex:203`). -/
theorem poly1D_nonneg {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) : 0 ≤ poly1D x := by
  rw [poly1D_apply]; nlinarith

/-- Symmetry-comparison criterion: `f₁(x₁) ≤ f₁(x₂) ↔ (x₂ + 1/2)² ≤ (x₁ + 1/2)²`. -/
theorem poly1D_le_iff_sq (x₁ x₂ : ℝ) :
    poly1D x₁ ≤ poly1D x₂ ↔ (x₂ + 1 / 2) ^ 2 ≤ (x₁ + 1 / 2) ^ 2 := by
  rw [poly1D_eq_sub_sq, poly1D_eq_sub_sq]; constructor <;> intro h <;> linarith

/-- 2D continuous objective `f₂(x, y) = (2 + x)(2 + y)(2 - x - y)` (`mass_CG.tex:215`). -/
def poly2D (x y : ℝ) : ℝ :=
  (2 + x) * (2 + y) * (2 - x - y)

/-- Definitional unfolding of `poly2D`. -/
theorem poly2D_def (x y : ℝ) : poly2D x y = (2 + x) * (2 + y) * (2 - x - y) := by
  unfold poly2D; rfl

/-- Evaluation lemma for `poly2D`. -/
@[simp, grind =]
theorem poly2D_apply (x y : ℝ) : poly2D x y = (2 + x) * (2 + y) * (2 - x - y) := by
  unfold poly2D; rfl

/-- Global upper bound `f₂(x, y) ≤ 8` on `[-1, 1]²`, achieved at `(0, 0)` (`mass_CG.tex:222`). -/
theorem poly2D_le_eight {x y : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) (hy0 : -1 ≤ y) (hy1 : y ≤ 1) :
    poly2D x y ≤ 8 := by
  let s : ℝ := (x + y) / 2
  let t : ℝ := (x - y) / 2
  have hs0 : -1 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hid : 8 - poly2D x y = 2 * (1 - s) * t ^ 2 + 2 * s ^ 2 * (3 + s) := by
    rw [poly2D_apply]; dsimp [s, t]; ring
  have h1 : 0 ≤ 2 * (1 - s) * t ^ 2 := by nlinarith [sq_nonneg t]
  have h2 : 0 ≤ 2 * s ^ 2 * (3 + s) := by nlinarith [sq_nonneg s]
  linarith

/-- Nonnegativity `0 ≤ f₂(x, y)` on `[-1, 1]²`, with minimum `0` at `(1, 1)` (`mass_CG.tex:223`). -/
theorem poly2D_nonneg {x y : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) (hy0 : -1 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ poly2D x y := by
  rw [poly2D_apply]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- Boundary bound on `[-1, 1]²` (`mass_CG.tex:223`): `f₂(x, -1) = f₂(-1, x) ≤ 25/4 < 8`. -/
theorem poly2D_boundary_max {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    poly2D x (-1) ≤ 25 / 4 ∧ poly2D (-1) x ≤ 25 / 4 := by
  have h1 : poly2D x (-1) = 25 / 4 - (x - 1 / 2) ^ 2 := by rw [poly2D_apply]; ring
  have h2 : poly2D (-1) x = 25 / 4 - (x - 1 / 2) ^ 2 := by rw [poly2D_apply]; ring
  have _ := hx0; have _ := hx1
  refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (x - 1 / 2)]

/-- 3D continuous objective `f₃(x, y, z) = (2 + x)(2 + y)(2 + z)(3 - x - y - z)`
(`mass_CG.tex:235`). -/
def poly3D (x y z : ℝ) : ℝ :=
  (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z)

/-- Definitional unfolding of `poly3D`. -/
theorem poly3D_def (x y z : ℝ) :
    poly3D x y z = (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z) := by
  unfold poly3D; rfl

/-- Evaluation lemma for `poly3D`. -/
@[simp, grind =]
theorem poly3D_apply (x y z : ℝ) :
    poly3D x y z = (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z) := by
  unfold poly3D; rfl

private lemma amgm_three_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    108 * (u * v * w) ≤ 4 * (u + v + w) ^ 3 := by
  have hid : 4 * (u + v + w) ^ 3 - 108 * (u * v * w) =
      (4 * (u + v) + w) * (u + v - 2 * w) ^ 2 + 27 * w * (u - v) ^ 2 := by ring
  have h1 : 0 ≤ (4 * (u + v) + w) * (u + v - 2 * w) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ 27 * w * (u - v) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Global upper bound `f₃(x, y, z) ≤ (9/4)^4` on `[-1, 1]³`, achieved at `(1/4, 1/4, 1/4)`
(`mass_CG.tex:243, 247`). -/
theorem poly3D_le_max {x y z : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) (hy0 : -1 ≤ y) (hy1 : y ≤ 1)
    (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    poly3D x y z ≤ (9 / 4 : ℝ) ^ 4 := by
  let s : ℝ := (x + y + z) / 3
  have hs0 : -1 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hu : 0 ≤ 2 + x := by linarith
  have hv : 0 ≤ 2 + y := by linarith
  have hw : 0 ≤ 2 + z := by linarith
  have hamgm : (2 + x) * (2 + y) * (2 + z) ≤ (2 + s) ^ 3 := by
    have h := amgm_three_nonneg hu hv hw
    have hsum : (2 + x) + (2 + y) + (2 + z) = 3 * (2 + s) := by dsimp [s]; ring
    rw [hsum] at h; linarith
  have hrem : 3 - x - y - z = 3 * (1 - s) := by dsimp [s]; ring
  have hstep1 : poly3D x y z ≤ 3 * (2 + s) ^ 3 * (1 - s) := by
    rw [poly3D_apply, hrem]
    have h3 : 0 ≤ 3 * (1 - s) := by linarith
    nlinarith
  have hid : (9 / 4 : ℝ) ^ 4 - 3 * (2 + s) ^ 3 * (1 - s) =
      (4 * s - 1) ^ 2 * (48 * (s + 1) ^ 2 + 168 * (s + 1) + 201) / 256 := by ring
  have hpos : 0 ≤ (4 * s - 1) ^ 2 * (48 * (s + 1) ^ 2 + 168 * (s + 1) + 201) / 256 := by
    have hq : 0 ≤ 48 * (s + 1) ^ 2 + 168 * (s + 1) + 201 := by
      nlinarith [sq_nonneg (s + 1)]
    exact div_nonneg (mul_nonneg (sq_nonneg _) hq) (by norm_num)
  linarith

/-- Nonnegativity `0 ≤ f₃(x, y, z)` on `[-1, 1]³`, with minimum `0` at `(1, 1, 1)`
(`mass_CG.tex:247`). -/
theorem poly3D_nonneg {x y z : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) (hy0 : -1 ≤ y) (hy1 : y ≤ 1)
    (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ poly3D x y z := by
  rw [poly3D_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)

/-- Boundary face identities and bounds (`mass_CG.tex:246`):
`g₁(x, y) = f₃(x, y, 1) = 3 f₂(x, y) ≤ 24` and
`g₂(x, y) = f₃(x, y, -1) = (2 + x)(2 + y)(4 - x - y) ≤ 512 / 27 < (9 / 4)^4` on `[-1, 1]²`. -/
theorem poly3D_boundary_faces {x y : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) (hy0 : -1 ≤ y) (hy1 : y ≤ 1) :
    poly3D x y 1 = 3 * poly2D x y ∧ poly3D x y 1 ≤ 24 ∧
      poly3D x y (-1) = (2 + x) * (2 + y) * (4 - x - y) ∧ poly3D x y (-1) ≤ 512 / 27 := by
  have hg1 : poly3D x y 1 = 3 * poly2D x y := by rw [poly3D_apply, poly2D_apply]; ring
  have hg1_le : poly3D x y 1 ≤ 24 := by
    rw [hg1]; linarith [poly2D_le_eight hx0 hx1 hy0 hy1]
  have hg2 : poly3D x y (-1) = (2 + x) * (2 + y) * (4 - x - y) := by rw [poly3D_apply]; ring
  have hg2_le : poly3D x y (-1) ≤ 512 / 27 := by
    rw [hg2]
    have h := amgm_three_nonneg (by linarith : 0 ≤ 2 + x) (by linarith : 0 ≤ 2 + y)
      (by linarith : 0 ≤ 4 - x - y)
    have hsum : (2 + x) + (2 + y) + (4 - x - y) = 8 := by ring
    rw [hsum] at h
    linarith
  exact ⟨hg1, hg1_le, hg2, hg2_le⟩

end ContinuousPolynomials

/-! ### Exact Discrete Minimum Eigenvalues of `T_d` (`k = (1, ..., 1)`) -/

section PreconditionedMinimumEigenvalues

private lemma neg_first_le_modeCos {n : ℕ} (k : Fin n) :
    -Real.cos (Real.pi * meshStep n) ≤ modeCos n k := by
  rw [← cos_pi_mul_meshStep_mul_nat]
  exact last_le_modeCos k

private lemma cos_pi_mul_meshStep_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.cos (Real.pi * meshStep n) := by
  have hpos : 0 < Real.pi * meshStep n := mul_pos Real.pi_pos (meshStep_pos n)
  have hle : Real.pi * meshStep n ≤ Real.pi / 2 := by
    calc Real.pi * meshStep n = Real.pi / ((n : ℝ) + 1) := by rw [meshStep_def]; ring
      _ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two
          (by exact_mod_cast Nat.succ_le_succ hn)
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩

private lemma concave_quad_min_endpoints {a b c d x : ℝ} (hc0 : 0 ≤ c) (hx0 : -c ≤ x) (hx1 : x ≤ c)
    (ha : 0 ≤ a) :
    min (-a * (-c) ^ 2 + b * (-c) + d) (-a * c ^ 2 + b * c + d) ≤
      -a * x ^ 2 + b * x + d := by
  by_cases hc : c = 0
  · subst hc; have hx : x = 0 := by linarith
    subst hx; simp
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have hcomb : 2 * c * (-a * x ^ 2 + b * x + d) =
        (c - x) * (-a * (-c) ^ 2 + b * (-c) + d) +
        (x + c) * (-a * c ^ 2 + b * c + d) +
        2 * a * c * (c ^ 2 - x ^ 2) := by ring
    have hquad : 0 ≤ 2 * a * c * (c ^ 2 - x ^ 2) := by
      have : 0 ≤ c ^ 2 - x ^ 2 := by nlinarith
      positivity
    have hm1 : min (-a * (-c) ^ 2 + b * (-c) + d) (-a * c ^ 2 + b * c + d) ≤
        -a * (-c) ^ 2 + b * (-c) + d := min_le_left _ _
    have hm2 : min (-a * (-c) ^ 2 + b * (-c) + d) (-a * c ^ 2 + b * c + d) ≤
        -a * c ^ 2 + b * c + d := min_le_right _ _
    have hcx : 0 ≤ c - x := sub_nonneg.mpr hx1
    have hxc : 0 ≤ x + c := by linarith
    nlinarith

/-- **Exact minimum eigenvalue of `T₁`** (`mass_CG.tex:207`): for every `1 ≤ n`,
`λ_min(T₁) = (2/3) (2 + cos(π h)) (1 - cos(π h))` (achieved at `k = 1`). -/
theorem iInf_precondLaplacian1DEig {n : ℕ} (hn : 1 ≤ n) :
    (⨅ k, precondLaplacian1DEig n k) =
      (2 / 3) * ((2 + Real.cos (Real.pi * meshStep n)) *
        (1 - Real.cos (Real.pi * meshStep n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c₀ : ℝ := Real.cos (Real.pi * meshStep n)
  have hc₀ : 0 ≤ c₀ := cos_pi_mul_meshStep_nonneg hn
  refine le_antisymm ?_ (le_ciInf fun k ↦ ?_)
  · have h0 : precondLaplacian1DEig n ⟨0, hn⟩ = (2 / 3) * ((2 + c₀) * (1 - c₀)) := by
      rw [precondLaplacian1DEig_apply, modeCos_def]; simp [c₀]
    rw [← h0]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ (precondLaplacian1DEig_pos n j).le⟩ ⟨0, hn⟩
  · rw [precondLaplacian1DEig_apply]
    have hx0 : -c₀ ≤ modeCos n k := neg_first_le_modeCos k
    have hx1 : modeCos n k ≤ c₀ := modeCos_le_first k
    have hdiff : (2 + modeCos n k) * (1 - modeCos n k) - (2 + c₀) * (1 - c₀) =
        (c₀ - modeCos n k) * (c₀ + modeCos n k + 1) := by ring
    have hpos : 0 ≤ (c₀ - modeCos n k) * (c₀ + modeCos n k + 1) := by nlinarith
    linarith

/-- **Exact minimum eigenvalue of `T₂`** (`mass_CG.tex:227`): for every `1 ≤ n`,
`λ_min(T₂) = (4/9) (2 + cos(π h))² (1 - cos(π h))` (achieved at `k = (1, 1)`). -/
theorem iInf_precondLaplacian2DEig {n : ℕ} (hn : 1 ≤ n) :
    (⨅ k, precondLaplacian2DEig n k) =
      (4 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
        (1 - Real.cos (Real.pi * meshStep n))) := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let c₀ : ℝ := Real.cos (Real.pi * meshStep n)
  have hc₀ : 0 ≤ c₀ := cos_pi_mul_meshStep_nonneg hn
  refine le_antisymm ?_ (le_ciInf fun k ↦ ?_)
  · have h0 : precondLaplacian2DEig n (⟨0, hn⟩, ⟨0, hn⟩) =
        (4 / 9) * ((2 + c₀) ^ 2 * (1 - c₀)) := by
      rw [precondLaplacian2DEig_apply, modeCos_def]; simp [c₀]; ring
    rw [← h0]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ (precondLaplacian2DEig_pos n j).le⟩
      (⟨0, hn⟩, ⟨0, hn⟩)
  · rw [precondLaplacian2DEig_apply]
    have h1D : ∀ {u v : ℝ}, -c₀ ≤ u → u ≤ c₀ → -c₀ ≤ v → v ≤ c₀ →
        min (poly2D (-c₀) v) (poly2D c₀ v) ≤ poly2D u v := by
      intro u v hu0 hu1 hv0 hv1
      have hv2 : 0 ≤ 2 + v := by
        have : -1 ≤ -c₀ := by linarith [Real.cos_le_one (Real.pi * meshStep n)]
        linarith
      have hq : ∀ w : ℝ, poly2D w v =
          -(2 + v) * w ^ 2 + (2 + v) * (-v) * w + 2 * (2 + v) * (2 - v) := by
        intro w; rw [poly2D_apply]; ring
      rw [hq u, hq (-c₀), hq c₀]
      exact concave_quad_min_endpoints hc₀ hu0 hu1 hv2
    have hstep1 := h1D (neg_first_le_modeCos k.1) (modeCos_le_first k.1)
      (neg_first_le_modeCos k.2) (modeCos_le_first k.2)
    have hsym : ∀ u v : ℝ, poly2D u v = poly2D v u := fun u v ↦ by
      rw [poly2D_apply, poly2D_apply]; ring
    have hc₀_le1 : c₀ ≤ 1 := Real.cos_le_one _
    have hL : poly2D c₀ c₀ ≤ poly2D (-c₀) (modeCos n k.2) := by
      have h2 := h1D (neg_first_le_modeCos k.2) (modeCos_le_first k.2)
        (le_refl (-c₀)) (neg_le_self hc₀)
      have hc1 : poly2D c₀ c₀ ≤ poly2D (-c₀) (-c₀) := by
        rw [poly2D_apply, poly2D_apply]
        have hid : (2 + -c₀) * (2 + -c₀) * (2 - -c₀ - -c₀) -
            (2 + c₀) * (2 + c₀) * (2 - c₀ - c₀) = 4 * c₀ ^ 3 := by ring
        have hcube : 0 ≤ 4 * c₀ ^ 3 := by positivity
        linarith
      have hc2 : poly2D c₀ c₀ ≤ poly2D c₀ (-c₀) := by
        rw [poly2D_apply, poly2D_apply]; nlinarith [sq_nonneg c₀]
      have hfin := (le_min hc1 hc2).trans h2
      rwa [hsym (-c₀)]
    have hR : poly2D c₀ c₀ ≤ poly2D c₀ (modeCos n k.2) := by
      have h2 := h1D (neg_first_le_modeCos k.2) (modeCos_le_first k.2)
        (neg_le_self hc₀) (le_refl c₀)
      have hc1 : poly2D c₀ c₀ ≤ poly2D (-c₀) c₀ := by
        rw [poly2D_apply, poly2D_apply]; nlinarith [sq_nonneg c₀]
      have hfin := (le_min hc1 (le_refl _)).trans h2
      exact hfin.trans_eq (hsym (modeCos n k.2) c₀)
    have hcorner : poly2D c₀ c₀ ≤ poly2D (modeCos n k.1) (modeCos n k.2) :=
      (le_min hL hR).trans hstep1
    rw [poly2D_apply, poly2D_apply] at hcorner
    linarith

private lemma nine_tenths_lt_cos_pi_div_seven : (9 / 10 : ℝ) < Real.cos (Real.pi / 7) := by
  let θ : ℝ := Real.pi / 7
  let c : ℝ := Real.cos θ
  have hc_half : 1 / 2 ≤ c := by
    rw [← Real.cos_pi_div_three]
    exact Real.antitoneOn_cos
      ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by dsimp [θ]; linarith [Real.pi_pos])
  have h43 : Real.cos (4 * θ) = -Real.cos (3 * θ) := by
    have : 4 * θ = Real.pi - 3 * θ := by dsimp [θ]; ring
    rw [this, Real.cos_pi_sub]
  have hcos4 : Real.cos (4 * θ) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have h2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := Real.cos_two_mul θ
    have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    rw [h4, h2]; ring
  have hcos3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul θ
  have hpoly : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
    have : Real.cos (4 * θ) + Real.cos (3 * θ) = 0 := by linarith
    rw [hcos4, hcos3] at this
    linarith
  have hcub : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (by linarith)
  by_contra hle
  push Not at hle
  have hfac : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 =
      (c - 9 / 10) * (8 * c ^ 2 + 16 / 5 * c - 28 / 25) - 8 / 1000 := by ring
  have hquad_pos : 0 < 8 * c ^ 2 + 16 / 5 * c - 28 / 25 := by nlinarith
  nlinarith

/-- **Exact minimum eigenvalue of `T₃`** (`mass_CG.tex:251`): for every `6 ≤ n`,
`λ_min(T₃) = (2/9) (2 + cos(π h))³ (1 - cos(π h))` (achieved at `k = (1, 1, 1)`). -/
theorem iInf_precondLaplacian3DEig {n : ℕ} (hn : 6 ≤ n) :
    (⨅ k, precondLaplacian3DEig n k) =
      (2 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
        (1 - Real.cos (Real.pi * meshStep n))) := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty ((Fin n × Fin n) × Fin n) := ⟨((⟨0, hn1⟩, ⟨0, hn1⟩), ⟨0, hn1⟩)⟩
  let c₀ : ℝ := Real.cos (Real.pi * meshStep n)
  have hc₀_gt : 9 / 10 < c₀ := by
    have hle : Real.pi * meshStep n ≤ Real.pi / 7 := by
      calc Real.pi * meshStep n = Real.pi / ((n : ℝ) + 1) := by rw [meshStep_def]; ring
        _ ≤ Real.pi / 7 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
            (by exact_mod_cast Nat.succ_le_succ hn)
    have hanti := Real.antitoneOn_cos
      ⟨(mul_pos Real.pi_pos (meshStep_pos n)).le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    exact lt_of_lt_of_le nine_tenths_lt_cos_pi_div_seven hanti
  have hc₀ : 0 ≤ c₀ := by linarith
  have hc₀_le1 : c₀ ≤ 1 := Real.cos_le_one _
  refine le_antisymm ?_ (le_ciInf fun k ↦ ?_)
  · have h0 : precondLaplacian3DEig n ((⟨0, hn1⟩, ⟨0, hn1⟩), ⟨0, hn1⟩) =
        (2 / 9) * ((2 + c₀) ^ 3 * (1 - c₀)) := by
      rw [precondLaplacian3DEig_apply, modeCos_def]; simp [c₀]; ring
    rw [← h0]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ (precondLaplacian3DEig_pos n j).le⟩
      ((⟨0, hn1⟩, ⟨0, hn1⟩), ⟨0, hn1⟩)
  · rw [precondLaplacian3DEig_apply]
    have h1D : ∀ {u v w : ℝ}, -c₀ ≤ u → u ≤ c₀ → -c₀ ≤ v → v ≤ c₀ → -c₀ ≤ w → w ≤ c₀ →
        min (poly3D (-c₀) v w) (poly3D c₀ v w) ≤ poly3D u v w := by
      intro u v w hu0 hu1 hv0 hv1 hw0 hw1
      have hvw : 0 ≤ (2 + v) * (2 + w) := by nlinarith
      have hq : ∀ t : ℝ, poly3D t v w =
          -((2 + v) * (2 + w)) * t ^ 2 +
          ((2 + v) * (2 + w) * (1 - v - w)) * t +
          2 * (2 + v) * (2 + w) * (3 - v - w) := by
        intro t; rw [poly3D_apply]; ring
      rw [hq u, hq (-c₀), hq c₀]
      exact concave_quad_min_endpoints hc₀ hu0 hu1 hvw
    have hperm12 : ∀ a b c : ℝ, poly3D a b c = poly3D b a c := fun a b c ↦ by
      rw [poly3D_apply, poly3D_apply]; ring
    have hperm13 : ∀ a b c : ℝ, poly3D a b c = poly3D c b a := fun a b c ↦ by
      rw [poly3D_apply, poly3D_apply]; ring
    have hperm23 : ∀ a b c : ℝ, poly3D a b c = poly3D a c b := fun a b c ↦ by
      rw [poly3D_apply, poly3D_apply]; ring
    have hcorner_bound : ∀ a b c : ℝ,
        (a = -c₀ ∨ a = c₀) → (b = -c₀ ∨ b = c₀) → (c = -c₀ ∨ c = c₀) →
        poly3D c₀ c₀ c₀ ≤ poly3D a b c := by
      intro a b c ha hb hc
      have h_nnn : poly3D c₀ c₀ c₀ ≤ poly3D (-c₀) (-c₀) (-c₀) := by
        rw [poly3D_apply, poly3D_apply]
        have hid : 3 * (2 - c₀) ^ 3 * (1 + c₀) - 3 * (2 + c₀) ^ 3 * (1 - c₀) =
            6 * c₀ * (5 * c₀ ^ 2 - 4) := by ring
        have hpos : 0 < 5 * c₀ ^ 2 - 4 := by nlinarith
        nlinarith
      have h_cnn : poly3D c₀ c₀ c₀ ≤ poly3D c₀ (-c₀) (-c₀) := by
        rw [poly3D_apply, poly3D_apply]
        have hid : (2 + c₀) * (2 - c₀) ^ 2 * (3 + c₀) - 3 * (2 + c₀) ^ 3 * (1 - c₀) =
            4 * c₀ * (4 * c₀ ^ 2 + c₀ ^ 3 + 2 * c₀ - 4) := by ring
        have hpos1 : 0 < 4 * c₀ ^ 2 + c₀ ^ 3 + 2 * c₀ - 4 := by nlinarith [sq_nonneg c₀]
        nlinarith
      have h_ccn : poly3D c₀ c₀ c₀ ≤ poly3D c₀ c₀ (-c₀) := by
        rw [poly3D_apply, poly3D_apply]
        have hid : (2 + c₀) ^ 2 * (2 - c₀) * (3 - c₀) - 3 * (2 + c₀) ^ 3 * (1 - c₀) =
            8 * c₀ * (c₀ - 1) + 14 * c₀ ^ 3 + 4 * c₀ ^ 4 := by ring
        nlinarith [sq_nonneg c₀]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · exact h_nnn
      · rw [hperm13 (-c₀) (-c₀) c₀]; exact h_cnn
      · rw [hperm12 (-c₀) c₀ (-c₀)]; exact h_cnn
      · rw [hperm13 (-c₀) c₀ c₀]; exact h_ccn
      · exact h_cnn
      · rw [hperm23 c₀ (-c₀) c₀]; exact h_ccn
      · exact h_ccn
      · exact le_refl _
    have hx0 := neg_first_le_modeCos k.1.1; have hx1 := modeCos_le_first k.1.1
    have hy0 := neg_first_le_modeCos k.1.2; have hy1 := modeCos_le_first k.1.2
    have hz0 := neg_first_le_modeCos k.2; have hz1 := modeCos_le_first k.2
    have h1 := h1D hx0 hx1 hy0 hy1 hz0 hz1
    have hL : poly3D c₀ c₀ c₀ ≤ poly3D (-c₀) (modeCos n k.1.2) (modeCos n k.2) := by
      have h2 := h1D hy0 hy1 (le_refl (-c₀)) (neg_le_self hc₀) hz0 hz1
      have hfin : poly3D c₀ c₀ c₀ ≤ poly3D (modeCos n k.1.2) (-c₀) (modeCos n k.2) := by
        refine le_trans (le_min ?_ ?_) h2
        · have h3 := h1D hz0 hz1 (le_refl (-c₀)) (neg_le_self hc₀)
            (le_refl (-c₀)) (neg_le_self hc₀)
          have hfin3 : poly3D c₀ c₀ c₀ ≤ poly3D (modeCos n k.2) (-c₀) (-c₀) :=
            (le_min (hcorner_bound _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
              (hcorner_bound _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))).trans h3
          exact hfin3.trans_eq (hperm13 (modeCos n k.2) (-c₀) (-c₀))
        · have h3 := h1D hz0 hz1 (neg_le_self hc₀) (le_refl c₀)
            (le_refl (-c₀)) (neg_le_self hc₀)
          have hfin3 : poly3D c₀ c₀ c₀ ≤ poly3D (modeCos n k.2) c₀ (-c₀) :=
            (le_min (hcorner_bound _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
              (hcorner_bound _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))).trans h3
          exact hfin3.trans_eq ((hperm12 (modeCos n k.2) c₀ (-c₀)).trans
            (hperm23 c₀ (modeCos n k.2) (-c₀)))
      exact hfin.trans_eq (hperm12 (modeCos n k.1.2) (-c₀) (modeCos n k.2))
    have hR : poly3D c₀ c₀ c₀ ≤ poly3D c₀ (modeCos n k.1.2) (modeCos n k.2) := by
      have h2 := h1D hy0 hy1 (neg_le_self hc₀) (le_refl c₀) hz0 hz1
      have hfin : poly3D c₀ c₀ c₀ ≤ poly3D (modeCos n k.1.2) c₀ (modeCos n k.2) := by
        refine le_trans (le_min ?_ ?_) h2
        · have h3 := h1D hz0 hz1 (le_refl (-c₀)) (neg_le_self hc₀)
            (neg_le_self hc₀) (le_refl c₀)
          have hfin3 : poly3D c₀ c₀ c₀ ≤ poly3D (modeCos n k.2) (-c₀) c₀ :=
            (le_min (hcorner_bound _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl))
              (hcorner_bound _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))).trans h3
          exact hfin3.trans_eq ((hperm12 (modeCos n k.2) (-c₀) c₀).trans
            (hperm23 (-c₀) (modeCos n k.2) c₀))
        · have h3 := h1D hz0 hz1 (neg_le_self hc₀) (le_refl c₀)
            (neg_le_self hc₀) (le_refl c₀)
          have hfin3 : poly3D c₀ c₀ c₀ ≤ poly3D (modeCos n k.2) c₀ c₀ :=
            (le_min (hcorner_bound _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl))
              (hcorner_bound _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))).trans h3
          exact hfin3.trans_eq (hperm13 (modeCos n k.2) c₀ c₀)
      exact hfin.trans_eq (hperm12 (modeCos n k.1.2) c₀ (modeCos n k.2))
    have hfin := (le_min hL hR).trans h1
    rw [poly3D_apply, poly3D_apply] at hfin
    linarith

end PreconditionedMinimumEigenvalues

/-! ### Floor-Indexed Formulas,
Upper Bounds, and Errata Witnesses -/

section ConditionNumberFormulas

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have hang : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [hang, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- Floor-rounded 1D peak mode index `⌊2 / (3h)⌋` (`\label{eq:kap-1d}`, `mass_CG.tex:178`). -/
noncomputable def paperIndex1D (n : ℕ) : ℕ :=
  ⌊2 / (3 * meshStep n)⌋₊

/-- Definitional unfolding of `paperIndex1D`. -/
theorem paperIndex1D_def (n : ℕ) :
    paperIndex1D n = ⌊2 / (3 * meshStep n)⌋₊ := by
  unfold paperIndex1D; rfl

/-- Floor-rounded 2D peak mode index `⌊1 / (2h)⌋` (`\label{eq:kap-2d}`, `mass_CG.tex:185`). -/
noncomputable def paperIndex2D (n : ℕ) : ℕ :=
  ⌊1 / (2 * meshStep n)⌋₊

/-- Definitional unfolding of `paperIndex2D`. -/
theorem paperIndex2D_def (n : ℕ) :
    paperIndex2D n = ⌊1 / (2 * meshStep n)⌋₊ := by
  unfold paperIndex2D; rfl

/-- Floor-rounded 3D peak mode index `β = ⌊arccos(1/4) / (π h)⌋`
(`\label{eq:kap-3d}`, `mass_CG.tex:190-192`). -/
noncomputable def paperIndex3D (n : ℕ) : ℕ :=
  ⌊Real.arccos (1 / 4) / (Real.pi * meshStep n)⌋₊

/-- Definitional unfolding of `paperIndex3D`. -/
theorem paperIndex3D_def (n : ℕ) :
    paperIndex3D n = ⌊Real.arccos (1 / 4) / (Real.pi * meshStep n)⌋₊ := by
  unfold paperIndex3D; rfl

/-- Paper's 1D condition-number expression (`\label{eq:kap-1d}`, `mass_CG.tex:178`). -/
noncomputable def paperKappaP1 (n : ℕ) : ℝ :=
  ((2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
   (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ)))) /
  ((2 + Real.cos (Real.pi * meshStep n)) * (1 - Real.cos (Real.pi * meshStep n)))

/-- Definitional unfolding of `paperKappaP1`. -/
theorem paperKappaP1_def (n : ℕ) :
    paperKappaP1 n =
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ)))) /
      ((2 + Real.cos (Real.pi * meshStep n)) * (1 - Real.cos (Real.pi * meshStep n))) := by
  unfold paperKappaP1; rfl

/-- Paper's 2D condition-number expression (`\label{eq:kap-2d}`, `mass_CG.tex:185`). -/
noncomputable def paperKappaP2 (n : ℕ) : ℝ :=
  ((2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
   (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ)))) /
  ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 * (1 - Real.cos (Real.pi * meshStep n)))

/-- Definitional unfolding of `paperKappaP2`. -/
theorem paperKappaP2_def (n : ℕ) :
    paperKappaP2 n =
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ)))) /
      ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 * (1 - Real.cos (Real.pi * meshStep n))) := by
  unfold paperKappaP2; rfl

/-- Paper's 3D condition-number expression (`\label{eq:kap-3d}`, `mass_CG.tex:190`). -/
noncomputable def paperKappaP3 (n : ℕ) : ℝ :=
  ((2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
   (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ)))) /
  ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 * (1 - Real.cos (Real.pi * meshStep n)))

/-- Definitional unfolding of `paperKappaP3`. -/
theorem paperKappaP3_def (n : ℕ) :
    paperKappaP3 n =
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ)))) /
      ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 * (1 - Real.cos (Real.pi * meshStep n))) := by
  unfold paperKappaP3; rfl

/-- Universal sharp upper bound on `κ₂(T₁)` for every `1 ≤ n`:
`κ₂(T₁) ≤ (9/4) / ((2 + cos(π h)) (1 - cos(π h)))`. -/
theorem l2CondNumber_precondLaplacian1D_le {n : ℕ} (hn : 1 ≤ n) :
    (precondLaplacian1D n).l2CondNumber ≤
      (9 / 4) /
        ((2 + Real.cos (Real.pi * meshStep n)) * (1 - Real.cos (Real.pi * meshStep n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [(l2CondNumber_precondLaplacian1D_eq_ratio hn).2, iInf_precondLaplacian1DEig hn]
  have hsup : (⨆ k, precondLaplacian1DEig n k) ≤ (2 / 3) * (9 / 4) := by
    refine ciSup_le fun k ↦ ?_
    rw [precondLaplacian1DEig_apply]
    exact mul_le_mul_of_nonneg_left (poly1D_le_nine_fourths _) (by norm_num)
  have hden_pos : 0 < (2 / 3) * ((2 + Real.cos (Real.pi * meshStep n)) *
      (1 - Real.cos (Real.pi * meshStep n))) := by
    have h1 : 0 < 2 + Real.cos (Real.pi * meshStep n) := by
      linarith [Real.neg_one_le_cos (Real.pi * meshStep n)]
    have h2 := one_sub_cos_pi_mul_meshStep_pos n
    positivity
  calc (⨆ k, precondLaplacian1DEig n k) /
        ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep n)) *
          (1 - Real.cos (Real.pi * meshStep n))))
      ≤ ((2 / 3) * (9 / 4)) /
          ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep n)) *
            (1 - Real.cos (Real.pi * meshStep n)))) :=
        div_le_div_of_nonneg_right hsup hden_pos.le
    _ = (9 / 4) / ((2 + Real.cos (Real.pi * meshStep n)) *
          (1 - Real.cos (Real.pi * meshStep n))) :=
        mul_div_mul_left _ _ (by norm_num)

/-- Universal sharp upper bound on `κ₂(T₂)` for every `1 ≤ n`:
`κ₂(T₂) ≤ 4 / ((2 + cos(π h))² (1 - cos(π h)))`. -/
theorem l2CondNumber_precondLaplacian2D_le {n : ℕ} (hn : 1 ≤ n) :
    (precondLaplacian2D n).l2CondNumber ≤
      4 / ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 * (1 - Real.cos (Real.pi * meshStep n))) := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  rw [(l2CondNumber_precondLaplacian2D_eq_ratio hn).2, iInf_precondLaplacian2DEig hn]
  have hsup : (⨆ k, precondLaplacian2DEig n k) ≤ (2 / 9) * 8 := by
    refine ciSup_le fun k ↦ ?_
    rw [precondLaplacian2DEig_apply]
    have h2d := poly2D_le_eight (neg_one_lt_modeCos n k.1).le (modeCos_lt_one n k.1).le
      (neg_one_lt_modeCos n k.2).le (modeCos_lt_one n k.2).le
    rw [poly2D_apply] at h2d
    have hid : ((2 + modeCos n k.1) * (2 + modeCos n k.2)) *
        ((1 - modeCos n k.1) + (1 - modeCos n k.2)) =
        (2 + modeCos n k.1) * (2 + modeCos n k.2) * (2 - modeCos n k.1 - modeCos n k.2) := by
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left h2d (by norm_num)
  have hden_pos : 0 < (4 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
      (1 - Real.cos (Real.pi * meshStep n))) := by
    have h1 : 0 < 2 + Real.cos (Real.pi * meshStep n) := by
      linarith [Real.neg_one_le_cos (Real.pi * meshStep n)]
    have h2 := one_sub_cos_pi_mul_meshStep_pos n
    positivity
  calc (⨆ k, precondLaplacian2DEig n k) /
        ((4 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
          (1 - Real.cos (Real.pi * meshStep n))))
      ≤ ((2 / 9) * 8) /
          ((4 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
            (1 - Real.cos (Real.pi * meshStep n)))) :=
        div_le_div_of_nonneg_right hsup hden_pos.le
    _ = 4 / ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
          (1 - Real.cos (Real.pi * meshStep n))) := by
        field_simp [hden_pos.ne']; ring

/-- Universal sharp upper bound on `κ₂(T₃)` for every `6 ≤ n`:
`κ₂(T₃) ≤ (3^7 / 2^8) / ((2 + cos(π h))³ (1 - cos(π h)))`. -/
theorem l2CondNumber_precondLaplacian3D_le {n : ℕ} (hn : 6 ≤ n) :
    (precondLaplacian3D n).l2CondNumber ≤
      (3 ^ 7 / 2 ^ 8) /
        ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 * (1 - Real.cos (Real.pi * meshStep n))) := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty ((Fin n × Fin n) × Fin n) := ⟨((⟨0, hn1⟩, ⟨0, hn1⟩), ⟨0, hn1⟩)⟩
  rw [(l2CondNumber_precondLaplacian3D_eq_ratio hn1).2, iInf_precondLaplacian3DEig hn]
  have hsup : (⨆ k, precondLaplacian3DEig n k) ≤ (2 / 27) * (9 / 4 : ℝ) ^ 4 := by
    refine ciSup_le fun k ↦ ?_
    rw [precondLaplacian3DEig_apply]
    have h3d := poly3D_le_max (neg_one_lt_modeCos n k.1.1).le (modeCos_lt_one n k.1.1).le
      (neg_one_lt_modeCos n k.1.2).le (modeCos_lt_one n k.1.2).le
      (neg_one_lt_modeCos n k.2).le (modeCos_lt_one n k.2).le
    rw [poly3D_apply] at h3d
    have hid : ((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2)) *
        ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2)) =
        (2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2) *
          (3 - modeCos n k.1.1 - modeCos n k.1.2 - modeCos n k.2) := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left h3d (by norm_num)
  have hden_pos : 0 < (2 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
      (1 - Real.cos (Real.pi * meshStep n))) := by
    have h1 : 0 < 2 + Real.cos (Real.pi * meshStep n) := by
      linarith [Real.neg_one_le_cos (Real.pi * meshStep n)]
    have h2 := one_sub_cos_pi_mul_meshStep_pos n
    positivity
  calc (⨆ k, precondLaplacian3DEig n k) /
        ((2 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
          (1 - Real.cos (Real.pi * meshStep n))))
      ≤ ((2 / 27) * (9 / 4 : ℝ) ^ 4) /
          ((2 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
            (1 - Real.cos (Real.pi * meshStep n)))) :=
        div_le_div_of_nonneg_right hsup hden_pos.le
    _ = (3 ^ 7 / 2 ^ 8) /
          ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
            (1 - Real.cos (Real.pi * meshStep n))) := by
        field_simp [hden_pos.ne']; ring

/-- Exactness of `\label{eq:kap-1d}` whenever `n % 3 = 2` (so `2 / (3h) ∈ ℕ` hits `-1/2`). -/
theorem l2CondNumber_precondLaplacian1D_eq_paperKappaP1_of_mod_three {n : ℕ} (hmod : n % 3 = 2) :
    (precondLaplacian1D n).l2CondNumber = paperKappaP1 n := by
  have hn : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
  have harg : 2 / (3 * meshStep (3 * m + 2)) = ((2 * (m + 1) : ℕ) : ℝ) := by
    rw [meshStep_def]; push_cast; field_simp; ring
  have hidx : paperIndex1D (3 * m + 2) = 2 * (m + 1) := by
    unfold paperIndex1D; rw [harg, Nat.floor_natCast]
  have hcos_idx : Real.cos (Real.pi * meshStep (3 * m + 2) * (paperIndex1D (3 * m + 2) : ℝ)) =
      -(1 / 2) := by
    rw [hidx, meshStep_def]
    have hang : Real.pi * (1 / (((3 * m + 2 : ℕ) : ℝ) + 1)) * ((2 * (m + 1) : ℕ) : ℝ) =
        2 * Real.pi / 3 := by push_cast; field_simp; ring
    rw [hang, cos_two_pi_div_three]
  have hpaper : paperKappaP1 (3 * m + 2) =
      (9 / 4) / ((2 + Real.cos (Real.pi * meshStep (3 * m + 2))) *
        (1 - Real.cos (Real.pi * meshStep (3 * m + 2)))) := by
    rw [paperKappaP1_def, hcos_idx]; ring
  refine le_antisymm ?_ ?_
  · rw [hpaper]; exact l2CondNumber_precondLaplacian1D_le hn
  · let kpeak : Fin (3 * m + 2) := ⟨2 * m + 1, by omega⟩
    have hcos_kpeak : modeCos (3 * m + 2) kpeak = -(1 / 2) := by
      rw [modeCos_def]
      have hang : Real.pi * meshStep (3 * m + 2) * ((kpeak.1 : ℝ) + 1) = 2 * Real.pi / 3 := by
        dsimp [kpeak]; rw [meshStep_def]; push_cast; field_simp; ring
      rw [hang, cos_two_pi_div_three]
    have hkpeak_eig : precondLaplacian1DEig (3 * m + 2) kpeak = (2 / 3) * (9 / 4) := by
      rw [precondLaplacian1DEig_apply, hcos_kpeak]; ring
    rw [(l2CondNumber_precondLaplacian1D_eq_ratio hn).2, iInf_precondLaplacian1DEig hn, hpaper]
    have hle_sup : (2 / 3) * (9 / 4) ≤ ⨆ k, precondLaplacian1DEig (3 * m + 2) k := by
      rw [← hkpeak_eig]
      exact le_ciSup ⟨(2 / 3) * (9 / 4), Set.forall_mem_range.mpr fun k ↦ by
        rw [precondLaplacian1DEig_apply]
        exact mul_le_mul_of_nonneg_left (poly1D_le_nine_fourths _) (by norm_num)⟩ kpeak
    have hden_pos : 0 < (2 / 3) * ((2 + Real.cos (Real.pi * meshStep (3 * m + 2))) *
        (1 - Real.cos (Real.pi * meshStep (3 * m + 2)))) := by
      have h1 : 0 < 2 + Real.cos (Real.pi * meshStep (3 * m + 2)) := by
        linarith [Real.neg_one_le_cos (Real.pi * meshStep (3 * m + 2))]
      have h2 := one_sub_cos_pi_mul_meshStep_pos (3 * m + 2)
      positivity
    calc (9 / 4) / ((2 + Real.cos (Real.pi * meshStep (3 * m + 2))) *
          (1 - Real.cos (Real.pi * meshStep (3 * m + 2))))
        = ((2 / 3) * (9 / 4)) /
            ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep (3 * m + 2))) *
              (1 - Real.cos (Real.pi * meshStep (3 * m + 2))))) := by
          rw [mul_div_mul_left _ _ (by norm_num)]
      _ ≤ (⨆ k, precondLaplacian1DEig (3 * m + 2) k) /
            ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep (3 * m + 2))) *
              (1 - Real.cos (Real.pi * meshStep (3 * m + 2))))) :=
          div_le_div_of_nonneg_right hle_sup hden_pos.le

/-- Exactness of `\label{eq:kap-2d}` whenever `Odd n` (so `1 / (2h) ∈ ℕ` hits `0`). -/
theorem l2CondNumber_precondLaplacian2D_eq_paperKappaP2_of_odd {n : ℕ} (hodd : Odd n) :
    (precondLaplacian2D n).l2CondNumber = paperKappaP2 n := by
  obtain ⟨m, rfl⟩ := hodd
  have hn : 1 ≤ 2 * m + 1 := by omega
  have : Nonempty (Fin (2 * m + 1) × Fin (2 * m + 1)) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have harg : 1 / (2 * meshStep (2 * m + 1)) = ((m + 1 : ℕ) : ℝ) := by
    rw [meshStep_def]; push_cast; field_simp; ring
  have hidx : paperIndex2D (2 * m + 1) = m + 1 := by
    unfold paperIndex2D; rw [harg, Nat.floor_natCast]
  have hcos_idx :
      Real.cos (Real.pi * meshStep (2 * m + 1) * (paperIndex2D (2 * m + 1) : ℝ)) = 0 := by
    rw [hidx, meshStep_def]
    have hang : Real.pi * (1 / (((2 * m + 1 : ℕ) : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) =
        Real.pi / 2 := by push_cast; field_simp; ring
    rw [hang, Real.cos_pi_div_two]
  have hpaper : paperKappaP2 (2 * m + 1) =
      4 / ((2 + Real.cos (Real.pi * meshStep (2 * m + 1))) ^ 2 *
        (1 - Real.cos (Real.pi * meshStep (2 * m + 1)))) := by
    rw [paperKappaP2_def, hcos_idx]; ring
  refine le_antisymm ?_ ?_
  · rw [hpaper]; exact l2CondNumber_precondLaplacian2D_le hn
  · let kpeak : Fin (2 * m + 1) := ⟨m, by omega⟩
    have hcos_kpeak : modeCos (2 * m + 1) kpeak = 0 := by
      rw [modeCos_def]
      have hang : Real.pi * meshStep (2 * m + 1) * ((kpeak.1 : ℝ) + 1) = Real.pi / 2 := by
        dsimp [kpeak]; rw [meshStep_def]; push_cast; field_simp; ring
      rw [hang, Real.cos_pi_div_two]
    have hkpeak_eig : precondLaplacian2DEig (2 * m + 1) (kpeak, kpeak) = (2 / 9) * 8 := by
      rw [precondLaplacian2DEig_apply, hcos_kpeak]; ring
    rw [(l2CondNumber_precondLaplacian2D_eq_ratio hn).2, iInf_precondLaplacian2DEig hn, hpaper]
    have hle_sup : (2 / 9) * 8 ≤ ⨆ k, precondLaplacian2DEig (2 * m + 1) k := by
      rw [← hkpeak_eig]
      exact le_ciSup ⟨(2 / 9) * 8, Set.forall_mem_range.mpr fun k ↦ by
        rw [precondLaplacian2DEig_apply]
        have h2d := poly2D_le_eight (neg_one_lt_modeCos (2 * m + 1) k.1).le
          (modeCos_lt_one (2 * m + 1) k.1).le
          (neg_one_lt_modeCos (2 * m + 1) k.2).le (modeCos_lt_one (2 * m + 1) k.2).le
        rw [poly2D_apply] at h2d
        have hid : ((2 + modeCos (2 * m + 1) k.1) * (2 + modeCos (2 * m + 1) k.2)) *
            ((1 - modeCos (2 * m + 1) k.1) + (1 - modeCos (2 * m + 1) k.2)) =
            (2 + modeCos (2 * m + 1) k.1) * (2 + modeCos (2 * m + 1) k.2) *
              (2 - modeCos (2 * m + 1) k.1 - modeCos (2 * m + 1) k.2) := by ring
        rw [hid]; exact mul_le_mul_of_nonneg_left h2d (by norm_num)⟩ (kpeak, kpeak)
    have hden_pos : 0 < (4 / 9) * ((2 + Real.cos (Real.pi * meshStep (2 * m + 1))) ^ 2 *
        (1 - Real.cos (Real.pi * meshStep (2 * m + 1)))) := by
      have h1 : 0 < 2 + Real.cos (Real.pi * meshStep (2 * m + 1)) := by
        linarith [Real.neg_one_le_cos (Real.pi * meshStep (2 * m + 1))]
      have h2 := one_sub_cos_pi_mul_meshStep_pos (2 * m + 1)
      positivity
    calc 4 / ((2 + Real.cos (Real.pi * meshStep (2 * m + 1))) ^ 2 *
          (1 - Real.cos (Real.pi * meshStep (2 * m + 1))))
        = ((2 / 9) * 8) /
            ((4 / 9) * ((2 + Real.cos (Real.pi * meshStep (2 * m + 1))) ^ 2 *
              (1 - Real.cos (Real.pi * meshStep (2 * m + 1))))) := by
          field_simp [hden_pos.ne']; ring
      _ ≤ (⨆ k, precondLaplacian2DEig (2 * m + 1) k) /
            ((4 / 9) * ((2 + Real.cos (Real.pi * meshStep (2 * m + 1))) ^ 2 *
              (1 - Real.cos (Real.pi * meshStep (2 * m + 1))))) :=
          div_le_div_of_nonneg_right hle_sup hden_pos.le

/-- Coarse-mesh 1D discrepancy witness (`README.md#formalization-notes`): at `n = 3` (`h = 1/4`),
`⌊2/(3h)⌋ = 2`
gives `paperKappaP1 3 < κ₂(T₁(3))` because mode `k = 3` (`cos(3π/4) = -√2/2`) achieves a strictly
larger eigenvalue `(2/3)(3 + √2)/2` than mode `k = 2` (`cos(π/2) = 0`, eigenvalue `(2/3) · 2`). -/
theorem paperKappaP1_lt_l2CondNumber_three :
    paperKappaP1 3 < (precondLaplacian1D 3).l2CondNumber := by
  have : Nonempty (Fin 3) := ⟨⟨0, by omega⟩⟩
  have harg : 2 / (3 * meshStep 3) = 8 / 3 := by rw [meshStep_def]; norm_num
  have hidx : paperIndex1D 3 = 2 := by
    unfold paperIndex1D; rw [harg]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hcos2 : Real.cos (Real.pi * meshStep 3 * (paperIndex1D 3 : ℝ)) = 0 := by
    rw [hidx, meshStep_def]
    have hang : Real.pi * (1 / (((3 : ℕ) : ℝ) + 1)) * ((2 : ℕ) : ℝ) = Real.pi / 2 := by
      push_cast; ring
    rw [hang, Real.cos_pi_div_two]
  have hpaper : paperKappaP1 3 =
      2 / ((2 + Real.cos (Real.pi * meshStep 3)) * (1 - Real.cos (Real.pi * meshStep 3))) := by
    rw [paperKappaP1_def, hcos2]; ring
  let k2 : Fin 3 := ⟨2, by omega⟩
  have hcos_k2 : modeCos 3 k2 = -(Real.sqrt 2 / 2) := by
    rw [modeCos_def]
    have hang : Real.pi * meshStep 3 * ((k2.1 : ℝ) + 1) = Real.pi - Real.pi / 4 := by
      dsimp [k2]; rw [meshStep_def]; push_cast; ring
    rw [hang, Real.cos_pi_sub, Real.cos_pi_div_four]
  have heig_k2 : precondLaplacian1DEig 3 k2 = (2 / 3) * ((3 + Real.sqrt 2) / 2) := by
    rw [precondLaplacian1DEig_apply, hcos_k2]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hle_sup : (2 / 3) * ((3 + Real.sqrt 2) / 2) ≤ ⨆ k, precondLaplacian1DEig 3 k := by
    rw [← heig_k2]
    exact le_ciSup ⟨(2 / 3) * (9 / 4), Set.forall_mem_range.mpr fun k ↦ by
      rw [precondLaplacian1DEig_apply]
      exact mul_le_mul_of_nonneg_left (poly1D_le_nine_fourths _) (by norm_num)⟩ k2
  rw [(l2CondNumber_precondLaplacian1D_eq_ratio (by omega)).2,
    iInf_precondLaplacian1DEig (by omega), hpaper]
  have hden_pos : 0 < (2 / 3) * ((2 + Real.cos (Real.pi * meshStep 3)) *
      (1 - Real.cos (Real.pi * meshStep 3))) := by
    have h1 : 0 < 2 + Real.cos (Real.pi * meshStep 3) := by
      linarith [Real.neg_one_le_cos (Real.pi * meshStep 3)]
    have h2 := one_sub_cos_pi_mul_meshStep_pos 3
    positivity
  have hsqrt_gt : (2 : ℝ) < (3 + Real.sqrt 2) / 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  calc 2 / ((2 + Real.cos (Real.pi * meshStep 3)) * (1 - Real.cos (Real.pi * meshStep 3)))
      = ((2 / 3) * 2) / ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep 3)) *
          (1 - Real.cos (Real.pi * meshStep 3)))) := by rw [mul_div_mul_left _ _ (by norm_num)]
    _ < ((2 / 3) * ((3 + Real.sqrt 2) / 2)) /
          ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep 3)) *
            (1 - Real.cos (Real.pi * meshStep 3)))) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsqrt_gt (by norm_num)) hden_pos
    _ ≤ (⨆ k, precondLaplacian1DEig 3 k) /
          ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep 3)) *
            (1 - Real.cos (Real.pi * meshStep 3)))) :=
        div_le_div_of_nonneg_right hle_sup hden_pos.le

/-- Coarse-mesh 2D discrepancy witness (`README.md#formalization-notes`): at `n = 2` (`h = 1/3`),
`⌊1/(2h)⌋ = 1`
gives `paperKappaP2 2 = 1 < 125 / 81 = κ₂(T₂(2))` because mode `(2, 2)` (`cos(2π/3) = -1/2`)
gives a larger eigenvalue than mode `(1, 1)` (`cos(π/3) = 1/2`). -/
theorem paperKappaP2_lt_l2CondNumber_two :
    paperKappaP2 2 < (precondLaplacian2D 2).l2CondNumber := by
  have : Nonempty (Fin 2 × Fin 2) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have harg : 1 / (2 * meshStep 2) = 3 / 2 := by rw [meshStep_def]; norm_num
  have hidx : paperIndex2D 2 = 1 := by
    unfold paperIndex2D; rw [harg, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hpaper : paperKappaP2 2 = 1 := by
    rw [paperKappaP2_def, hidx]
    have hnum_pos : 0 < (2 + Real.cos (Real.pi * meshStep 2)) ^ 2 *
        (1 - Real.cos (Real.pi * meshStep 2)) := by
      have h1 : 0 < 2 + Real.cos (Real.pi * meshStep 2) := by
        linarith [Real.neg_one_le_cos (Real.pi * meshStep 2)]
      have h2 := one_sub_cos_pi_mul_meshStep_pos 2
      positivity
    simp only [Nat.cast_one, mul_one]
    exact div_self hnum_pos.ne'
  let k11 : Fin 2 × Fin 2 := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hcos1 : modeCos 2 ⟨1, by omega⟩ = -(1 / 2) := by
    rw [modeCos_def]
    have hang : Real.pi * meshStep 2 * (((1 : ℕ) : ℝ) + 1) = 2 * Real.pi / 3 := by
      rw [meshStep_def]; push_cast; ring
    rw [hang, cos_two_pi_div_three]
  have heig11 : precondLaplacian2DEig 2 k11 = (2 / 9) * (27 / 4) := by
    change precondLaplacian2DEig 2 (⟨1, by omega⟩, ⟨1, by omega⟩) = _
    rw [precondLaplacian2DEig_apply, hcos1]; ring
  have hcos0 : Real.cos (Real.pi * meshStep 2) = 1 / 2 := by
    have hang : Real.pi * meshStep 2 = Real.pi / 3 := by rw [meshStep_def]; ring
    rw [hang, Real.cos_pi_div_three]
  rw [(l2CondNumber_precondLaplacian2D_eq_ratio (by omega)).2,
    iInf_precondLaplacian2DEig (by omega), hpaper, hcos0]
  have hle_sup : (2 / 9) * (27 / 4) ≤ ⨆ k, precondLaplacian2DEig 2 k := by
    rw [← heig11]
    exact le_ciSup ⟨(2 / 9) * 8, Set.forall_mem_range.mpr fun k ↦ by
      rw [precondLaplacian2DEig_apply]
      have h2d := poly2D_le_eight (neg_one_lt_modeCos 2 k.1).le (modeCos_lt_one 2 k.1).le
        (neg_one_lt_modeCos 2 k.2).le (modeCos_lt_one 2 k.2).le
      rw [poly2D_apply] at h2d
      have hid : ((2 + modeCos 2 k.1) * (2 + modeCos 2 k.2)) *
          ((1 - modeCos 2 k.1) + (1 - modeCos 2 k.2)) =
          (2 + modeCos 2 k.1) * (2 + modeCos 2 k.2) * (2 - modeCos 2 k.1 - modeCos 2 k.2) := by
        ring
      rw [hid]; exact mul_le_mul_of_nonneg_left h2d (by norm_num)⟩ k11
  have hden : (4 / 9) * ((2 + (1 / 2 : ℝ)) ^ 2 * (1 - 1 / 2)) = (4 / 9) * (25 / 8) := by norm_num
  rw [hden]
  calc (1 : ℝ) < ((2 / 9) * (27 / 4)) / ((4 / 9) * (25 / 8)) := by norm_num
    _ ≤ (⨆ k, precondLaplacian2DEig 2 k) / ((4 / 9) * (25 / 8)) :=
      div_le_div_of_nonneg_right hle_sup (by norm_num)

/-- Coarse-mesh 3D discrepancy witness (`README.md#formalization-notes`): at `n = 1` (`h = 1/2`),
`β = ⌊arccos(1/4) / (π/2)⌋ = 0` makes `paperKappaP3 1 = 0`, whereas `T₃(1)` is a `1 × 1`
positive definite matrix with `κ₂(T₃(1)) = 1`. -/
theorem paperKappaP3_eq_zero_and_l2CondNumber_one :
    paperKappaP3 1 = 0 ∧ (precondLaplacian3D 1).l2CondNumber = 1 := by
  have : Nonempty ((Fin 1 × Fin 1) × Fin 1) := ⟨((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩)⟩
  have hβ_lt : Real.arccos (1 / 4) / (Real.pi * meshStep 1) < 1 := by
    have hstep : Real.pi * meshStep 1 = Real.pi / 2 := by rw [meshStep_def]; push_cast; ring
    rw [hstep, div_lt_one (by positivity)]
    have hlt : Real.arccos (1 / 4) < Real.arccos 0 :=
      Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    rwa [Real.arccos_zero] at hlt
  have hidx : paperIndex3D 1 = 0 := by
    unfold paperIndex3D
    exact Nat.floor_eq_zero.mpr hβ_lt
  have hpaper : paperKappaP3 1 = 0 := by
    rw [paperKappaP3_def, hidx]; simp
  have hk0 : ∀ k : (Fin 1 × Fin 1) × Fin 1, k = ((0, 0), 0) := fun k ↦ by
    rcases k with ⟨⟨a, b⟩, c⟩; fin_cases a; fin_cases b; fin_cases c; rfl
  have hcond1 : (precondLaplacian3D 1).l2CondNumber = 1 := by
    rw [(l2CondNumber_precondLaplacian3D_eq_ratio (by omega)).2]
    have hsup : (⨆ k, precondLaplacian3DEig 1 k) = precondLaplacian3DEig 1 ((0, 0), 0) :=
      le_antisymm (ciSup_le fun k ↦ by rw [hk0 k])
        (le_ciSup (Set.finite_range _).bddAbove ((0, 0), 0))
    have hinf : (⨅ k, precondLaplacian3DEig 1 k) = precondLaplacian3DEig 1 ((0, 0), 0) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow ((0, 0), 0))
        (le_ciInf fun k ↦ by rw [hk0 k])
    rw [hsup, hinf, div_self (precondLaplacian3DEig_pos 1 ((0, 0), 0)).ne']
  exact ⟨hpaper, hcond1⟩

end ConditionNumberFormulas

end Papers.arxiv_2111_03191
