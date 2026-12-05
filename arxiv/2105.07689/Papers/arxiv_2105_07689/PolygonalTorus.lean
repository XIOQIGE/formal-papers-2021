module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Karamanlis, "Simplices and
   Regular Polygonal Tori in Euclidean Ramsey Theory", arXiv:2105.07689 (v3),
   https://arxiv.org/abs/2105.07689 (DOI: https://doi.org/10.37236/10944). Original paper
   copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07689.Simplex

/-!
# Regular Polygons and Regular Polygonal Tori

Foundational definitions and APIs for regular planar `m`-gons backed by `Polygon.regular`
(`IsRegularPolygonSet`, `modelRegularPolygon`), `L²` product coordinates (`blockTwoEquiv`,
`flattenBlockTwoEquiv`, `appendBlockTwoEquiv`, `planarProduct`), and regular, `m`-regular, and
`(m, r)`-regular polygonal tori (`IsRegularPolygonalTorus`, `IsMRegularPolygonalTorus`,
`IsMRRegularPolygonalTorus`, `modelMRRegularTorus`).

## Main declarations

* `Papers.arxiv_2105_07689.IsRegularPolygonSet`,
  `Papers.arxiv_2105_07689.modelRegularPolygon`,
  `Papers.arxiv_2105_07689.isRegularPolygonSet_modelRegularPolygon`,
  `Papers.arxiv_2105_07689.ncard_regular_vertexSet_le`,
  `Papers.arxiv_2105_07689.regular_zero_apply_coords`,
  `Papers.arxiv_2105_07689.dist_polar_circle`,
  `Papers.arxiv_2105_07689.dist_regular_vertices`,
  `Papers.arxiv_2105_07689.sin_pi_div_pos`,
  `Papers.arxiv_2105_07689.dist_regular_zero_one`.
* `Papers.arxiv_2105_07689.blockTwoEquiv`, `Papers.arxiv_2105_07689.flattenBlockTwoEquiv`,
  `Papers.arxiv_2105_07689.appendBlockTwoEquiv`, `Papers.arxiv_2105_07689.planarProduct`,
  `Papers.arxiv_2105_07689.embedsInto_planarProduct_of_dist_sq`,
  `Papers.arxiv_2105_07689.embedsInto_planarProduct_flatten`,
  `Papers.arxiv_2105_07689.embedsInto_planarProduct_append`,
  `Papers.arxiv_2105_07689.IsRegularPolygonalTorus`,
  `Papers.arxiv_2105_07689.IsMRegularPolygonalTorus`,
  `Papers.arxiv_2105_07689.IsMRRegularPolygonalTorus`,
  `Papers.arxiv_2105_07689.modelMRRegularTorus`,
  `Papers.arxiv_2105_07689.isMRegularPolygonalTorus_flatten`,
  `Papers.arxiv_2105_07689.isMRegularPolygonalTorus_append`,
  `Papers.arxiv_2105_07689.isMRRegularPolygonalTorus_modelMRRegularTorus`,
  `Papers.arxiv_2105_07689.embedsInto_modelMRRegularTorus_of_subsingleton`.
* Sanity-check benchmarks:
  `Papers.arxiv_2105_07689.embedsInto_standardRegularSimplexSet_three_model`,
  `Papers.arxiv_2105_07689.not_isRegularPolygonSet_one`,
  `Papers.arxiv_2105_07689.not_isRegularPolygonalTorus_zero`.

## Source correspondence

* `arXiv:2105.07689`
  `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex` (lines 89–105):
  - Section 1, Definition (lines 89–92) and Section 2 (line 104):
    `Papers.arxiv_2105_07689.IsRegularPolygonSet`,
    `Papers.arxiv_2105_07689.modelRegularPolygon`,
    `Papers.arxiv_2105_07689.planarProduct`,
    `Papers.arxiv_2105_07689.IsRegularPolygonalTorus`,
    `Papers.arxiv_2105_07689.IsMRegularPolygonalTorus`,
    `Papers.arxiv_2105_07689.IsMRRegularPolygonalTorus`,
    `Papers.arxiv_2105_07689.modelMRRegularTorus`.

## Formalization notes

None.
-/

public section

open scoped Real InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2105_07689

/-! ### Section 1: Regular Polygons (`IsRegularPolygonSet`, `modelRegularPolygon`) -/

section RegularPolygons

/-- A planar set `T ⊆ ℝ²` is a regular `m`-gon of circumradius `r` if `2 ≤ m`, `0 < r`, and `T` is
the vertex set of `Polygon.regular m c r θ₀` for some center `c` and initial angle `θ₀`. -/
def IsRegularPolygonSet (m : ℕ) (r : ℝ) (T : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  2 ≤ m ∧ 0 < r ∧
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ), T = (Polygon.regular m c r θ₀).vertexSet

/-- Definitional equality for `Papers.arxiv_2105_07689.IsRegularPolygonSet`. -/
theorem isRegularPolygonSet_def (m : ℕ) (r : ℝ) (T : Set (EuclideanSpace ℝ (Fin 2))) :
    IsRegularPolygonSet m r T =
      (2 ≤ m ∧ 0 < r ∧ ∃ (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ),
        T = (Polygon.regular m c r θ₀).vertexSet) := by rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsRegularPolygonSet`. -/
@[grind =] theorem isRegularPolygonSet_iff {m : ℕ} {r : ℝ}
    {T : Set (EuclideanSpace ℝ (Fin 2))} :
    IsRegularPolygonSet m r T ↔
      2 ≤ m ∧ 0 < r ∧ ∃ (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ),
        T = (Polygon.regular m c r θ₀).vertexSet := Iff.rfl

/-- Canonical centered regular `m`-gon of circumradius `r` with initial angle `0`. -/
noncomputable def modelRegularPolygon (m : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Polygon.regular m 0 r 0).vertexSet

/-- Definitional expansion of `Papers.arxiv_2105_07689.modelRegularPolygon`. -/
theorem modelRegularPolygon_def (m : ℕ) (r : ℝ) :
    modelRegularPolygon m r = (Polygon.regular m 0 r 0).vertexSet := by rfl

/-- Membership criterion for `Papers.arxiv_2105_07689.modelRegularPolygon`. -/
@[simp, grind =] theorem mem_modelRegularPolygon_iff {m : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ modelRegularPolygon m r ↔ ∃ k : Fin m, Polygon.regular m 0 r 0 k = x := by
  rw [modelRegularPolygon_def, Polygon.mem_vertexSet_iff]

/-- Every canonical `modelRegularPolygon m r` with `2 ≤ m` and `0 < r` is an
`IsRegularPolygonSet`. -/
theorem isRegularPolygonSet_modelRegularPolygon {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) :
    IsRegularPolygonSet m r (modelRegularPolygon m r) :=
  ⟨hm, hr, 0, 0, modelRegularPolygon_def m r⟩

/-- An `IsRegularPolygonSet m r T` satisfies `2 ≤ m`. -/
theorem IsRegularPolygonSet.two_le {m : ℕ} {r : ℝ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsRegularPolygonSet m r T) : 2 ≤ m := h.1

/-- An `IsRegularPolygonSet m r T` has strictly positive radius `0 < r`. -/
theorem IsRegularPolygonSet.radius_pos {m : ℕ} {r : ℝ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsRegularPolygonSet m r T) : 0 < r := h.2.1

/-- Every `IsRegularPolygonSet` is nonempty. -/
theorem IsRegularPolygonSet.nonempty {m : ℕ} {r : ℝ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsRegularPolygonSet m r T) : T.Nonempty := by
  rcases h with ⟨hm, _, c, θ₀, rfl⟩
  exact ⟨Polygon.regular m c r θ₀ ⟨0, by omega⟩, Polygon.apply_mem_vertexSet _ _⟩

/-- Every `IsRegularPolygonSet` is finite. -/
theorem IsRegularPolygonSet.finite {m : ℕ} {r : ℝ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsRegularPolygonSet m r T) : T.Finite := by
  rcases h with ⟨_, _, c, θ₀, rfl⟩
  exact Polygon.finite_vertexSet _

/-- The vertex set of `Polygon.regular m c r θ₀` has cardinality at most `m` for every
`m : ℕ`. -/
theorem ncard_regular_vertexSet_le (m : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    (Polygon.regular m c r θ₀).vertexSet.ncard ≤ m := by
  rw [Polygon.vertexSet_def, ← Set.image_univ]
  calc
    (Polygon.regular m c r θ₀ '' Set.univ).ncard ≤ (Set.univ : Set (Fin m)).ncard :=
      Set.ncard_image_le Set.finite_univ
    _ = m := by simp

/-- Explicit planar vector coordinates of vertex `k` of `Polygon.regular m 0 r 0`. -/
theorem regular_zero_apply_coords (m : ℕ) (r : ℝ) (k : Fin m) :
    Polygon.regular m 0 r 0 k =
      !₂[r * Real.cos (2 * Real.pi * (k : ℕ) / m),
         r * Real.sin (2 * Real.pi * (k : ℕ) / m)] := by
  ext i
  fin_cases i <;> simp

/-- Chord length formula for two points at angles `α` and `β` on a planar circle of radius
`|r|`. -/
theorem dist_polar_circle (r α β : ℝ) :
    dist (!₂[r * Real.cos α, r * Real.sin α] : EuclideanSpace ℝ (Fin 2))
      !₂[r * Real.cos β, r * Real.sin β] =
      2 * |r| * |Real.sin ((β - α) / 2)| := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  have hcos : Real.cos (β - α) = 1 - 2 * Real.sin ((β - α) / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' ((β - α) / 2)
    have h2 := Real.sin_sq_add_cos_sq ((β - α) / 2)
    rw [show 2 * ((β - α) / 2) = β - α by ring] at h1
    linarith
  have hsub := Real.cos_sub β α
  have ha := Real.cos_sq_add_sin_sq α
  have hb := Real.cos_sq_add_sin_sq β
  calc
    (r * Real.cos α - r * Real.cos β) ^ 2 + (r * Real.sin α - r * Real.sin β) ^ 2
        = r ^ 2 * ((Real.cos α ^ 2 + Real.sin α ^ 2) + (Real.cos β ^ 2 + Real.sin β ^ 2) -
            2 * (Real.cos β * Real.cos α + Real.sin β * Real.sin α)) := by ring
    _ = r ^ 2 * (1 + 1 - 2 * Real.cos (β - α)) := by rw [ha, hb, hsub]
    _ = 4 * r ^ 2 * Real.sin ((β - α) / 2) ^ 2 := by rw [hcos]; ring
    _ = (2 * |r| * |Real.sin ((β - α) / 2)|) ^ 2 := by
      simp only [mul_pow, sq_abs]; ring

/-- Distance between vertices `j` and `k` of `Polygon.regular m c r θ₀`. -/
theorem dist_regular_vertices (m : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ)
    (j k : Fin m) :
    dist (Polygon.regular m c r θ₀ j) (Polygon.regular m c r θ₀ k) =
      2 * |r| * |Real.sin (Real.pi * ((k : ℝ) - j) / m)| := by
  have hcoord : ∀ idx : Fin m, Polygon.regular m c r θ₀ idx =
      c + !₂[r * Real.cos (θ₀ + 2 * Real.pi * (idx : ℕ) / m),
             r * Real.sin (θ₀ + 2 * Real.pi * (idx : ℕ) / m)] := by
    intro idx
    ext i
    fin_cases i <;> simp
  rw [hcoord j, hcoord k, dist_add_left, dist_polar_circle]
  congr 3
  ring

/-- Positivity of `sin (π / m)` for `2 ≤ m`. -/
theorem sin_pi_div_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi / m) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos)
    ((div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos]))

/-- Distance between adjacent vertices `0` and `1` of `Polygon.regular m c r θ₀`
(`2 ≤ m`, `0 ≤ r`). -/
theorem dist_regular_zero_one {m : ℕ} (hm : 2 ≤ m) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    dist (Polygon.regular m c r θ₀ ⟨0, by omega⟩) (Polygon.regular m c r θ₀ ⟨1, by omega⟩) =
      2 * r * Real.sin (Real.pi / m) := by
  rw [dist_regular_vertices]
  simp only [Nat.cast_zero, Nat.cast_one, sub_zero, mul_one]
  rw [abs_of_nonneg hr, abs_of_pos (sin_pi_div_pos hm)]

end RegularPolygons

/-! ### Section 2: Product Coordinates and Regular Polygonal Tori -/

section ProductCoordinates

/-- Canonical linear isometry equivalence identifying `PiLp 2 (fun _ : Fin n ↦ ℝ²)` with
`EuclideanSpace ℝ (Fin (2 * n))` via `(i, j) ↦ 2 * i + j`. -/
noncomputable def blockTwoEquiv (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Fin 2) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))))

/-- Definitional expansion of `Papers.arxiv_2105_07689.blockTwoEquiv`. -/
theorem blockTwoEquiv_def (n : ℕ) :
    blockTwoEquiv n =
      (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Fin 2) ↦ ℝ)).symm.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          ((Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans
            (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))))) := by rfl

/-- `blockTwoEquiv` preserves distances. -/
theorem dist_blockTwoEquiv (n : ℕ)
    (x y : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))) :
    dist (blockTwoEquiv n x) (blockTwoEquiv n y) = dist x y :=
  (blockTwoEquiv n).dist_map x y

/-- `blockTwoEquiv` preserves norms. -/
theorem norm_blockTwoEquiv (n : ℕ)
    (x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))) :
    ‖blockTwoEquiv n x‖ = ‖x‖ :=
  (blockTwoEquiv n).norm_map x

/-- Squared distance identity for `Papers.arxiv_2105_07689.blockTwoEquiv`. -/
theorem dist_sq_blockTwoEquiv (n : ℕ)
    (x y : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))) :
    dist (blockTwoEquiv n x) (blockTwoEquiv n y) ^ 2 = ∑ i : Fin n, dist (x i) (y i) ^ 2 := by
  rw [dist_blockTwoEquiv, PiLp.dist_sq_eq_of_L2]

/-- Canonical linear isometry equivalence flattening `PiLp 2 (fun l ↦ ℝ^{2 * n l})` into
`EuclideanSpace ℝ (Fin (2 * ∑ l, n l))`. -/
noncomputable def flattenBlockTwoEquiv {ℓ : ℕ} (n : Fin ℓ → ℕ) :
    PiLp 2 (fun l : Fin ℓ ↦ EuclideanSpace ℝ (Fin (2 * n l))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * ∑ l, n l)) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun l : Fin ℓ ↦ fun _ : Fin (2 * n l) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSigmaFinEquiv.trans (finCongr (Finset.mul_sum Finset.univ n 2).symm)))

/-- Definitional expansion of `Papers.arxiv_2105_07689.flattenBlockTwoEquiv`. -/
theorem flattenBlockTwoEquiv_def {ℓ : ℕ} (n : Fin ℓ → ℕ) :
    flattenBlockTwoEquiv n =
      (LinearIsometryEquiv.piLpCurry ℝ 2
        (fun l : Fin ℓ ↦ fun _ : Fin (2 * n l) ↦ ℝ)).symm.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finSigmaFinEquiv.trans (finCongr (Finset.mul_sum Finset.univ n 2).symm))) := by rfl

/-- `flattenBlockTwoEquiv` preserves distances. -/
theorem dist_flattenBlockTwoEquiv {ℓ : ℕ} (n : Fin ℓ → ℕ)
    (x y : PiLp 2 (fun l : Fin ℓ ↦ EuclideanSpace ℝ (Fin (2 * n l)))) :
    dist (flattenBlockTwoEquiv n x) (flattenBlockTwoEquiv n y) = dist x y :=
  (flattenBlockTwoEquiv n).dist_map x y

/-- `flattenBlockTwoEquiv` preserves norms. -/
theorem norm_flattenBlockTwoEquiv {ℓ : ℕ} (n : Fin ℓ → ℕ)
    (x : PiLp 2 (fun l : Fin ℓ ↦ EuclideanSpace ℝ (Fin (2 * n l)))) :
    ‖flattenBlockTwoEquiv n x‖ = ‖x‖ :=
  (flattenBlockTwoEquiv n).norm_map x

/-- Squared distance identity for `Papers.arxiv_2105_07689.flattenBlockTwoEquiv`. -/
theorem dist_sq_flattenBlockTwoEquiv {ℓ : ℕ} (n : Fin ℓ → ℕ)
    (x y : PiLp 2 (fun l : Fin ℓ ↦ EuclideanSpace ℝ (Fin (2 * n l)))) :
    dist (flattenBlockTwoEquiv n x) (flattenBlockTwoEquiv n y) ^ 2 =
      ∑ l : Fin ℓ, dist (x l) (y l) ^ 2 := by
  rw [dist_flattenBlockTwoEquiv, PiLp.dist_sq_eq_of_L2]

/-- Canonical linear isometry equivalence concatenating `WithLp 2 (ℝ^{2n₁} × ℝ^{2n₂})` into
`EuclideanSpace ℝ (Fin (2 * (n₁ + n₂)))`. -/
noncomputable def appendBlockTwoEquiv (n₁ n₂ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin (2 * n₁)) × EuclideanSpace ℝ (Fin (2 * n₂))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * (n₁ + n₂))) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin (2 * n₁) ⊕ Fin (2 * n₂) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 n₁ n₂).symm)))

/-- Definitional expansion of `Papers.arxiv_2105_07689.appendBlockTwoEquiv`. -/
theorem appendBlockTwoEquiv_def (n₁ n₂ : ℕ) :
    appendBlockTwoEquiv n₁ n₂ =
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin (2 * n₁) ⊕ Fin (2 * n₂) ↦ ℝ)).symm.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 n₁ n₂).symm))) := by rfl

/-- `appendBlockTwoEquiv` preserves distances. -/
theorem dist_appendBlockTwoEquiv (n₁ n₂ : ℕ)
    (x y : WithLp 2 (EuclideanSpace ℝ (Fin (2 * n₁)) × EuclideanSpace ℝ (Fin (2 * n₂)))) :
    dist (appendBlockTwoEquiv n₁ n₂ x) (appendBlockTwoEquiv n₁ n₂ y) = dist x y :=
  (appendBlockTwoEquiv n₁ n₂).dist_map x y

/-- `appendBlockTwoEquiv` preserves norms. -/
theorem norm_appendBlockTwoEquiv (n₁ n₂ : ℕ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin (2 * n₁)) × EuclideanSpace ℝ (Fin (2 * n₂)))) :
    ‖appendBlockTwoEquiv n₁ n₂ x‖ = ‖x‖ :=
  (appendBlockTwoEquiv n₁ n₂).norm_map x

/-- Squared distance identity for `Papers.arxiv_2105_07689.appendBlockTwoEquiv`. -/
theorem dist_sq_appendBlockTwoEquiv (n₁ n₂ : ℕ)
    (x y : WithLp 2 (EuclideanSpace ℝ (Fin (2 * n₁)) × EuclideanSpace ℝ (Fin (2 * n₂)))) :
    dist (appendBlockTwoEquiv n₁ n₂ x) (appendBlockTwoEquiv n₁ n₂ y) ^ 2 =
      dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [dist_appendBlockTwoEquiv, WithLp.prod_dist_eq_of_L2,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

private lemma blockTwoEquiv_symm_apply_coord (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n)))
    (i : Fin n) (j : Fin 2) :
    ((blockTwoEquiv n).symm z) i j =
      z ⟨2 * i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩ := by
  rw [blockTwoEquiv_def]
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCurry_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    PiLp.toLp_apply, Sigma.curry, Equiv.piCongrLeft'_apply]
  exact congrArg z (Fin.ext (by simp [Equiv.sigmaEquivProd, finProdFinEquiv]; ring))

private lemma blockTwoEquiv_symm_flattenBlockTwoEquiv {ℓ : ℕ} (n : Fin ℓ → ℕ)
    (x : PiLp 2 (fun l : Fin ℓ ↦ EuclideanSpace ℝ (Fin (2 * n l))))
    (k : Fin (∑ l, n l)) :
    ((blockTwoEquiv (∑ l, n l)).symm (flattenBlockTwoEquiv n x)) k =
      (blockTwoEquiv (n (finSigmaFinEquiv.symm k).1)).symm
        (x (finSigmaFinEquiv.symm k).1) (finSigmaFinEquiv.symm k).2 := by
  ext j
  rw [blockTwoEquiv_symm_apply_coord, blockTwoEquiv_symm_apply_coord, flattenBlockTwoEquiv_def]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]
  have hk : k = finSigmaFinEquiv (finSigmaFinEquiv.symm k) :=
    (finSigmaFinEquiv.apply_symm_apply k).symm
  set p := finSigmaFinEquiv.symm k
  have hkval : (k : ℕ) = (∑ l : Fin p.1.1, n (Fin.castLE p.1.2.le l)) + p.2.1 := by
    conv_lhs => rw [hk, finSigmaFinEquiv_apply]
  let idx : (l : Fin ℓ) × Fin (2 * n l) :=
    ⟨p.1, ⟨2 * p.2.1 + j.1, by have := p.2.isLt; have := j.isLt; omega⟩⟩
  have hidx : (finSigmaFinEquiv.trans (finCongr (Finset.mul_sum Finset.univ n 2).symm)).symm
      ⟨2 * k.1 + j.1, by have := k.isLt; have := j.isLt; omega⟩ = idx := by
    rw [Equiv.symm_apply_eq]
    ext
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, idx]
    rw [hkval, mul_add]
    have hsum2 : (∑ i : Fin p.1.1, 2 * n (Fin.castLE p.1.2.le i)) =
        2 * ∑ i : Fin p.1.1, n (Fin.castLE p.1.2.le i) := by
      rw [← Finset.mul_sum]
    rw [hsum2, add_assoc]
  rw [hidx]
  simp [idx, Sigma.uncurry]

private lemma blockTwoEquiv_symm_appendBlockTwoEquiv_castAdd (n₁ n₂ : ℕ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin (2 * n₁)) × EuclideanSpace ℝ (Fin (2 * n₂))))
    (i : Fin n₁) :
    ((blockTwoEquiv (n₁ + n₂)).symm (appendBlockTwoEquiv n₁ n₂ x)) (Fin.castAdd n₂ i) =
      (blockTwoEquiv n₁).symm x.fst i := by
  ext j
  rw [blockTwoEquiv_symm_apply_coord, blockTwoEquiv_symm_apply_coord, appendBlockTwoEquiv_def]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]
  let idx : Fin (2 * n₁) := ⟨2 * i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩
  have hidx : (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 n₁ n₂).symm)).symm
      ⟨2 * (Fin.castAdd n₂ i).1 + j.1, by have := i.isLt; have := j.isLt; omega⟩ =
      Sum.inl idx := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [idx]
  rw [hidx]
  simp [idx]

private lemma blockTwoEquiv_symm_appendBlockTwoEquiv_natAdd (n₁ n₂ : ℕ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin (2 * n₁)) × EuclideanSpace ℝ (Fin (2 * n₂))))
    (i : Fin n₂) :
    ((blockTwoEquiv (n₁ + n₂)).symm (appendBlockTwoEquiv n₁ n₂ x)) (Fin.natAdd n₁ i) =
      (blockTwoEquiv n₂).symm x.snd i := by
  ext j
  rw [blockTwoEquiv_symm_apply_coord, blockTwoEquiv_symm_apply_coord, appendBlockTwoEquiv_def]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]
  let idx : Fin (2 * n₂) := ⟨2 * i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩
  have hidx : (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 n₁ n₂).symm)).symm
      ⟨2 * (Fin.natAdd n₁ i).1 + j.1, by have := i.isLt; have := j.isLt; omega⟩ =
      Sum.inr idx := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [idx]
    ring
  rw [hidx]
  simp [idx]

/-- The `L²`-embedded Cartesian product `∏ i, T i ⊆ ℝ^{2n}` of planar sets `T i ⊆ ℝ²`. -/
noncomputable def planarProduct {n : ℕ} (T : Fin n → Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin (2 * n))) :=
  (blockTwoEquiv n) ''
    {x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) | ∀ i, x i ∈ T i}

/-- Definitional expansion of `Papers.arxiv_2105_07689.planarProduct`. -/
theorem planarProduct_def {n : ℕ} (T : Fin n → Set (EuclideanSpace ℝ (Fin 2))) :
    planarProduct T =
      (blockTwoEquiv n) ''
        {x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) | ∀ i, x i ∈ T i} := by rfl

/-- Membership criterion for `Papers.arxiv_2105_07689.planarProduct`. -/
@[simp, grind =] theorem mem_planarProduct_iff {n : ℕ}
    {T : Fin n → Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin (2 * n))} :
    x ∈ planarProduct T ↔ ∀ i : Fin n, ((blockTwoEquiv n).symm x) i ∈ T i := by
  rw [planarProduct_def]
  refine ⟨?_, fun hx ↦ ⟨(blockTwoEquiv n).symm x, hx, (blockTwoEquiv n).apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩ i
  simpa using hy i

/-- Membership of `blockTwoEquiv n x` in `planarProduct T`. -/
@[grind =] theorem blockTwoEquiv_mem_planarProduct_iff {n : ℕ}
    {T : Fin n → Set (EuclideanSpace ℝ (Fin 2))}
    {x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))} :
    blockTwoEquiv n x ∈ planarProduct T ↔ ∀ i : Fin n, x i ∈ T i := by
  simp [mem_planarProduct_iff]

/-- Flattening a family of planar products via `flattenBlockTwoEquiv` preserves membership. -/
theorem mem_planarProduct_flattenBlockTwoEquiv_iff {ℓ : ℕ} {n : Fin ℓ → ℕ}
    {S : ∀ l : Fin ℓ, Fin (n l) → Set (EuclideanSpace ℝ (Fin 2))}
    {x : PiLp 2 (fun l : Fin ℓ ↦ EuclideanSpace ℝ (Fin (2 * n l)))} :
    flattenBlockTwoEquiv n x ∈
        planarProduct (fun k : Fin (∑ l, n l) ↦
          S (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) ↔
      ∀ l : Fin ℓ, x l ∈ planarProduct (S l) := by
  simp only [mem_planarProduct_iff, blockTwoEquiv_symm_flattenBlockTwoEquiv]
  refine ⟨fun h l i ↦ ?_, fun h k ↦ h _ _⟩
  have hk := h (finSigmaFinEquiv ⟨l, i⟩)
  rwa [finSigmaFinEquiv.symm_apply_apply] at hk

/-- Appending two planar products via `appendBlockTwoEquiv` preserves membership. -/
theorem mem_planarProduct_appendBlockTwoEquiv_iff {n₁ n₂ : ℕ}
    {S₁ : Fin n₁ → Set (EuclideanSpace ℝ (Fin 2))}
    {S₂ : Fin n₂ → Set (EuclideanSpace ℝ (Fin 2))}
    {x : WithLp 2 (EuclideanSpace ℝ (Fin (2 * n₁)) × EuclideanSpace ℝ (Fin (2 * n₂)))} :
    appendBlockTwoEquiv n₁ n₂ x ∈ planarProduct (Fin.append S₁ S₂) ↔
      x.fst ∈ planarProduct S₁ ∧ x.snd ∈ planarProduct S₂ := by
  simp only [mem_planarProduct_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  · have hi := h (Fin.castAdd n₂ i)
    rwa [Fin.append_left, blockTwoEquiv_symm_appendBlockTwoEquiv_castAdd] at hi
  · have hi := h (Fin.natAdd n₁ i)
    rwa [Fin.append_right, blockTwoEquiv_symm_appendBlockTwoEquiv_natAdd] at hi
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · rw [Fin.append_left, blockTwoEquiv_symm_appendBlockTwoEquiv_castAdd]
      exact h₁ i
    · rw [Fin.append_right, blockTwoEquiv_symm_appendBlockTwoEquiv_natAdd]
      exact h₂ i

/-- Constructing an isometric embedding into `planarProduct T` from coordinatewise maps whose
squared distances sum to the ambient squared distance. -/
theorem embedsInto_planarProduct_of_dist_sq {E : Type*} [PseudoMetricSpace E]
    {X : Set E} {n : ℕ} {T : Fin n → Set (EuclideanSpace ℝ (Fin 2))}
    (f : Fin n → X → EuclideanSpace ℝ (Fin 2))
    (hf_mem : ∀ i (x : X), f i x ∈ T i)
    (hf_dist : ∀ x x' : X,
      ∑ i : Fin n, dist (f i x) (f i x') ^ 2 = dist (x : E) (x' : E) ^ 2) :
    EmbedsInto X (planarProduct T) := by
  refine (embedsInto_iff_exists_map X (planarProduct T)).mpr ?_
  refine ⟨fun x ↦
    ⟨blockTwoEquiv n (WithLp.toLp 2 (fun i ↦ f i x)),
      blockTwoEquiv_mem_planarProduct_iff.mpr fun i ↦ hf_mem i x⟩,
    fun x x' ↦ ?_⟩
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_blockTwoEquiv]
  exact hf_dist x x'

/-- Combining coordinatewise embeddings into flattened planar products. -/
theorem embedsInto_planarProduct_flatten {E : Type*} [PseudoMetricSpace E]
    {X : Set E} {ℓ : ℕ} {n : Fin ℓ → ℕ}
    {S : ∀ l : Fin ℓ, Fin (n l) → Set (EuclideanSpace ℝ (Fin 2))}
    (f : ∀ l : Fin ℓ, X → EuclideanSpace ℝ (Fin (2 * n l)))
    (hf_mem : ∀ l (x : X), f l x ∈ planarProduct (S l))
    (hf_dist : ∀ x x' : X,
      ∑ l : Fin ℓ, dist (f l x) (f l x') ^ 2 = dist (x : E) (x' : E) ^ 2) :
    EmbedsInto X (planarProduct (fun k : Fin (∑ l, n l) ↦
      S (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)) := by
  refine (embedsInto_iff_exists_map X _).mpr ?_
  refine ⟨fun x ↦
    ⟨flattenBlockTwoEquiv n (WithLp.toLp 2 (fun l ↦ f l x)),
      mem_planarProduct_flattenBlockTwoEquiv_iff.mpr fun l ↦ hf_mem l x⟩,
    fun x x' ↦ ?_⟩
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_flattenBlockTwoEquiv]
  exact hf_dist x x'

/-- Combining two embeddings into the appended planar product. -/
theorem embedsInto_planarProduct_append {E : Type*} [PseudoMetricSpace E]
    {X : Set E} {n₁ n₂ : ℕ}
    {S₁ : Fin n₁ → Set (EuclideanSpace ℝ (Fin 2))}
    {S₂ : Fin n₂ → Set (EuclideanSpace ℝ (Fin 2))}
    (f₁ : X → EuclideanSpace ℝ (Fin (2 * n₁)))
    (f₂ : X → EuclideanSpace ℝ (Fin (2 * n₂)))
    (hf₁ : ∀ x : X, f₁ x ∈ planarProduct S₁)
    (hf₂ : ∀ x : X, f₂ x ∈ planarProduct S₂)
    (hf_dist : ∀ x x' : X,
      dist (f₁ x) (f₁ x') ^ 2 + dist (f₂ x) (f₂ x') ^ 2 = dist (x : E) (x' : E) ^ 2) :
    EmbedsInto X (planarProduct (Fin.append S₁ S₂)) := by
  refine (embedsInto_iff_exists_map X _).mpr ?_
  refine ⟨fun x ↦
    ⟨appendBlockTwoEquiv n₁ n₂ (WithLp.toLp 2 (f₁ x, f₂ x)),
      mem_planarProduct_appendBlockTwoEquiv_iff.mpr ⟨hf₁ x, hf₂ x⟩⟩,
    fun x x' ↦ ?_⟩
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_appendBlockTwoEquiv]
  exact hf_dist x x'

private lemma planarProduct_eq_planarProduct_iff_of_nonempty {n : ℕ}
    {S S' : Fin n → Set (EuclideanSpace ℝ (Fin 2))}
    (hne : (planarProduct S).Nonempty) :
    planarProduct S = planarProduct S' → ∀ i, S i = S' i := by
  classical
  intro heq i
  rcases hne with ⟨z₀, hz₀⟩
  have hx₀ : ∀ j, ((blockTwoEquiv n).symm z₀) j ∈ S j := mem_planarProduct_iff.mp hz₀
  have hx₀' : ∀ j, ((blockTwoEquiv n).symm z₀) j ∈ S' j :=
    mem_planarProduct_iff.mp (heq ▸ hz₀)
  ext y
  let x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (Function.update (fun j ↦ ((blockTwoEquiv n).symm z₀) j) i y)
  have h1 : blockTwoEquiv n x ∈ planarProduct S ↔ y ∈ S i := by
    rw [blockTwoEquiv_mem_planarProduct_iff]
    refine ⟨fun h ↦ by simpa [x] using h i, fun hy j ↦ ?_⟩
    by_cases hij : j = i
    · subst hij; simpa [x] using hy
    · simpa [x, hij] using hx₀ j
  have h2 : blockTwoEquiv n x ∈ planarProduct S' ↔ y ∈ S' i := by
    rw [blockTwoEquiv_mem_planarProduct_iff]
    refine ⟨fun h ↦ by simpa [x] using h i, fun hy j ↦ ?_⟩
    by_cases hij : j = i
    · subst hij; simpa [x] using hy
    · simpa [x, hij] using hx₀' j
  rw [← h1, ← h2, heq]

private lemma planarProduct_finite {n : ℕ} {S : Fin n → Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : ∀ i, (S i).Finite) : (planarProduct S).Finite := by
  have hfin_coe : ∀ i, Finite (S i) := fun i ↦ (hfin i).to_subtype
  have heq : planarProduct S =
      Set.range (fun f : (∀ i, S i) ↦ blockTwoEquiv n (WithLp.toLp 2 (fun i ↦ (f i).1))) := by
    ext z
    simp only [mem_planarProduct_iff, Set.mem_range]
    refine ⟨fun hz ↦ ⟨fun i ↦ ⟨((blockTwoEquiv n).symm z) i, hz i⟩, by simp⟩, ?_⟩
    rintro ⟨f, rfl⟩ i
    simp [(f i).2]
  rw [heq]
  exact Set.finite_range _

private lemma planarProduct_nonempty {n : ℕ} {S : Fin n → Set (EuclideanSpace ℝ (Fin 2))}
    (hne : ∀ i, (S i).Nonempty) : (planarProduct S).Nonempty := by
  choose f hf using hne
  exact ⟨blockTwoEquiv n (WithLp.toLp 2 f), blockTwoEquiv_mem_planarProduct_iff.mpr hf⟩

end ProductCoordinates

section PolygonalTori

/-- A set `T ⊆ ℝ^{2n}` is a regular polygonal torus if `1 ≤ n` and `T` is a product of `n`
regular polygons `S i` (each an `IsRegularPolygonSet (m i) (r i)`). -/
def IsRegularPolygonalTorus {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (2 * n)))) : Prop :=
  1 ≤ n ∧
    ∃ (m : Fin n → ℕ) (r : Fin n → ℝ) (S : Fin n → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, IsRegularPolygonSet (m i) (r i) (S i)) ∧ T = planarProduct S

/-- Definitional equality for `Papers.arxiv_2105_07689.IsRegularPolygonalTorus`. -/
theorem isRegularPolygonalTorus_def {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    IsRegularPolygonalTorus T =
      (1 ≤ n ∧
        ∃ (m : Fin n → ℕ) (r : Fin n → ℝ) (S : Fin n → Set (EuclideanSpace ℝ (Fin 2))),
          (∀ i, IsRegularPolygonSet (m i) (r i) (S i)) ∧ T = planarProduct S) := by rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsRegularPolygonalTorus`. -/
@[grind =] theorem isRegularPolygonalTorus_iff {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} :
    IsRegularPolygonalTorus T ↔
      1 ≤ n ∧
        ∃ (m : Fin n → ℕ) (r : Fin n → ℝ) (S : Fin n → Set (EuclideanSpace ℝ (Fin 2))),
          (∀ i, IsRegularPolygonSet (m i) (r i) (S i)) ∧ T = planarProduct S := Iff.rfl

/-- Every regular polygonal torus has ambient factor count `1 ≤ n`. -/
theorem IsRegularPolygonalTorus.one_le {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (h : IsRegularPolygonalTorus T) : 1 ≤ n := h.1

/-- Every regular polygonal torus is finite. -/
theorem IsRegularPolygonalTorus.finite {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (h : IsRegularPolygonalTorus T) : T.Finite := by
  rcases h with ⟨_, _, _, S, hS, rfl⟩
  exact planarProduct_finite fun i ↦ (hS i).finite

/-- Every regular polygonal torus is nonempty. -/
theorem IsRegularPolygonalTorus.nonempty {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (h : IsRegularPolygonalTorus T) : T.Nonempty := by
  rcases h with ⟨_, _, _, S, hS, rfl⟩
  exact planarProduct_nonempty fun i ↦ (hS i).nonempty

/-- A set `T ⊆ ℝ^{2n}` is an `m`-regular polygonal torus if `1 ≤ n`, `2 ≤ m`, and `T` is a
product of regular `m`-gons `S i` of radii `r i > 0`. -/
def IsMRegularPolygonalTorus (m : ℕ) {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    Prop :=
  1 ≤ n ∧ 2 ≤ m ∧
    ∃ (r : Fin n → ℝ) (S : Fin n → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, IsRegularPolygonSet m (r i) (S i)) ∧ T = planarProduct S

/-- Definitional equality for `Papers.arxiv_2105_07689.IsMRegularPolygonalTorus`. -/
theorem isMRegularPolygonalTorus_def (m : ℕ) {n : ℕ}
    (T : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    IsMRegularPolygonalTorus m T =
      (1 ≤ n ∧ 2 ≤ m ∧
        ∃ (r : Fin n → ℝ) (S : Fin n → Set (EuclideanSpace ℝ (Fin 2))),
          (∀ i, IsRegularPolygonSet m (r i) (S i)) ∧ T = planarProduct S) := by rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsMRegularPolygonalTorus`. -/
@[grind =] theorem isMRegularPolygonalTorus_iff {m n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} :
    IsMRegularPolygonalTorus m T ↔
      1 ≤ n ∧ 2 ≤ m ∧
        ∃ (r : Fin n → ℝ) (S : Fin n → Set (EuclideanSpace ℝ (Fin 2))),
          (∀ i, IsRegularPolygonSet m (r i) (S i)) ∧ T = planarProduct S := Iff.rfl

/-- Every `m`-regular polygonal torus has ambient factor count `1 ≤ n`. -/
theorem IsMRegularPolygonalTorus.one_le {m n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (h : IsMRegularPolygonalTorus m T) : 1 ≤ n := h.1

/-- Every `m`-regular polygonal torus satisfies `2 ≤ m`. -/
theorem IsMRegularPolygonalTorus.two_le {m n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (h : IsMRegularPolygonalTorus m T) : 2 ≤ m := h.2.1

/-- Every `m`-regular polygonal torus is a regular polygonal torus. -/
theorem IsMRegularPolygonalTorus.isRegularPolygonalTorus {m n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} (h : IsMRegularPolygonalTorus m T) :
    IsRegularPolygonalTorus T := by
  rcases h with ⟨hn, _, r, S, hS, rfl⟩
  exact ⟨hn, fun _ ↦ m, r, S, hS, rfl⟩

/-- Every `m`-regular polygonal torus is finite. -/
theorem IsMRegularPolygonalTorus.finite {m n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (h : IsMRegularPolygonalTorus m T) : T.Finite :=
  h.isRegularPolygonalTorus.finite

/-- Every `m`-regular polygonal torus is nonempty. -/
theorem IsMRegularPolygonalTorus.nonempty {m n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (h : IsMRegularPolygonalTorus m T) : T.Nonempty :=
  h.isRegularPolygonalTorus.nonempty

/-- Flattening a nonempty family of `m`-regular polygonal tori gives an `m`-regular polygonal
torus. -/
theorem isMRegularPolygonalTorus_flatten {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) {n : Fin ℓ → ℕ}
    {S : ∀ l : Fin ℓ, Fin (n l) → Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ l : Fin ℓ, IsMRegularPolygonalTorus m (planarProduct (S l))) :
    IsMRegularPolygonalTorus m
      (planarProduct (fun k : Fin (∑ l, n l) ↦
        S (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)) := by
  classical
  have hl0 : Fin ℓ := ⟨0, by omega⟩
  have h1 : 1 ≤ ∑ l, n l := by
    have hle : n hl0 ≤ ∑ l, n l :=
      Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hl0)
    exact (hS hl0).one_le.trans hle
  have hm : 2 ≤ m := (hS hl0).two_le
  have hfactor : ∀ l : Fin ℓ,
      ∃ r : Fin (n l) → ℝ, ∀ i : Fin (n l), IsRegularPolygonSet m (r i) (S l i) := by
    intro l
    obtain ⟨_, _, r', S', hS', heq⟩ := isMRegularPolygonalTorus_iff.mp (hS l)
    have hne : (planarProduct (S l)).Nonempty := by
      rw [heq]
      exact planarProduct_nonempty fun i ↦ (hS' i).nonempty
    have hSeq := planarProduct_eq_planarProduct_iff_of_nonempty hne heq
    exact ⟨r', fun i ↦ hSeq i ▸ hS' i⟩
  choose r hr using hfactor
  refine ⟨h1, hm, fun k ↦ r (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2,
    fun k ↦ S (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2, fun k ↦ hr _ _, rfl⟩

/-- Appending two `m`-regular polygonal tori gives an `m`-regular polygonal torus. -/
theorem isMRegularPolygonalTorus_append {m n₁ n₂ : ℕ}
    {S₁ : Fin n₁ → Set (EuclideanSpace ℝ (Fin 2))}
    {S₂ : Fin n₂ → Set (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsMRegularPolygonalTorus m (planarProduct S₁))
    (h₂ : IsMRegularPolygonalTorus m (planarProduct S₂)) :
    IsMRegularPolygonalTorus m (planarProduct (Fin.append S₁ S₂)) := by
  obtain ⟨hn₁, hm, r₁, S₁', hS₁', heq₁⟩ := isMRegularPolygonalTorus_iff.mp h₁
  obtain ⟨hn₂, _, r₂, S₂', hS₂', heq₂⟩ := isMRegularPolygonalTorus_iff.mp h₂
  have hne₁ : (planarProduct S₁).Nonempty := by
    rw [heq₁]; exact planarProduct_nonempty fun i ↦ (hS₁' i).nonempty
  have hne₂ : (planarProduct S₂).Nonempty := by
    rw [heq₂]; exact planarProduct_nonempty fun i ↦ (hS₂' i).nonempty
  have hSeq₁ := planarProduct_eq_planarProduct_iff_of_nonempty hne₁ heq₁
  have hSeq₂ := planarProduct_eq_planarProduct_iff_of_nonempty hne₂ heq₂
  refine ⟨by omega, hm, Fin.append r₁ r₂, Fin.append S₁ S₂, fun k ↦ ?_, rfl⟩
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simpa [Fin.append_left, hSeq₁ i] using hS₁' i
  · simpa [Fin.append_right, hSeq₂ i] using hS₂' i

/-- A set `T ⊆ ℝ^{2n}` is an `(m, r)`-regular polygonal torus if `1 ≤ n`, `2 ≤ m`, `0 < r`, and
`T` is a product of regular `m`-gons of uniform radius `r`. -/
def IsMRRegularPolygonalTorus (m : ℕ) (r : ℝ) {n : ℕ}
    (T : Set (EuclideanSpace ℝ (Fin (2 * n)))) : Prop :=
  1 ≤ n ∧ 2 ≤ m ∧ 0 < r ∧ ∃ S : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
    (∀ i, IsRegularPolygonSet m r (S i)) ∧ T = planarProduct S

/-- Definitional equality for `Papers.arxiv_2105_07689.IsMRRegularPolygonalTorus`. -/
theorem isMRRegularPolygonalTorus_def (m : ℕ) (r : ℝ) {n : ℕ}
    (T : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    IsMRRegularPolygonalTorus m r T =
      (1 ≤ n ∧ 2 ≤ m ∧ 0 < r ∧ ∃ S : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsRegularPolygonSet m r (S i)) ∧ T = planarProduct S) := by rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsMRRegularPolygonalTorus`. -/
@[grind =] theorem isMRRegularPolygonalTorus_iff {m : ℕ} {r : ℝ} {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} :
    IsMRRegularPolygonalTorus m r T ↔
      1 ≤ n ∧ 2 ≤ m ∧ 0 < r ∧ ∃ S : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsRegularPolygonSet m r (S i)) ∧ T = planarProduct S := Iff.rfl

/-- Every `(m, r)`-regular polygonal torus has ambient factor count `1 ≤ n`. -/
theorem IsMRRegularPolygonalTorus.one_le {m : ℕ} {r : ℝ} {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} (h : IsMRRegularPolygonalTorus m r T) :
    1 ≤ n := h.1

/-- Every `(m, r)`-regular polygonal torus satisfies `2 ≤ m`. -/
theorem IsMRRegularPolygonalTorus.two_le {m : ℕ} {r : ℝ} {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} (h : IsMRRegularPolygonalTorus m r T) :
    2 ≤ m := h.2.1

/-- Every `(m, r)`-regular polygonal torus has positive circumradius `0 < r`. -/
theorem IsMRRegularPolygonalTorus.radius_pos {m : ℕ} {r : ℝ} {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} (h : IsMRRegularPolygonalTorus m r T) :
    0 < r := h.2.2.1

/-- Every `(m, r)`-regular polygonal torus is an `m`-regular polygonal torus. -/
theorem IsMRRegularPolygonalTorus.isMRegularPolygonalTorus {m : ℕ} {r : ℝ} {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} (h : IsMRRegularPolygonalTorus m r T) :
    IsMRegularPolygonalTorus m T := by
  rcases h with ⟨hn, hm, _, S, hS, rfl⟩
  exact ⟨hn, hm, fun _ ↦ r, S, hS, rfl⟩

/-- Every `(m, r)`-regular polygonal torus is a regular polygonal torus. -/
theorem IsMRRegularPolygonalTorus.isRegularPolygonalTorus {m : ℕ} {r : ℝ} {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} (h : IsMRRegularPolygonalTorus m r T) :
    IsRegularPolygonalTorus T :=
  h.isMRegularPolygonalTorus.isRegularPolygonalTorus

/-- Every `(m, r)`-regular polygonal torus is finite. -/
theorem IsMRRegularPolygonalTorus.finite {m : ℕ} {r : ℝ} {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} (h : IsMRRegularPolygonalTorus m r T) :
    T.Finite :=
  h.isRegularPolygonalTorus.finite

/-- Every `(m, r)`-regular polygonal torus is nonempty. -/
theorem IsMRRegularPolygonalTorus.nonempty {m : ℕ} {r : ℝ} {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (2 * n)))} (h : IsMRRegularPolygonalTorus m r T) :
    T.Nonempty :=
  h.isRegularPolygonalTorus.nonempty

/-- Canonical `n`-fold `(m, r)`-regular polygonal torus `T_{m,r}^n ⊆ ℝ^{2n}`. -/
noncomputable def modelMRRegularTorus (n m : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin (2 * n))) :=
  planarProduct (fun _ : Fin n ↦ modelRegularPolygon m r)

/-- Definitional expansion of `Papers.arxiv_2105_07689.modelMRRegularTorus`. -/
theorem modelMRRegularTorus_def (n m : ℕ) (r : ℝ) :
    modelMRRegularTorus n m r =
      planarProduct (fun _ : Fin n ↦ modelRegularPolygon m r) := by rfl

/-- Membership criterion for `Papers.arxiv_2105_07689.modelMRRegularTorus`. -/
@[simp, grind =] theorem mem_modelMRRegularTorus_iff {n m : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * n))} :
    x ∈ modelMRRegularTorus n m r ↔
      ∀ i : Fin n, ((blockTwoEquiv n).symm x) i ∈ modelRegularPolygon m r := by
  rw [modelMRRegularTorus_def, mem_planarProduct_iff]

/-- Every `modelMRRegularTorus n m r` with `1 ≤ n`, `2 ≤ m`, and `0 < r` is an `(m, r)`-regular
polygonal torus. -/
theorem isMRRegularPolygonalTorus_modelMRRegularTorus {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {r : ℝ} (hr : 0 < r) : IsMRRegularPolygonalTorus m r (modelMRRegularTorus n m r) :=
  ⟨hn, hm, hr, fun _ ↦ modelRegularPolygon m r,
    fun _ ↦ isRegularPolygonSet_modelRegularPolygon hm hr, modelMRRegularTorus_def n m r⟩

/-- `modelMRRegularTorus n m r` is nonempty whenever `1 ≤ m`. -/
theorem modelMRRegularTorus_nonempty (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    (modelMRRegularTorus n m r).Nonempty := by
  rw [modelMRRegularTorus_def]
  exact planarProduct_nonempty fun _ ↦
    ⟨Polygon.regular m 0 r 0 ⟨0, by omega⟩, Polygon.apply_mem_vertexSet _ _⟩

/-- Any subsingleton set embeds into `modelMRRegularTorus n m r` whenever `1 ≤ m`. -/
theorem embedsInto_modelMRRegularTorus_of_subsingleton {E : Type*} [PseudoMetricSpace E]
    {X : Set E} (hX : X.Subsingleton) {n m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    EmbedsInto X (modelMRRegularTorus n m r) :=
  embedsInto_of_subsingleton hX (modelMRRegularTorus_nonempty n hm r)

end PolygonalTori

/-! ### Section 3: Polygonal Torus Sanity-Check Benchmarks -/

section Benchmarks

/-- Positive benchmark: the `3`-point unit regular simplex embeds isometrically into the
`(2, (2 * √2)⁻¹)`-regular polygonal torus in `ℝ^6`. -/
theorem embedsInto_standardRegularSimplexSet_three_model :
    EmbedsInto (standardRegularSimplexSet 3 1)
      (modelMRRegularTorus 3 2 (2⁻¹ / Real.sqrt 2)) := by
  classical
  let r : ℝ := 2⁻¹ / Real.sqrt 2
  have hr : 0 ≤ r := by positivity
  let p : EuclideanSpace ℝ (Fin 2) := Polygon.regular 2 0 r 0 ⟨0, by omega⟩
  let p' : EuclideanSpace ℝ (Fin 2) := Polygon.regular 2 0 r 0 ⟨1, by omega⟩
  have hp_mem : p ∈ modelRegularPolygon 2 r :=
    mem_modelRegularPolygon_iff.mpr ⟨⟨0, by omega⟩, rfl⟩
  have hp'_mem : p' ∈ modelRegularPolygon 2 r :=
    mem_modelRegularPolygon_iff.mpr ⟨⟨1, by omega⟩, rfl⟩
  have hpp' : dist p p' = 1 / Real.sqrt 2 := by
    change dist (Polygon.regular 2 0 r 0 ⟨0, by omega⟩)
      (Polygon.regular 2 0 r 0 ⟨1, by omega⟩) = 1 / Real.sqrt 2
    rw [dist_regular_zero_one (by decide : 2 ≤ 2) 0 hr 0]
    simp only [Nat.cast_ofNat, r]
    rw [show 2 * (2⁻¹ / Real.sqrt 2) * Real.sin (Real.pi / 2) =
      (1 / Real.sqrt 2) * Real.sin (Real.pi / 2) by ring, Real.sin_pi_div_two, mul_one]
  let idx : standardRegularSimplexSet 3 1 → Fin 3 :=
    fun x ↦ Classical.choose (mem_standardRegularSimplexSet_iff.mp x.2)
  have hidx : ∀ x : standardRegularSimplexSet 3 1,
      standardRegularSimplexVerts 3 1 (idx x) = x.1 :=
    fun x ↦ Classical.choose_spec (mem_standardRegularSimplexSet_iff.mp x.2)
  refine embedsInto_planarProduct_of_dist_sq
    (fun i x ↦ if idx x = i then p else p')
    (fun i x ↦ by split_ifs <;> assumption)
    (fun x x' ↦ ?_)
  by_cases hxx' : x = x'
  · subst hxx'
    simp
  · have hii : idx x ≠ idx x' := fun h ↦ hxx' (Subtype.ext (by rw [← hidx x, ← hidx x', h]))
    have hdist_x : dist (x : EuclideanSpace ℝ (Fin 3)) (x' : EuclideanSpace ℝ (Fin 3)) = 1 := by
      rw [← hidx x, ← hidx x', dist_standardRegularSimplexVerts zero_le_one hii]
    rw [hdist_x, one_pow]
    have hsum : ∑ i : Fin 3, dist (if idx x = i then p else p')
        (if idx x' = i then p else p') ^ 2 =
        dist p p' ^ 2 + dist p' p ^ 2 := by
      have hterm : ∀ i : Fin 3,
          dist (if idx x = i then p else p') (if idx x' = i then p else p') ^ 2 =
            (if i = idx x then dist p p' ^ 2 else 0) +
              (if i = idx x' then dist p' p ^ 2 else 0) := by
        intro i
        by_cases h1i : idx x = i <;> by_cases h2i : idx x' = i
        · exact False.elim (hii (h1i.trans h2i.symm))
        · subst h1i
          simp [h2i, Ne.symm h2i]
        · subst h2i
          simp [h1i, Ne.symm h1i]
        · simp [h1i, h2i, Ne.symm h1i, Ne.symm h2i]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, dist_comm p' p, hpp']
    have hsq : (1 / Real.sqrt 2) ^ 2 = 2⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), one_div]
    linarith

/-- Negative benchmark: a `1`-gon parameter cannot form an `IsRegularPolygonSet`. -/
theorem not_isRegularPolygonSet_one (r : ℝ) (T : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsRegularPolygonSet 1 r T :=
  fun h ↦ by have := h.two_le; omega

/-- Negative benchmark: a `0`-factor product cannot form an `IsRegularPolygonalTorus`. -/
theorem not_isRegularPolygonalTorus_zero (T : Set (EuclideanSpace ℝ (Fin (2 * 0)))) :
    ¬ IsRegularPolygonalTorus T :=
  fun h ↦ by have := h.one_le; omega

end Benchmarks

end Papers.arxiv_2105_07689
