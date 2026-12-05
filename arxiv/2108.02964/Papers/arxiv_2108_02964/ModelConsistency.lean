module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Domenici, Cinzia Bernardeschi, "A
   Logic Theory Pattern for Linearized Control Systems", arXiv:2108.02964 (v1),
   https://arxiv.org/abs/2108.02964, DOI: https://doi.org/10.4204/EPTCS.338.7. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02964.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Model Consistency and Multivariable Differentiability (`arXiv:2108.02964v1`, Sections 4.1–4.2, 5)

General `n`-dimensional and planar model-consistency theorems connecting single-variable coordinate
restrictions, ordinary 1D derivatives, multivariable partial-derivative extensions, and Fréchet
differentiability of scalar generating functions and vector fields from Domenici and Bernardeschi,
*A Logic Theory Pattern for Linearized Control Systems* (`arXiv:2108.02964v1`, EPTCS 338, 2021,
Sections 4.1–4.2 and 5).

## Main declarations

* **Coordinate-restriction, 1D derivative, and extension consistency**:
  `isCoordRestriction_iff_eq_coordSlice`, `isCoordRestriction_unique`,
  `isFirstCoordRestriction_iff_eq_coordSlice`, `isSecondCoordRestriction_iff_eq_coordSlice`,
  `hasDerivAt_coordSlice_of_isCoordRestriction`, `deriv_eq_partialDeriv_of_isCoordRestriction`,
  `partialDeriv_eq_of_isCoordRestriction_and_extension`,
  `partialDeriv_zero_eq_of_firstCoordRestriction`, `partialDeriv_one_eq_of_secondCoordRestriction`,
  `hasDerivAt_coordUpdate`, `hasDerivAt_coordSlice_of_hasFDerivAt`.
* **General `n`-dimensional and planar sufficient conditions for Fréchet differentiability**:
  `hasFDerivAt_of_hasDerivAt_and_continuousAt_other`,
  `differentiableAt_of_partialDeriv_ball_continuousAt`,
  `hasFDerivAt_fin2_of_hasDerivAt_zero_and_continuousAt_one`,
  `differentiableAt_fin2_of_hasDerivAt_zero_and_continuousAt_one`,
  `hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero`,
  `differentiableAt_fin2_of_hasDerivAt_one_and_continuousAt_zero`,
  `differentiableAt_fin2_of_partialDeriv_ball_continuousAt`,
  `hasFDerivAt_fin2_of_hasDerivAt_and_continuousAt`.
* **Sharpness counterexample**: `separateCoordCross`,
  `exists_partialDeriv_at_origin_not_differentiableAt`.
* **Vector-field Jacobian Fréchet-derivative bridge**: `hasFDerivAt_of_hasFDerivAt_components`,
  `hasFDerivAt_vect2_of_hasFDerivAt`.

## Source correspondence

- `f-ide2021pp.tex`:
  - Section 4 (``, lines 180–188): Jacobian matrix and differentials of generating
    functions.
  - Section 4.1 (``, lines 213–218): textbook partial derivative via coordinate slices.
  - Section 4.2 (``, lines 292–347): 3-step PVS restriction/derivative/extension pattern
    and elementary calculus sufficient condition for multivariable differentiability.
  - Section 5 (``, lines 442–457): general `n`-dimensional model-consistency and
    differentiability procedure.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_02964

open Asymptotics Filter Matrix Metric Set Topology

/-! ### 1. Coordinate-Restriction, 1D Derivative, and Extension Consistency -/

/-- A function `φ : ℝ → ℝ` satisfies `IsCoordRestriction φ f i p` if and only if it is equal to the
canonical coordinate slice `coordSlice f p i` (Section 4.2, ``, lines 303–315). -/
theorem isCoordRestriction_iff_eq_coordSlice {n : ℕ} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} {p : EuclideanSpace ℝ (Fin n)} :
    IsCoordRestriction φ f i p ↔ φ = coordSlice f p i := by
  rw [isCoordRestriction_iff, funext_iff]
  simp only [coordSlice_apply]

/-- Uniqueness of single-variable coordinate restrictions along coordinate `i` through `p`. -/
theorem isCoordRestriction_unique {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} {p : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsCoordRestriction φ₁ f i p) (h₂ : IsCoordRestriction φ₂ f i p) :
    φ₁ = φ₂ := by
  rw [isCoordRestriction_iff_eq_coordSlice.mp h₁, isCoordRestriction_iff_eq_coordSlice.mp h₂]

/-- Planar first-coordinate restriction `IsFirstCoordRestriction φ f p` (`xrestricts?`) holds if and
only if `φ = coordSlice f p 0` (Section 4.2, ``, line 313). -/
theorem isFirstCoordRestriction_iff_eq_coordSlice {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    IsFirstCoordRestriction φ f p ↔ φ = coordSlice f p 0 := by
  rw [isFirstCoordRestriction_iff_isCoordRestriction, isCoordRestriction_iff_eq_coordSlice]

/-- Planar second-coordinate restriction `IsSecondCoordRestriction φ f p` (`yrestricts?`) holds if
and only if `φ = coordSlice f p 1` (Section 4.2, ``, line 314). -/
theorem isSecondCoordRestriction_iff_eq_coordSlice {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    IsSecondCoordRestriction φ f p ↔ φ = coordSlice f p 1 := by
  rw [isSecondCoordRestriction_iff_isCoordRestriction, isCoordRestriction_iff_eq_coordSlice]

/-- If `φ` restricts `f` along coordinate `i` through `p` and has 1D derivative `d` at `p i`, then
`coordSlice f p i` has 1D derivative `d` at `p i` and `partialDeriv f i p = d`. -/
theorem hasDerivAt_coordSlice_of_isCoordRestriction {n : ℕ} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} {p : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hφ : IsCoordRestriction φ f i p) (hd : HasDerivAt φ d (p i)) :
    HasDerivAt (coordSlice f p i) d (p i) ∧ partialDeriv f i p = d := by
  have h_eq : φ = coordSlice f p i := isCoordRestriction_iff_eq_coordSlice.mp hφ
  subst h_eq
  exact ⟨hd, by rw [partialDeriv_apply]; exact hd.deriv⟩

/-- If `φ` restricts `f` along coordinate `i` through `p` and `dφ` agrees with `deriv φ` on `ℝ`,
then evaluating `dφ` at `p i` yields `partialDeriv f i p` (Section 4.2, ``, lines
292–301). -/
theorem deriv_eq_partialDeriv_of_isCoordRestriction {n : ℕ} {φ dφ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} {p : EuclideanSpace ℝ (Fin n)}
    (hφ : IsCoordRestriction φ f i p) (hdφ : ∀ t : ℝ, deriv φ t = dφ t) :
    dφ (p i) = partialDeriv f i p := by
  have h_eq : φ = coordSlice f p i := isCoordRestriction_iff_eq_coordSlice.mp hφ
  rw [partialDeriv_def, ← h_eq, hdφ (p i)]

/-- General `n`-dimensional 3-step PVS model-consistency pattern (Section 4.2, ``, lines
299–328, and Section 5, ``, lines 445–451): if `φ` restricts `f` along coordinate `i` at
`p`, `dφ` is the 1D derivative of `φ` on `ℝ`, and `dφ` restricts `df` along coordinate `i` at `p`,
then `df p = partialDeriv f i p`. -/
theorem partialDeriv_eq_of_isCoordRestriction_and_extension {n : ℕ} {φ dφ : ℝ → ℝ}
    {f df : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} {p : EuclideanSpace ℝ (Fin n)}
    (hφ : IsCoordRestriction φ f i p) (hdφ : ∀ t : ℝ, deriv φ t = dφ t)
    (hdf : IsCoordRestriction dφ df i p) :
    df p = partialDeriv f i p := by
  have h1 : dφ (p i) = df p := by
    have h := (isCoordRestriction_iff.mp hdf) (p i)
    rwa [coordUpdate_self] at h
  rw [← h1]
  exact deriv_eq_partialDeriv_of_isCoordRestriction hφ hdφ

/-- Planar first-coordinate specialization (`xrestricts?`) of the 3-step consistency pattern
(Section 4.2, ``, lines 313–328). -/
theorem partialDeriv_zero_eq_of_firstCoordRestriction {φ dφ : ℝ → ℝ}
    {f df : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : IsFirstCoordRestriction φ f p) (hdφ : ∀ x : ℝ, deriv φ x = dφ x)
    (hdf : IsFirstCoordRestriction dφ df p) :
    df p = partialDeriv f 0 p :=
  partialDeriv_eq_of_isCoordRestriction_and_extension
    (isFirstCoordRestriction_iff_isCoordRestriction.mp hφ) hdφ
    (isFirstCoordRestriction_iff_isCoordRestriction.mp hdf)

/-- Planar second-coordinate specialization (`yrestricts?`) of the 3-step consistency pattern
(Section 4.2, ``, lines 314–328). -/
theorem partialDeriv_one_eq_of_secondCoordRestriction {φ dφ : ℝ → ℝ}
    {f df : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSecondCoordRestriction φ f p) (hdφ : ∀ y : ℝ, deriv φ y = dφ y)
    (hdf : IsSecondCoordRestriction dφ df p) :
    df p = partialDeriv f 1 p :=
  partialDeriv_eq_of_isCoordRestriction_and_extension
    (isSecondCoordRestriction_iff_isCoordRestriction.mp hφ) hdφ
    (isSecondCoordRestriction_iff_isCoordRestriction.mp hdf)

private theorem coordUpdate_eq_add_smul_single {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) :
    coordUpdate p i t = coordUpdate p i 0 + t • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The coordinate-update curve `t ↦ coordUpdate p i t` has 1D derivative
`EuclideanSpace.single i 1` at every `t : ℝ`. -/
theorem hasDerivAt_coordUpdate {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    HasDerivAt (coordUpdate p i) (EuclideanSpace.single i (1 : ℝ)) t := by
  have h_eq : coordUpdate p i =
      fun s : ℝ ↦ coordUpdate p i 0 + s • EuclideanSpace.single i (1 : ℝ) := by
    ext s j
    rw [coordUpdate_eq_add_smul_single]
  rw [h_eq]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
    (coordUpdate p i 0)

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` has Fréchet derivative `L` at `p`, then its
single-variable restriction `coordSlice f p i` along coordinate `i` is differentiable at `p i` with
derivative `L (EuclideanSpace.single i 1)` and matching `partialDeriv f i p`. -/
theorem hasDerivAt_coordSlice_of_hasFDerivAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf : HasFDerivAt f L p) (i : Fin n) :
    HasDerivAt (coordSlice f p i) (L (EuclideanSpace.single i (1 : ℝ))) (p i) ∧
      partialDeriv f i p = L (EuclideanSpace.single i (1 : ℝ)) := by
  have h_upd : HasDerivAt (coordUpdate p i) (EuclideanSpace.single i (1 : ℝ)) (p i) :=
    hasDerivAt_coordUpdate p i (p i)
  have hf' : HasFDerivAt f L (coordUpdate p i (p i)) := by rwa [coordUpdate_self]
  have h_comp : HasDerivAt (coordSlice f p i) (L (EuclideanSpace.single i (1 : ℝ))) (p i) := by
    rw [coordSlice_def]
    exact hf'.comp_hasDerivAt (p i) h_upd
  exact ⟨h_comp, by rw [partialDeriv_apply]; exact h_comp.deriv⟩

/-! ### 2. General `n`-Dimensional & Planar Sufficient Conditions for Differentiability -/

private theorem abs_sub_apply_le_norm {n : ℕ} (q p₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |q i - p₀ i| ≤ ‖q - p₀‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q - p₀) i

private theorem abs_sub_le_of_mem_Icc_min_max {a b t : ℝ}
    (ht : t ∈ Icc (min a b) (max a b)) : |t - a| ≤ |b - a| := by
  rcases ht with ⟨ht1, ht2⟩
  rw [abs_le]
  have hab1 : b - a ≤ |b - a| := le_abs_self (b - a)
  have hab2 : -(b - a) ≤ |b - a| := neg_le_abs (b - a)
  rcases min_cases a b with ⟨h_eq, h_le⟩ | ⟨h_eq, h_le⟩
  · have hmax_eq : max a b = b := max_eq_right h_le; constructor <;> linarith
  · have hmax_eq : max a b = a := max_eq_left (le_of_lt h_le); constructor <;> linarith

private theorem norm_le_of_coord_abs_le {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i : Fin n, |u i| ≤ |v i|) : ‖u‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |u i| ≤ |v i| := h i
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hi 2

private theorem norm_vect2_le_add_abs (x y : ℝ) : ‖vect2 x y‖ ≤ |x| + |y| := by
  have h_eq : vect2 x y =
      x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [h_eq]
  refine (norm_add_le _ _).trans ?_
  have h0 : ‖x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = |x| := by
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
  have h1 : ‖y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = |y| := by
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
  linarith

/-- **General `n`-dimensional elementary calculus sufficient condition for multivariable
differentiability** (Section 4.2, ``, lines 333–336, and Section 5, ``,
lines 448–451): if `f : EuclideanSpace ℝ (Fin n) → ℝ` has a partial derivative `a` with respect to
coordinate `i₀` at `p₀`, and every other partial derivative `df j` (`j ≠ i₀`) exists in a ball
`Metric.ball p₀ r` (`0 < r`) and is continuous at `p₀`, then `f` has Fréchet derivative
`gradCLM (Function.update (fun j ↦ df j p₀) i₀ a)` at `p₀`. -/
theorem hasFDerivAt_of_hasDerivAt_and_continuousAt_other {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {df : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n} {a r : ℝ} (hr : 0 < r)
    (hi₀ : HasDerivAt (coordSlice f p₀ i₀) a (p₀ i₀))
    (h_ball : ∀ j : Fin n, j ≠ i₀ →
      ∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q j) (df j q) (q j))
    (h_cont : ∀ j : Fin n, j ≠ i₀ → ContinuousAt (df j) p₀) :
    HasFDerivAt f (gradCLM (Function.update (fun j ↦ df j p₀) i₀ a)) p₀ := by
  classical
  let gvec : Fin n → ℝ := Function.update (fun j ↦ df j p₀) i₀ a
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  let ε : ℝ := c / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hi₀_o : ∀ᶠ x in 𝓝 (p₀ i₀),
      ‖coordSlice f p₀ i₀ x - coordSlice f p₀ i₀ (p₀ i₀) - a * (x - p₀ i₀)‖ ≤
        ε * ‖x - p₀ i₀‖ := by
    filter_upwards [isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hi₀) hε_pos] with x hx
    simpa [smul_eq_mul, mul_comm a] using hx
  rcases Metric.eventually_nhds_iff.mp hi₀_o with ⟨δ₀, hδ₀_pos, hδ₀⟩
  have hδ_ex : ∀ j : Fin n, ∃ δ > 0, j ≠ i₀ → ∀ w ∈ Metric.ball p₀ δ, ‖df j w - df j p₀‖ ≤ ε := by
    intro j
    by_cases hj : j = i₀
    · exact ⟨1, zero_lt_one, fun hne ↦ (hne hj).elim⟩
    · rcases Metric.continuousAt_iff.mp (h_cont j hj) ε hε_pos with ⟨δ, hδ, h⟩
      exact ⟨δ, hδ, fun _ w hw ↦ by
        rw [← dist_eq_norm]
        exact (h (Metric.mem_ball.mp hw)).le⟩
  choose δf hδf_pos hδf_bd using hδ_ex
  let S : Finset ℝ := insert δ₀ (insert r (Finset.univ.image δf))
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := S.min' hS_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hδ₀_pos
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hr
      · rcases Finset.mem_image.mp hx2 with ⟨j, -, rfl⟩
        exact hδf_pos j
  have hδ_le0 : δ ≤ δ₀ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδ_ler : δ ≤ r :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hδ_lef : ∀ j : Fin n, δ ≤ δf j := fun j ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun q hq ↦ ?_⟩
  have hq_norm : ‖q - p₀‖ < δ := by simpa [dist_eq_norm] using hq
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    WithLp.toLp 2 fun j : Fin n ↦ if (j : ℕ) < k ∨ j = i₀ then q j else p₀ j
  have hw0 : w 0 = coordUpdate p₀ i₀ (q i₀) := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [w]
    · simp [w, hj]
  have hwn : w n = q := by
    ext j
    simp [w, j.isLt]
  have h_step0 : ‖f (w 0) - f p₀ - a * (q i₀ - p₀ i₀)‖ ≤ ε * ‖q - p₀‖ := by
    have hq_i₀ : dist (q i₀) (p₀ i₀) < δ₀ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_sub_apply_le_norm q p₀ i₀) (lt_of_lt_of_le hq_norm hδ_le0)
    have hx := hδ₀ hq_i₀
    rw [coordSlice_apply, coordSlice_self, ← hw0] at hx
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ hε_pos.le)
    simpa [Real.norm_eq_abs] using abs_sub_apply_le_norm q p₀ i₀
  let term : Fin n → ℝ := fun k ↦
    if k = i₀ then 0 else f (w (k.1 + 1)) - f (w k.1) - df k p₀ * (q k - p₀ k)
  have h_step : ∀ k : Fin n, ‖term k‖ ≤ ε * ‖q - p₀‖ := by
    intro k
    by_cases hk : k = i₀
    · simp only [term, hk, ↓reduceIte, norm_zero]
      exact mul_nonneg hε_pos.le (norm_nonneg _)
    · simp only [term, hk, ↓reduceIte]
      have hwk1 : w (k.1 + 1) = coordUpdate (w k.1) k (q k) := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [w]
        · have hiff : (j ≤ k ∨ j = i₀) ↔ (j < k ∨ j = i₀) := by
            simp [le_iff_lt_or_eq, hj]
          simp [w, hj, hiff]
      have hwk_k : w k.1 k = p₀ k := by simp [w, hk]
      let s : Set ℝ := Icc (min (p₀ k) (q k)) (max (p₀ k) (q k))
      let g : ℝ → ℝ := fun t ↦ f (coordUpdate (w k.1) k t) - df k p₀ * t
      have hg_deriv : ∀ t ∈ s,
          HasDerivWithinAt g (df k (coordUpdate (w k.1) k t) - df k p₀) s t ∧
            ‖df k (coordUpdate (w k.1) k t) - df k p₀‖ ≤ ε := by
        intro t ht
        let u : EuclideanSpace ℝ (Fin n) := coordUpdate (w k.1) k t
        have hu_norm : ‖u - p₀‖ ≤ ‖q - p₀‖ := by
          refine norm_le_of_coord_abs_le fun j ↦ ?_
          change |u j - p₀ j| ≤ |q j - p₀ j|
          by_cases hjk : j = k
          · subst hjk
            simp only [u, coordUpdate_apply_self]
            exact abs_sub_le_of_mem_Icc_min_max ht
          · simp only [u, coordUpdate_apply_ne _ _ _ _ hjk]
            change |w k.1 j - p₀ j| ≤ |q j - p₀ j|
            dsimp only [w]
            split_ifs
            · exact le_rfl
            · rw [sub_self, abs_zero]
              exact abs_nonneg _
        have hu_r : u ∈ Metric.ball p₀ r := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_le_of_lt hu_norm (lt_of_lt_of_le hq_norm hδ_ler)
        have hu_δ : u ∈ Metric.ball p₀ (δf k) := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_le_of_lt hu_norm (lt_of_lt_of_le hq_norm (hδ_lef k))
        have h_slice_u : coordSlice f u k = fun t' ↦ f (coordUpdate (w k.1) k t') := by
          ext t'
          rw [coordSlice_apply]
          simp [u]
        have h_deriv_u : HasDerivAt (fun t' ↦ f (coordUpdate (w k.1) k t')) (df k u) t := by
          have h1 := h_ball k hk u hu_r
          rwa [h_slice_u, show u k = t by simp [u]] at h1
        have h_lin : HasDerivAt (fun t' ↦ df k p₀ * t') (df k p₀) t := by
          simpa using (hasDerivAt_id t).const_mul (df k p₀)
        exact ⟨(h_deriv_u.sub h_lin).hasDerivWithinAt, hδf_bd k hk u hu_δ⟩
      have h_mvt : ‖g (q k) - g (p₀ k)‖ ≤ ε * ‖q k - p₀ k‖ :=
        (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht ↦ (hg_deriv t ht).1) (fun t ht ↦ (hg_deriv t ht).2)
          ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      have hg_diff : g (q k) - g (p₀ k) =
          f (w (k.1 + 1)) - f (w k.1) - df k p₀ * (q k - p₀ k) := by
        dsimp only [g]
        rw [← hwk1, ← hwk_k, coordUpdate_self]
        ring
      rw [← hg_diff]
      refine h_mvt.trans (mul_le_mul_of_nonneg_left ?_ hε_pos.le)
      simpa [Real.norm_eq_abs] using abs_sub_apply_le_norm q p₀ k
  have h_tele : ∑ k : Fin n, (f (w (k.1 + 1)) - f (w k.1)) = f q - f (w 0) := by
    rw [← hwn, Fin.sum_univ_eq_sum_range (fun k ↦ f (w (k + 1)) - f (w k)) n,
      Finset.sum_range_sub (fun k ↦ f (w k)) n]
  have h_wk_eq : f (w (i₀.1 + 1)) - f (w i₀.1) = 0 := by
    have heq : w (i₀.1 + 1) = w i₀.1 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [w]
      · have hiff : (j ≤ i₀ ∨ j = i₀) ↔ (j < i₀ ∨ j = i₀) := by
          simp [le_iff_lt_or_eq, hj]
        simp [w, hiff]
    rw [heq, sub_self]
  have h_sum_term :
      f q - f p₀ - (gradCLM gvec) (q - p₀) =
        (f (w 0) - f p₀ - a * (q i₀ - p₀ i₀)) + ∑ k : Fin n, term k := by
    have h_grad : (gradCLM gvec) (q - p₀) =
        a * (q i₀ - p₀ i₀) +
          ∑ k : Fin n, if k = i₀ then 0 else df k p₀ * (q k - p₀ k) := by
      rw [gradCLM_apply]
      have hsplit : ∑ k : Fin n, gvec k * (q - p₀) k =
          gvec i₀ * (q - p₀) i₀ +
            ∑ k ∈ Finset.univ.erase i₀, gvec k * (q - p₀) k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      rw [hsplit]
      have h_i0 : gvec i₀ * (q - p₀) i₀ = a * (q i₀ - p₀ i₀) := by
        simp [gvec]
      have h_rest : ∑ k ∈ Finset.univ.erase i₀, gvec k * (q - p₀) k =
          ∑ k : Fin n, if k = i₀ then 0 else df k p₀ * (q k - p₀ k) := by
        rw [← Finset.sum_filter_ne_zero]
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte, zero_add]
        rw [Finset.sum_filter_ne_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
        simp [gvec, hkne]
      rw [h_i0, h_rest]
    have h_term_sum : ∑ k : Fin n, term k =
        (f q - f (w 0)) - ∑ k : Fin n, if k = i₀ then 0 else df k p₀ * (q k - p₀ k) := by
      have h1 : ∑ k : Fin n, term k =
          (∑ k : Fin n, if k = i₀ then 0 else (f (w (k.1 + 1)) - f (w k.1))) -
            (∑ k : Fin n, if k = i₀ then 0 else df k p₀ * (q k - p₀ k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i₀ <;> simp [term, hk]
      have h2 : (∑ k : Fin n, if k = i₀ then 0 else (f (w (k.1 + 1)) - f (w k.1))) =
          ∑ k : Fin n, (f (w (k.1 + 1)) - f (w k.1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i₀
        · subst hk; simp [h_wk_eq]
        · simp [hk]
      rw [h1, h2, h_tele]
    rw [h_grad, h_term_sum]
    ring
  rw [h_sum_term]
  have h_sum_bd : ‖∑ k : Fin n, term k‖ ≤ (n : ℝ) * (ε * ‖q - p₀‖) := by
    calc
      ‖∑ k : Fin n, term k‖ ≤ ∑ k : Fin n, ‖term k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, (ε * ‖q - p₀‖) := Finset.sum_le_sum fun k _ ↦ h_step k
      _ = (n : ℝ) * (ε * ‖q - p₀‖) := by simp
  have h_tot : ‖f (w 0) - f p₀ - a * (q i₀ - p₀ i₀)‖ + ‖∑ k : Fin n, term k‖ ≤
      ((n : ℝ) + 1) * (ε * ‖q - p₀‖) := by
    linarith
  have h_eps : ((n : ℝ) + 1) * (ε * ‖q - p₀‖) = c * ‖q - p₀‖ := by
    dsimp only [ε]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  exact (norm_add_le _ _).trans (h_tot.trans_eq h_eps)

/-- General `n`-dimensional differentiability corollary of
`hasFDerivAt_of_hasDerivAt_and_continuousAt_other` (Section 4.2, ``, lines 333–336,
and Section 5, ``, lines 448–451). -/
theorem differentiableAt_of_partialDeriv_ball_continuousAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {df : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n} {a r : ℝ} (hr : 0 < r)
    (hi₀ : HasDerivAt (coordSlice f p₀ i₀) a (p₀ i₀))
    (h_ball : ∀ j : Fin n, j ≠ i₀ →
      ∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q j) (df j q) (q j))
    (h_cont : ∀ j : Fin n, j ≠ i₀ → ContinuousAt (df j) p₀) :
    DifferentiableAt ℝ f p₀ :=
  (hasFDerivAt_of_hasDerivAt_and_continuousAt_other hr hi₀ h_ball h_cont).differentiableAt

/-- Elementary calculus sufficient condition for multivariable differentiability (Case 1, Section
4.2, ``, lines 333–347): if `f : EuclideanSpace ℝ (Fin 2) → ℝ` has a partial derivative
`a` with respect to coordinate `0` at `p₀`, and its partial derivative `df₁` with respect to
coordinate `1` exists on `Metric.ball p₀ r` (`0 < r`) and is continuous at `p₀`, then `f` has
Fréchet derivative `planarGradCLM a (df₁ p₀)` at `p₀`. -/
theorem hasFDerivAt_fin2_of_hasDerivAt_zero_and_continuousAt_one
    {f df₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {a r : ℝ}
    (hr : 0 < r) (h0 : HasDerivAt (coordSlice f p₀ 0) a (p₀ 0))
    (h1_ball : ∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q 1) (df₁ q) (q 1))
    (h1_cont : ContinuousAt df₁ p₀) :
    HasFDerivAt f (planarGradCLM a (df₁ p₀)) p₀ := by
  have h := hasFDerivAt_of_hasDerivAt_and_continuousAt_other (df := fun _ ↦ df₁) (i₀ := 0) hr h0
    (fun j hj ↦ by
      fin_cases j
      · exact (hj rfl).elim
      · exact h1_ball)
    (fun j hj ↦ by
      fin_cases j
      · exact (hj rfl).elim
      · exact h1_cont)
  have hL : gradCLM (Function.update (fun _ : Fin 2 ↦ df₁ p₀) 0 a) = planarGradCLM a (df₁ p₀) := by
    ext v
    rw [gradCLM_apply, planarGradCLM_apply, Fin.sum_univ_two]
    simp
  rwa [hL] at h

/-- Differentiability corollary of `hasFDerivAt_fin2_of_hasDerivAt_zero_and_continuousAt_one`. -/
theorem differentiableAt_fin2_of_hasDerivAt_zero_and_continuousAt_one
    {f df₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {a r : ℝ}
    (hr : 0 < r) (h0 : HasDerivAt (coordSlice f p₀ 0) a (p₀ 0))
    (h1_ball : ∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q 1) (df₁ q) (q 1))
    (h1_cont : ContinuousAt df₁ p₀) : DifferentiableAt ℝ f p₀ :=
  (hasFDerivAt_fin2_of_hasDerivAt_zero_and_continuousAt_one hr h0 h1_ball h1_cont).differentiableAt

/-- Elementary calculus sufficient condition for multivariable differentiability (Case 2, Section
4.2, ``, lines 333–347): if `f : EuclideanSpace ℝ (Fin 2) → ℝ` has a partial derivative
`b` with respect to coordinate `1` at `p₀`, and its partial derivative `df₀` with respect to
coordinate `0` exists on `Metric.ball p₀ r` (`0 < r`) and is continuous at `p₀` (matching
`exist_pd1P1?` and `continuous_pdx1P1?` in lines 341–346), then `f` has Fréchet derivative
`planarGradCLM (df₀ p₀) b` at `p₀`. -/
theorem hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero
    {f df₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {b r : ℝ}
    (hr : 0 < r) (h1 : HasDerivAt (coordSlice f p₀ 1) b (p₀ 1))
    (h0_ball : ∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q 0) (df₀ q) (q 0))
    (h0_cont : ContinuousAt df₀ p₀) :
    HasFDerivAt f (planarGradCLM (df₀ p₀) b) p₀ := by
  have h := hasFDerivAt_of_hasDerivAt_and_continuousAt_other (df := fun _ ↦ df₀) (i₀ := 1) hr h1
    (fun j hj ↦ by
      fin_cases j
      · exact h0_ball
      · exact (hj rfl).elim)
    (fun j hj ↦ by
      fin_cases j
      · exact h0_cont
      · exact (hj rfl).elim)
  have hL : gradCLM (Function.update (fun _ : Fin 2 ↦ df₀ p₀) 1 b) = planarGradCLM (df₀ p₀) b := by
    ext v
    rw [gradCLM_apply, planarGradCLM_apply, Fin.sum_univ_two]
    simp
  rwa [hL] at h

/-- Differentiability corollary of `hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero`. -/
theorem differentiableAt_fin2_of_hasDerivAt_one_and_continuousAt_zero
    {f df₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {b r : ℝ}
    (hr : 0 < r) (h1 : HasDerivAt (coordSlice f p₀ 1) b (p₀ 1))
    (h0_ball : ∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q 0) (df₀ q) (q 0))
    (h0_cont : ContinuousAt df₀ p₀) : DifferentiableAt ℝ f p₀ :=
  (hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero hr h1 h0_ball h0_cont).differentiableAt

/-- Symmetric elementary calculus sufficient condition for planar multivariable differentiability
(Section 4.2, ``, lines 333–336): if `f` has one partial derivative at `p₀` and the
other partial derivative exists in a ball around `p₀` and is continuous at `p₀`, then `f` is
differentiable at `p₀`. -/
theorem differentiableAt_fin2_of_partialDeriv_ball_continuousAt
    {f df : EuclideanSpace ℝ (Fin 2) → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {d r : ℝ} (hr : 0 < r)
    (h : (HasDerivAt (coordSlice f p₀ 0) d (p₀ 0) ∧
            (∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q 1) (df q) (q 1)) ∧
            ContinuousAt df p₀) ∨
         (HasDerivAt (coordSlice f p₀ 1) d (p₀ 1) ∧
            (∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q 0) (df q) (q 0)) ∧
            ContinuousAt df p₀)) : DifferentiableAt ℝ f p₀ := by
  rcases h with ⟨h0, h1_ball, h1_cont⟩ | ⟨h1, h0_ball, h0_cont⟩
  · exact differentiableAt_fin2_of_hasDerivAt_zero_and_continuousAt_one hr h0 h1_ball h1_cont
  · exact differentiableAt_fin2_of_hasDerivAt_one_and_continuousAt_zero hr h1 h0_ball h0_cont

/-- If both partial derivatives of `f : EuclideanSpace ℝ (Fin 2) → ℝ` exist in a ball around `p₀`
and at least one of them is continuous at `p₀`, then `f` has Fréchet derivative
`planarGradCLM (df₀ p₀) (df₁ p₀)` at `p₀`. -/
theorem hasFDerivAt_fin2_of_hasDerivAt_and_continuousAt
    {f df₀ df₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (h0_ball : ∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q 0) (df₀ q) (q 0))
    (h1_ball : ∀ q ∈ Metric.ball p₀ r, HasDerivAt (coordSlice f q 1) (df₁ q) (q 1))
    (h_cont : ContinuousAt df₀ p₀ ∨ ContinuousAt df₁ p₀) :
    HasFDerivAt f (planarGradCLM (df₀ p₀) (df₁ p₀)) p₀ := by
  rcases h_cont with h0_cont | h1_cont
  · exact hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero
      hr (h1_ball p₀ (Metric.mem_ball_self hr)) h0_ball h0_cont
  · exact hasFDerivAt_fin2_of_hasDerivAt_zero_and_continuousAt_one
      hr (h0_ball p₀ (Metric.mem_ball_self hr)) h1_ball h1_cont

/-! ### 3. Sharpness Counterexample for Multivariable Differentiability -/

/-- Sharpness counterexample function on `EuclideanSpace ℝ (Fin 2)` vanishing on both coordinate
axes and equal to `1` off the axes: both single-variable coordinate slices through `0` vanish
identically, yet the function is not continuous (and hence not Fréchet differentiable) at `0`. -/
def separateCoordCross (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p 0 = 0 ∨ p 1 = 0 then 0 else 1

theorem separateCoordCross_def (p : EuclideanSpace ℝ (Fin 2)) :
    separateCoordCross p = (if p 0 = 0 ∨ p 1 = 0 then 0 else 1) := by rfl

@[simp, grind =]
theorem separateCoordCross_zero : separateCoordCross 0 = 0 := by simp [separateCoordCross]

@[simp, grind =]
theorem coordSlice_separateCoordCross_zero :
    coordSlice separateCoordCross 0 0 = fun _ : ℝ ↦ 0 := by
  ext x
  rw [coordSlice_zero_fin2]
  simp [separateCoordCross]

@[simp, grind =]
theorem coordSlice_separateCoordCross_one :
    coordSlice separateCoordCross 0 1 = fun _ : ℝ ↦ 0 := by
  ext y
  rw [coordSlice_one_fin2]
  simp [separateCoordCross]

/-- Both single-variable coordinate restrictions of `separateCoordCross` through the origin are
differentiable at `0` with derivative `0`, yet `separateCoordCross` is neither continuous nor
Fréchet differentiable at `0` (demonstrating the necessity of neighborhood existence and continuity
of the remaining partial derivative in Section 4.2, ``, lines 333–336). -/
theorem exists_partialDeriv_at_origin_not_differentiableAt :
    HasDerivAt (coordSlice separateCoordCross 0 0) 0 ((0 : EuclideanSpace ℝ (Fin 2)) 0) ∧
      HasDerivAt (coordSlice separateCoordCross 0 1) 0 ((0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      partialDeriv separateCoordCross 0 0 = 0 ∧ partialDeriv separateCoordCross 1 0 = 0 ∧
      ¬ ContinuousAt separateCoordCross 0 ∧ ¬ DifferentiableAt ℝ separateCoordCross 0 := by
  have h0 : HasDerivAt (coordSlice separateCoordCross 0 0) 0 ((0 : EuclideanSpace ℝ (Fin 2)) 0) :=
    by rw [coordSlice_separateCoordCross_zero]; exact hasDerivAt_const _ (0 : ℝ)
  have h1 : HasDerivAt (coordSlice separateCoordCross 0 1) 0 ((0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    by rw [coordSlice_separateCoordCross_one]; exact hasDerivAt_const _ (0 : ℝ)
  have h_not_cont : ¬ ContinuousAt separateCoordCross 0 := by
    intro hcont
    rcases Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num) with ⟨δ, hδ_pos, hδ⟩
    let q : EuclideanSpace ℝ (Fin 2) := vect2 (δ / 3) (δ / 3)
    have hq_dist : dist q 0 < δ := by
      rw [dist_zero_right]
      have h_le : ‖q‖ ≤ |δ / 3| + |δ / 3| := norm_vect2_le_add_abs (δ / 3) (δ / 3)
      rw [abs_of_pos (by linarith)] at h_le
      linarith
    have hq_val : separateCoordCross q = 1 := by
      have hne : δ / 3 ≠ 0 := by linarith
      simp [q, separateCoordCross, hne]
    have h_lt := hδ hq_dist
    rw [hq_val, separateCoordCross_zero, Real.dist_eq] at h_lt
    norm_num at h_lt
  exact ⟨h0, h1, by rw [partialDeriv_apply]; exact h0.deriv,
    by rw [partialDeriv_apply]; exact h1.deriv,
    h_not_cont, fun hdiff ↦ h_not_cont hdiff.continuousAt⟩

/-! ### 4. General `n`-Dimensional & Planar Vector-Field Jacobian Fréchet-Derivative Bridge -/

/-- **General `n`-dimensional vector-field Jacobian Fréchet-derivative bridge** (Section 4,
``, lines 180–188, and Section 5, ``, lines 456–457): if each component
`fun q ↦ F q i` of `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` has Fréchet derivative
`gradCLM (J i)` at `p₀`, then `F` has Fréchet derivative `matrixCLM J` at `p₀` and its Jacobian
matrix `jacobianMatrix F p₀` equals `J`. -/
theorem hasFDerivAt_of_hasFDerivAt_components {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p₀ : EuclideanSpace ℝ (Fin n)} {J : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i : Fin n, HasFDerivAt (fun q ↦ F q i) (gradCLM (J i)) p₀) :
    HasFDerivAt F (matrixCLM J) p₀ ∧ jacobianMatrix F p₀ = J := by
  have h_fderiv : HasFDerivAt F (matrixCLM J) p₀ := by
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro c hc
    by_cases hn : n = 0
    · subst hn
      filter_upwards with q
      have hzero : F q - F p₀ - matrixCLM J (q - p₀) = 0 := by ext i; exact Fin.elim0 i
      rw [hzero, norm_zero]
      exact mul_nonneg hc.le (norm_nonneg _)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      let ε : ℝ := c / (n : ℝ)
      have hε_pos : 0 < ε := div_pos hc hn_pos
      have h_ev : ∀ i : Fin n, ∀ᶠ q in 𝓝 p₀,
          ‖F q i - F p₀ i - gradCLM (J i) (q - p₀)‖ ≤ ε * ‖q - p₀‖ := fun i ↦
        isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hF i)) hε_pos
      filter_upwards [Filter.eventually_all.mpr h_ev] with q hq
      have h_norm : ‖F q - F p₀ - matrixCLM J (q - p₀)‖ ≤
          ∑ i : Fin n, ‖F q i - F p₀ i - gradCLM (J i) (q - p₀)‖ := by
        have h_decomp : F q - F p₀ - matrixCLM J (q - p₀) =
            ∑ i : Fin n, (F q i - F p₀ i - gradCLM (J i) (q - p₀)) •
              EuclideanSpace.single i (1 : ℝ) := by
          ext j
          simp [matrixCLM_apply, gradCLM_apply, ← Finset.sum_sub_distrib, mul_sub, Pi.single_apply]
        rw [h_decomp]
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
      have h_sum : ∑ i : Fin n, ‖F q i - F p₀ i - gradCLM (J i) (q - p₀)‖ ≤
          ∑ _i : Fin n, (ε * ‖q - p₀‖) :=
        Finset.sum_le_sum fun i _ ↦ hq i
      have h_eq : ∑ _i : Fin n, (ε * ‖q - p₀‖) = c * ‖q - p₀‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]
        field_simp [hn_pos.ne']
      exact h_norm.trans (h_sum.trans_eq h_eq)
  have hJ : jacobianMatrix F p₀ = J := by
    ext i j
    rw [jacobianMatrix_apply]
    have h := (hasDerivAt_coordSlice_of_hasFDerivAt (hF i) j).2
    rw [h, gradCLM_apply]
    simp
  exact ⟨h_fderiv, hJ⟩

/-- If the two scalar generating functions `f₁, f₂ : EuclideanSpace ℝ (Fin 2) → ℝ` have Fréchet
derivatives `planarGradCLM a₁₁ a₁₂` and `planarGradCLM a₂₁ a₂₂` at `p₀`, then the planar vector
field `F := fun p ↦ vect2 (f₁ p) (f₂ p)` has Fréchet derivative
`planarMatrixCLM !![a₁₁, a₁₂; a₂₁, a₂₂]` at `p₀`, and its Jacobian matrix `jacobianMatrix F p₀`
equals `!![a₁₁, a₁₂; a₂₁, a₂₂]` (Section 4, ``, lines 180–188, and Section 5,
``, lines 456–457). -/
theorem hasFDerivAt_vect2_of_hasFDerivAt {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hf₁ : HasFDerivAt f₁ (planarGradCLM a₁₁ a₁₂) p₀)
    (hf₂ : HasFDerivAt f₂ (planarGradCLM a₂₁ a₂₂) p₀) :
    HasFDerivAt (fun p ↦ vect2 (f₁ p) (f₂ p)) (planarMatrixCLM !![a₁₁, a₁₂; a₂₁, a₂₂]) p₀ ∧
      jacobianMatrix (fun p ↦ vect2 (f₁ p) (f₂ p)) p₀ = !![a₁₁, a₁₂; a₂₁, a₂₂] := by
  rw [planarMatrixCLM_def]
  refine hasFDerivAt_of_hasFDerivAt_components
    (F := fun p ↦ vect2 (f₁ p) (f₂ p)) (J := !![a₁₁, a₁₂; a₂₁, a₂₂]) fun i ↦ ?_
  fin_cases i
  · have h_eq : gradCLM (!![a₁₁, a₁₂; a₂₁, a₂₂] (0 : Fin 2)) = planarGradCLM a₁₁ a₁₂ := by
      ext v
      rw [gradCLM_apply, planarGradCLM_apply, Fin.sum_univ_two]
      rfl
    simpa [h_eq] using hf₁
  · have h_eq : gradCLM (!![a₁₁, a₁₂; a₂₁, a₂₂] (1 : Fin 2)) = planarGradCLM a₂₁ a₂₂ := by
      ext v
      rw [gradCLM_apply, planarGradCLM_apply, Fin.sum_univ_two]
      rfl
    simpa [h_eq] using hf₂

end Papers.arxiv_2108_02964

end
