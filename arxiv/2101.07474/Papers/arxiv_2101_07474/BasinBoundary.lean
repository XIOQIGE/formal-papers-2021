module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Song Yang, Weisheng Huang, "Indices of
   equilibrium points of linear control systems with saturated state feedback", arXiv:2101.07474
   (v1), https://arxiv.org/abs/2101.07474. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07474.BasinProperties
public import Papers.arxiv_2101_07474.Equilibria

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Attraction Basin Boundary and Equilibrium Placement (Section 4)

This module proves Proposition 4.1 (`ms.tex:237-239`) of Yang--Huang (`arXiv:2101.07474v1`),
combining the equilibrium classification of Theorem 3.1 (`Equilibria.lean`) with the attraction
basin invariance, symmetry, and spherical-boundary fixed-point argument (`BasinProperties.lean`),
and certifies concrete non-vacuity witnesses in dimensions `n = 1, 2, 3` (including the explicit
three-dimensional example `(5)` from `ms.tex:245-287`).

## Main declarations

- `Papers.«arxiv-2101.07474».no_equilibrium_on_frontier_attractionBasin_of_even`: in even
  dimension, no equilibrium point lies on the boundary `∂D` of the attraction basin of the origin.
- `Papers.«arxiv-2101.07474».nonzero_equilibria_mem_frontier_attractionBasin_of_odd`: in odd
  dimension, if `∂D` is homeomorphic to `S^{n-1}(1)`, then every nonzero equilibrium lies on `∂D`.
- `Papers.«arxiv-2101.07474».proposition_4_1`: combined statement of Proposition 4.1
  (`ms.tex:237-239`).
- `Papers.«arxiv-2101.07474».example_equilibria_eq`,
  `Papers.«arxiv-2101.07474».example_ncard_equilibria`: exact three equilibria of the Section 4
  example `(5)` (`ms.tex:246-260`).
- `Papers.«arxiv-2101.07474».example2D_equilibria_and_frontier`: two-dimensional even-dimension
  witness.
- `Papers.«arxiv-2101.07474».example1DA`, `Papers.«arxiv-2101.07474».attractionBasin_example1D_eq`,
  `Papers.«arxiv-2101.07474».nonempty_homeomorph_frontier_example1D`: one-dimensional odd witness
  explicitly inhabiting the spherical-boundary hypothesis of Proposition 4.1.
-/

public section

noncomputable section

open Filter Matrix Metric Polynomial Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2101_07474

/-! ### Proposition 4.1 (`ms.tex:237-239`) -/

section Proposition41

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b k : EuclideanSpace ℝ (Fin n)} {M : ℝ}

/-- **Proposition 4.1 (even dimension)** (`ms.tex:237-239`): when `n` is even, `A` is anti-stable,
`A + b k^T` is Hurwitz stable, and `M > 0`, no equilibrium point lies on the boundary `∂D` of the
attraction basin of the origin. -/
theorem no_equilibrium_on_frontier_attractionBasin_of_even
    (heven : Even n) (hA : IsAntiStable A)
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    ∀ x ∈ frontier (attractionBasin A b k hM.le), singleInputField A b k M x ≠ 0 := by
  intro x hx hfx
  have hx0 : x = 0 := by
    have hmem : x ∈ ({y | singleInputField A b k M y = 0} : Set (EuclideanSpace ℝ (Fin n))) := hfx
    rw [equilibria_singleInputField_eq_singleton_of_even heven hA hK hM] at hmem
    exact hmem
  exact zero_notMem_frontier_attractionBasin A b k hM.le hM hK (hx0 ▸ hx)

/-- **Proposition 4.1 (odd dimension)** (`ms.tex:237-239`): when `n` is odd, `A` is anti-stable,
`A + b k^T` is Hurwitz stable, `M > 0`, and the boundary `∂D` of the attraction basin of the origin
is homeomorphic to the unit sphere `S^{n-1}(1)`, every equilibrium point other than the origin lies
on `∂D`. -/
theorem nonzero_equilibria_mem_frontier_attractionBasin_of_odd
    (hodd : Odd n) (hA : IsAntiStable A)
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M)
    (hsphere : Nonempty (frontier (attractionBasin A b k hM.le) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ∀ x, singleInputField A b k M x = 0 → x ≠ 0 →
      x ∈ frontier (attractionBasin A b k hM.le) := by
  obtain ⟨e⟩ := hsphere
  obtain ⟨x₀, hx₀_fr, hx₀_eq⟩ :=
    exists_equilibrium_on_frontier_attractionBasin_of_odd hodd A b k hM.le e
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦
    zero_notMem_frontier_attractionBasin A b k hM.le hM hK (h0 ▸ hx₀_fr)
  have hE := equilibria_singleInputField_eq_three_of_odd hodd hA hK hM
  set v := M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b
  have hneg_v : (-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b = -v := by
    simp [v]
  have hx₀_cases : x₀ = -v ∨ x₀ = v := by
    have hmem : x₀ ∈ ({y | singleInputField A b k M y = 0} : Set (EuclideanSpace ℝ (Fin n))) :=
      hx₀_eq
    rw [hE, hneg_v] at hmem
    rcases hmem with h | h | h
    · exact absurd h hx₀_ne
    · exact Or.inl h
    · exact Or.inr h
  have hv_and_neg : (-v) ∈ frontier (attractionBasin A b k hM.le) ∧
      v ∈ frontier (attractionBasin A b k hM.le) := by
    rcases hx₀_cases with h | h
    · have hneg_mem : (-v) ∈ frontier (attractionBasin A b k hM.le) := h ▸ hx₀_fr
      exact ⟨hneg_mem, (neg_mem_frontier_attractionBasin_iff A b k hM.le v).mp hneg_mem⟩
    · have hv_mem : v ∈ frontier (attractionBasin A b k hM.le) := h ▸ hx₀_fr
      exact ⟨(neg_mem_frontier_attractionBasin_iff A b k hM.le v).mpr hv_mem, hv_mem⟩
  intro x hx_eq hx_ne
  have hmem : x ∈ ({y | singleInputField A b k M y = 0} : Set (EuclideanSpace ℝ (Fin n))) := hx_eq
  rw [hE, hneg_v] at hmem
  rcases hmem with h | h | h
  · exact absurd h hx_ne
  · exact h ▸ hv_and_neg.1
  · exact h ▸ hv_and_neg.2

/-- **Proposition 4.1** (`ms.tex:237-239`): for the stabilized single-input saturated feedback
system `(4)` with anti-stable `A`, stabilizing gain `k`, and `M > 0`, if the boundary `∂D` of the
attraction basin of the origin is homeomorphic to `S^{n-1}(1)`, then:
- when `n` is odd, every equilibrium point other than the origin lies on `∂D`;
- when `n` is even, no equilibrium point lies on `∂D`. -/
theorem proposition_4_1
    (hA : IsAntiStable A) (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M)
    (hsphere : Nonempty (frontier (attractionBasin A b k hM.le) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    (Odd n → ∀ x, singleInputField A b k M x = 0 → x ≠ 0 →
      x ∈ frontier (attractionBasin A b k hM.le)) ∧
    (Even n → ∀ x ∈ frontier (attractionBasin A b k hM.le),
      singleInputField A b k M x ≠ 0) :=
  ⟨fun hodd ↦ nonzero_equilibria_mem_frontier_attractionBasin_of_odd hodd hA hK hM hsphere,
   fun heven ↦ no_equilibrium_on_frontier_attractionBasin_of_even heven hA hK hM⟩

end Proposition41

/-! ### Concrete Applications: Section 4 Example `(5)`, 2D Witness, and 1D Witness -/

section ConcreteApplications

private lemma exampleA_mulVec_eq :
    Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA (WithLp.toLp 2 ![7 / 10, -1 / 10, 1]) = exampleB := by
  ext i
  fin_cases i <;>
    simp [exampleA_def, exampleB_def] <;>
    norm_num

private lemma exampleA_inv_mul_exampleB :
    Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA⁻¹ exampleB =
      WithLp.toLp 2 ![7 / 10, -1 / 10, 1] := by
  have hdet : exampleA.det ≠ 0 := det_ne_zero_of_isAntiStable isAntiStable_exampleA
  rw [← exampleA_mulVec_eq]
  have hsymm := (exampleA.toEuclideanCLE hdet).symm_apply_apply
    (WithLp.toLp 2 ![7 / 10, -1 / 10, 1])
  rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply] at hsymm
  simpa only [Matrix.toEuclideanCLM_apply] using hsymm

/-- Exact equilibrium set of the Section 4 three-dimensional example `(5)` with saturation bound
`M = 1`: `{0, (-7/10, 1/10, -1), (7/10, -1/10, 1)}`. -/
theorem example_equilibria_eq :
    {x | singleInputField exampleA exampleB exampleK 1 x = 0} =
      {0, WithLp.toLp 2 ![-7 / 10, 1 / 10, -1], WithLp.toLp 2 ![7 / 10, -1 / 10, 1]} := by
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  rw [equilibria_singleInputField_eq_three_of_odd hodd isAntiStable_exampleA
    isHurwitzStable_exampleClosedLoop zero_lt_one, exampleA_inv_mul_exampleB]
  have hpos : (1 : ℝ) • WithLp.toLp 2 (![7 / 10, -1 / 10, 1] : Fin 3 → ℝ) =
      WithLp.toLp 2 ![7 / 10, -1 / 10, 1] := one_smul _ _
  have hneg : (-1 : ℝ) • WithLp.toLp 2 (![7 / 10, -1 / 10, 1] : Fin 3 → ℝ) =
      WithLp.toLp 2 ![-7 / 10, 1 / 10, -1] := by
    ext i
    fin_cases i <;> simp <;> norm_num
  rw [hpos, hneg]

/-- The Section 4 three-dimensional example `(5)` with `M = 1` has exactly three equilibria. -/
theorem example_ncard_equilibria :
    {x | singleInputField exampleA exampleB exampleK 1 x = 0}.ncard = 3 :=
  ncard_equilibria_singleInputField_of_odd ⟨1, rfl⟩ isAntiStable_exampleA
    isHurwitzStable_exampleClosedLoop zero_lt_one

/-- The attraction basin of the origin for the Section 4 example `(5)` is open and bounded. -/
theorem example_attractionBasin_isOpen_and_isBounded :
    IsOpen (attractionBasin exampleA exampleB exampleK zero_le_one) ∧
      Bornology.IsBounded (attractionBasin exampleA exampleB exampleK zero_le_one) :=
  ⟨isOpen_attractionBasin exampleA exampleB exampleK zero_le_one zero_lt_one
      isHurwitzStable_exampleClosedLoop,
   isBounded_attractionBasin exampleA exampleB exampleK zero_le_one isAntiStable_exampleA⟩

/-- Two-dimensional even-dimension witness: the origin is the unique equilibrium and no equilibrium
lies on the boundary of the attraction basin. -/
theorem example2D_equilibria_and_frontier :
    {x | singleInputField example2DA example2DB example2DK 1 x = 0} = {0} ∧
      ∀ x ∈ frontier (attractionBasin example2DA example2DB example2DK zero_le_one),
        singleInputField example2DA example2DB example2DK 1 x ≠ 0 :=
  ⟨equilibria_singleInputField_eq_singleton_of_even ⟨1, rfl⟩ isAntiStable_example2DA
      isHurwitzStable_example2DClosedLoop zero_lt_one,
   no_equilibrium_on_frontier_attractionBasin_of_even ⟨1, rfl⟩ isAntiStable_example2DA
      isHurwitzStable_example2DClosedLoop zero_lt_one⟩

/-! #### Explicit 1D odd-dimension witness inhabiting Proposition 4.1 -/

/-- One-dimensional anti-stable open-loop matrix `A = [1]`. -/
def example1DA : Matrix (Fin 1) (Fin 1) ℝ := !![1]

theorem example1DA_def : example1DA = !![1] := by rfl

/-- One-dimensional input vector `b = [1]`. -/
def example1DB : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

theorem example1DB_def : example1DB = WithLp.toLp 2 ![1] := by rfl

/-- One-dimensional stabilizing feedback gain `k = [-2]`. -/
def example1DK : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]

theorem example1DK_def : example1DK = WithLp.toLp 2 ![-2] := by rfl

theorem isAntiStable_example1DA : IsAntiStable example1DA := by
  rw [isAntiStable_iff]
  intro z hz
  have hcp : example1DA.charpoly = X - C 1 := by
    rw [example1DA_def, Matrix.charpoly, Matrix.det_fin_one]
    simp [Matrix.charmatrix]
  rw [hcp, map_sub, aeval_X, C_1, map_one] at hz
  have : z = 1 := sub_eq_zero.mp hz
  rw [this]; norm_num

theorem isHurwitzStable_example1DClosedLoop :
    (closedLoopMatrix example1DA example1DB example1DK).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have hcl : closedLoopMatrix example1DA example1DB example1DK = !![-1] := by
    ext i j
    fin_cases i; fin_cases j
    simp [closedLoopMatrix_def, example1DA_def, example1DB_def, example1DK_def]
    norm_num
  have hcp : (closedLoopMatrix example1DA example1DB example1DK).charpoly = X + C 1 := by
    rw [hcl, Matrix.charpoly, Matrix.det_fin_one]
    simp [Matrix.charmatrix]
  rw [hcp, map_add, aeval_X, C_1, map_one] at hz
  have : z = -1 := by linear_combination hz
  rw [this]; norm_num

private lemma example1D_field_apply (x : EuclideanSpace ℝ (Fin 1)) :
    singleInputField example1DA example1DB example1DK 1 x 0 =
      x 0 - sat 1 (2 * x 0) := by
  have hinner : ⟪example1DK, x⟫ = -(2 * x 0) := by
    simp [example1DK_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    ring
  simp only [singleInputField_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toEuclideanCLM_apply_apply, example1DA_def, example1DB_def, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, one_mul, hinner, sat_neg,
    mul_one, ← sub_eq_add_neg]

private lemma example1D_field_eq_zero_at_one :
    singleInputField example1DA example1DB example1DK 1 (WithLp.toLp 2 ![1]) = 0 := by
  ext i
  fin_cases i
  change singleInputField example1DA example1DB example1DK 1 (WithLp.toLp 2 ![1]) 0 = 0
  rw [example1D_field_apply]
  have hsat : sat 1 2 = 1 := sat_of_ge zero_le_one (by norm_num)
  simp [hsat]

private lemma example1D_field_neg_of_Ioo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    s - sat 1 (2 * s) < 0 := by
  rcases le_total (2 * s) 1 with h | h
  · rw [sat_of_abs_le (by rw [abs_of_pos (by linarith)]; exact h)]
    linarith
  · rw [sat_of_ge zero_le_one h]
    linarith

private lemma example1D_flow_stays_Ioo {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 < x 0) (hx1 : x 0 < 1) (t : ℝ) :
    0 < saturatedFlow example1DA example1DB example1DK zero_le_one t x 0 ∧
      saturatedFlow example1DA example1DB example1DK zero_le_one t x 0 < 1 := by
  let γ : ℝ → ℝ := fun s ↦ saturatedFlow example1DA example1DB example1DK zero_le_one s x 0
  have hcont : Continuous γ :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      ((continuous_saturatedFlow example1DA example1DB example1DK zero_le_one).comp
        (continuous_id.prodMk continuous_const))
  have hne0 : ∀ s, γ s ≠ 0 := by
    intro s hs
    have hvec : saturatedFlow example1DA example1DB example1DK zero_le_one s x = 0 := by
      ext i; fin_cases i; exact hs
    have hback := saturatedFlow_add example1DA example1DB example1DK zero_le_one s (-s) x
    rw [add_neg_cancel, saturatedFlow_zero, hvec,
      saturatedFlow_eq_self_of_field_eq_zero _ _ _ _ (singleInputField_zero _ _ _ _)] at hback
    have : x 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hback
    linarith
  have hne1 : ∀ s, γ s ≠ 1 := by
    intro s hs
    have hvec : saturatedFlow example1DA example1DB example1DK zero_le_one s x =
        WithLp.toLp 2 ![1] := by
      ext i; fin_cases i; exact hs
    have hback := saturatedFlow_add example1DA example1DB example1DK zero_le_one s (-s) x
    rw [add_neg_cancel, saturatedFlow_zero, hvec,
      saturatedFlow_eq_self_of_field_eq_zero _ _ _ _ example1D_field_eq_zero_at_one] at hback
    have : x 0 = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hback
    linarith
  have hγ0 : γ 0 = x 0 := by simp [γ]
  have hconn : IsPreconnected (Set.range γ) := by
    simpa [Set.image_univ] using isPreconnected_univ.image γ hcont.continuousOn
  have hpos : 0 < γ t := by
    by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc (γ t) (γ 0) := ⟨hle, by linarith⟩
    obtain ⟨s, hs⟩ := hconn.Icc_subset ⟨t, rfl⟩ ⟨0, rfl⟩ h0_mem
    exact hne0 s hs
  have hlt1 : γ t < 1 := by
    by_contra hge
    push Not at hge
    have h1_mem : (1 : ℝ) ∈ Set.Icc (γ 0) (γ t) := ⟨by linarith, hge⟩
    obtain ⟨s, hs⟩ := hconn.Icc_subset ⟨0, rfl⟩ ⟨t, rfl⟩ h1_mem
    exact hne1 s hs
  exact ⟨hpos, hlt1⟩

private lemma example1D_flow_stays_gt_one {x : EuclideanSpace ℝ (Fin 1)}
    (hx1 : 1 < x 0) (t : ℝ) :
    1 < saturatedFlow example1DA example1DB example1DK zero_le_one t x 0 := by
  let γ : ℝ → ℝ := fun s ↦ saturatedFlow example1DA example1DB example1DK zero_le_one s x 0
  have hcont : Continuous γ :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      ((continuous_saturatedFlow example1DA example1DB example1DK zero_le_one).comp
        (continuous_id.prodMk continuous_const))
  have hne1 : ∀ s, γ s ≠ 1 := by
    intro s hs
    have hvec : saturatedFlow example1DA example1DB example1DK zero_le_one s x =
        WithLp.toLp 2 ![1] := by
      ext i; fin_cases i; exact hs
    have hback := saturatedFlow_add example1DA example1DB example1DK zero_le_one s (-s) x
    rw [add_neg_cancel, saturatedFlow_zero, hvec,
      saturatedFlow_eq_self_of_field_eq_zero _ _ _ _ example1D_field_eq_zero_at_one] at hback
    have : x 0 = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hback
    linarith
  have hγ0 : γ 0 = x 0 := by simp [γ]
  have hconn : IsPreconnected (Set.range γ) := by
    simpa [Set.image_univ] using isPreconnected_univ.image γ hcont.continuousOn
  by_contra hle
  push Not at hle
  have h1_mem : (1 : ℝ) ∈ Set.Icc (γ t) (γ 0) := ⟨hle, by linarith⟩
  obtain ⟨s, hs⟩ := hconn.Icc_subset ⟨t, rfl⟩ ⟨0, rfl⟩ h1_mem
  exact hne1 s hs

private lemma example1D_mem_attractionBasin_of_Ioo {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 < x 0) (hx1 : x 0 < 1) :
    x ∈ attractionBasin example1DA example1DB example1DK zero_le_one := by
  let γ : ℝ → ℝ := fun s ↦ saturatedFlow example1DA example1DB example1DK zero_le_one s x 0
  have hderiv : ∀ t, HasDerivAt γ (γ t - sat 1 (2 * γ t)) t := fun t ↦ by
    have hd := (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_saturatedFlow example1DA example1DB example1DK zero_le_one x t)
    change HasDerivAt γ (singleInputField example1DA example1DB example1DK 1
      (saturatedFlow example1DA example1DB example1DK zero_le_one t x) 0) t at hd
    rwa [example1D_field_apply] at hd
  have hanti : Antitone γ := by
    refine antitone_of_deriv_nonpos (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv]
    have hIoo := example1D_flow_stays_Ioo hx0 hx1 t
    exact (example1D_field_neg_of_Ioo hIoo.1 hIoo.2).le
  have hbdd : BddBelow (Set.range γ) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (example1D_flow_stays_Ioo hx0 hx1 t).1.le⟩
  set L := sInf (Set.range γ)
  have htend : Tendsto γ atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := le_csInf ⟨γ 0, 0, rfl⟩ (by
    rintro _ ⟨t, rfl⟩; exact (example1D_flow_stays_Ioo hx0 hx1 t).1.le)
  have hL_lt_one : L < 1 := (csInf_le hbdd ⟨0, rfl⟩).trans_lt (by simpa [γ] using hx1)
  have hL_zero : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
    have hfL_neg : L - sat 1 (2 * L) < 0 := example1D_field_neg_of_Ioo hL_pos hL_lt_one
    have hcont_f : Continuous (fun s : ℝ ↦ s - sat 1 (2 * s)) :=
      continuous_id.sub
        ((lipschitzWith_sat zero_le_one).continuous.comp (continuous_const.mul continuous_id))
    have htend_f : Tendsto (fun t ↦ γ t - sat 1 (2 * γ t)) atTop (𝓝 (L - sat 1 (2 * L))) :=
      (hcont_f.tendsto L).comp htend
    have hdiff_tend : Tendsto (fun t ↦ γ (t + 1) - γ t) atTop (𝓝 0) := by
      simpa using (htend.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub htend
    have hev_neg : ∀ᶠ t in atTop, γ t - sat 1 (2 * γ t) < (L - sat 1 (2 * L)) / 2 :=
      htend_f.eventually (gt_mem_nhds (by linarith))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev_neg
    have hev_small : ∀ᶠ t in atTop, (L - sat 1 (2 * L)) / 2 < γ (t + 1) - γ t :=
      hdiff_tend.eventually (lt_mem_nhds (by linarith))
    obtain ⟨T', hT'⟩ := Filter.eventually_atTop.mp hev_small
    let t₀ := max T T'
    have hmvt := exists_hasDerivAt_eq_slope γ (fun s ↦ γ s - sat 1 (2 * γ s))
      (by linarith : t₀ < t₀ + 1)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hderiv s)
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hslope' : γ (t₀ + 1) - γ t₀ = γ c - sat 1 (2 * γ c) := by
      have hden : (t₀ + 1) - t₀ = 1 := by ring
      rw [hden, div_one] at hslope
      exact hslope.symm
    have hc_ge : T ≤ c := (le_max_left T T').trans hc.1.le
    have h1 := hT c hc_ge
    have h2 := hT' t₀ (le_max_right T T')
    linarith
  rw [mem_attractionBasin_iff, Metric.tendsto_nhds]
  intro ε hε
  rw [hL_zero, Metric.tendsto_nhds] at htend
  filter_upwards [htend ε hε] with t ht
  rw [dist_zero_right, EuclideanSpace.norm_eq]
  simpa [γ, Real.dist_eq, Real.sqrt_sq_eq_abs] using ht

/-- Exact attraction basin of the 1D witness `ẋ = x - sat_1(2x)`: the open unit ball `B(0, 1)`. -/
theorem attractionBasin_example1D_eq :
    attractionBasin example1DA example1DB example1DK zero_le_one =
      ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  ext x
  rw [mem_ball_zero_iff]
  have hnorm_eq : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [hnorm_eq]
  constructor
  · intro hx
    by_contra hge
    push Not at hge
    have hge_case : 1 ≤ x 0 ∨ 1 ≤ (-x) 0 := by
      rcases le_abs.mp hge with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa using h)
    have hnot : ∀ y : EuclideanSpace ℝ (Fin 1), 1 ≤ y 0 →
        y ∉ attractionBasin example1DA example1DB example1DK zero_le_one := by
      intro y hy hy_mem
      rcases eq_or_lt_of_le hy with hEq | hlt
      · have hy1 : y = WithLp.toLp 2 ![1] := by ext i; fin_cases i; exact hEq.symm
        rw [hy1, mem_attractionBasin_iff] at hy_mem
        have hconst : ∀ t, saturatedFlow example1DA example1DB example1DK zero_le_one t
            (WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![1] := fun t ↦
          saturatedFlow_eq_self_of_field_eq_zero _ _ _ _ example1D_field_eq_zero_at_one t
        simp only [hconst] at hy_mem
        have h01 : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) = 0 :=
          tendsto_nhds_unique tendsto_const_nhds hy_mem
        have : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h01
        norm_num at this
      · rw [mem_attractionBasin_iff] at hy_mem
        have hcoord : Tendsto (fun t ↦
            saturatedFlow example1DA example1DB example1DK zero_le_one t y 0) atTop (𝓝 0) := by
          have ht := ((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto 0).comp hy_mem
          rw [map_zero] at ht
          exact ht
        have hev := hcoord.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
        obtain ⟨t, ht⟩ := hev.exists
        have hgt := example1D_flow_stays_gt_one hlt t
        linarith
    rcases hge_case with h | h
    · exact hnot x h hx
    · exact hnot (-x) h ((neg_mem_attractionBasin_iff _ _ _ _ x).mpr hx)
  · intro hlt
    rcases lt_trichotomy (x 0) 0 with hxneg | hx0 | hxpos
    · have hpos : 0 < (-x) 0 := by simpa using hxneg
      have hlt1 : (-x) 0 < 1 := by
        have := (abs_lt.mp hlt).1
        simpa using (neg_lt.mp this)
      exact (neg_mem_attractionBasin_iff _ _ _ _ x).mp
        (example1D_mem_attractionBasin_of_Ioo hpos hlt1)
    · have hx_zero : x = 0 := by ext i; fin_cases i; exact hx0
      rw [hx_zero]
      exact saturatedFlow_zero_mem _ _ _ _
    · exact example1D_mem_attractionBasin_of_Ioo hxpos (abs_lt.mp hlt).2

/-- The 1D odd-dimension witness explicitly inhabits all hypotheses of Proposition 4.1, including
`frontier (attractionBasin ...) ≃ₜ S^0(1)`. -/
theorem nonempty_homeomorph_frontier_example1D :
    Nonempty (frontier (attractionBasin example1DA example1DB example1DK zero_le_one) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  rw [attractionBasin_example1D_eq]
  have hfr : frontier (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) =
      sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [frontier_eq_closure_inter_closure, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero,
      isOpen_ball.isClosed_compl.closure_eq]
    ext x
    simp [le_antisymm_iff]
  exact ⟨Homeomorph.setCongr hfr⟩

end ConcreteApplications

end Papers.arxiv_2101_07474
