module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Rational Annihilator Subspaces and Kronecker Approximation

This module formalizes the rational linear subspace `V_π` associated with a vector `π ∈ ℝⁿ`, its
minimality among rational linear subspaces containing `π`, its characterization via any `ℚ`-linear
basis of `{1, π₁, …, πₙ}`, Kronecker's simultaneous Diophantine approximation theorem on `V_π`,
and the resulting small-norm convex combination of `0` in `V_π` formed by shifted integer vectors
`c - m • π` with `m > N₀`.

## Main declarations

* `Papers.arxiv_2106_00295.IsRationalSubspace`: predicate for real linear subspaces of `ℝⁿ` cut
  out by finitely many homogeneous linear equations with rational coefficients.
* `Papers.arxiv_2106_00295.isRationalSubspace_inf_orthogonal_of_rat`: the orthogonal complement
  of finitely many rational vectors is a rational linear subspace.
* `Papers.arxiv_2106_00295.ratAnnihilatorSubspace`: the subspace `V_π` of vectors orthogonal to
  all rational vectors whose inner product with `π` is rational.
* `Papers.arxiv_2106_00295.isRationalSubspace_ratAnnihilatorSubspace`: `V_π` is a rational
  linear subspace.
* `Papers.arxiv_2106_00295.ratAnnihilatorSubspace_le_of_isRationalSubspace`: if `L` is a rational
  linear subspace and `π ∈ L`, then `V_π ≤ L`.
* `Papers.arxiv_2106_00295.ratAnnihilatorSubspace_eq_of_rat_basis`: characterization of `V_π` in
  terms of any `ℚ`-linearly independent subset of coordinates spanning `{1, π₁, …, πₙ}` over `ℚ`.
* `Papers.arxiv_2106_00295.exists_rat_basis_of_coords`: existence of such a `ℚ`-basis of
  coordinates for every `π ∈ ℝⁿ`.
* `Papers.arxiv_2106_00295.exists_dense_subset_ratAnnihilatorSubspace`: for `π ≠ 0` and any
  `N₀ : ℕ`, `{c - m • π | c ∈ ℤⁿ, m > N₀}` contains a subset of `V_π` whose closure is `V_π`.
* `Papers.arxiv_2106_00295.exists_dense_preimage_ratAnnihilatorSubspace`: subtype-density
  reformulation of Kronecker approximation in `V_π`.
* `Papers.arxiv_2106_00295.exists_convex_comb_zero_ratAnnihilatorSubspace`: existence of a convex
  combination of `0` in `V_π` using points `c_l - m_l • π ∈ V_π` of norm at most `r` with
  `m_l > N₀`.

## Source correspondence

* `defn: subspace_pi` — `Papers.arxiv_2106_00295.ratAnnihilatorSubspace`,
  `Papers.arxiv_2106_00295.IsRationalSubspace`,
  `Papers.arxiv_2106_00295.isRationalSubspace_ratAnnihilatorSubspace`
* `lem: pi_subspace` — `Papers.arxiv_2106_00295.ratAnnihilatorSubspace_le_of_isRationalSubspace`
* `lem: V_pi_basis_independent` —
  `Papers.arxiv_2106_00295.ratAnnihilatorSubspace_eq_of_rat_basis`
* `lem: kronecker` — `Papers.arxiv_2106_00295.exists_dense_subset_ratAnnihilatorSubspace`,
  `Papers.arxiv_2106_00295.exists_dense_preimage_ratAnnihilatorSubspace`
* `eq: dense_subspace_simplex` —
  `Papers.arxiv_2106_00295.exists_convex_comb_zero_ratAnnihilatorSubspace`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2106_00295

/-! ### Internal inner-product and coordinate helpers -/

private lemma inner_ratCast_toLp {n : ℕ} (α : Fin n → ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (fun j ↦ (α j : ℝ)), x⟫_ℝ = ∑ j : Fin n, (α j : ℝ) * x.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma sum_rat_rel_row {n : ℕ} {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I)
    (q : Fin n → Fin n → ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ m : Fin n, ((if m = j then (1 : ℚ) else if m ∈ I then -q j m else 0 : ℚ) : ℝ) *
        x.ofLp m =
      x.ofLp j - ∑ i ∈ I, (q j i : ℝ) * x.ofLp i := by
  classical
  rw [← Finset.sum_add_sum_compl I]
  have hjc : j ∈ Iᶜ := Finset.mem_compl.mpr hj
  have hI :
      ∑ m ∈ I, ((if m = j then (1 : ℚ) else if m ∈ I then -q j m else 0 : ℚ) : ℝ) *
          x.ofLp m =
        -∑ i ∈ I, (q j i : ℝ) * x.ofLp i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hij, hi]
  have hIc :
      ∑ m ∈ Iᶜ, ((if m = j then (1 : ℚ) else if m ∈ I then -q j m else 0 : ℚ) : ℝ) *
          x.ofLp m =
        x.ofLp j := by
    rw [← Finset.add_sum_erase _ _ hjc]
    have herase :
        ∑ m ∈ Iᶜ.erase j,
            ((if m = j then (1 : ℚ) else if m ∈ I then -q j m else 0 : ℚ) : ℝ) * x.ofLp m =
          0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
      have hmI : m ∉ I := Finset.mem_compl.mp (Finset.mem_erase.mp hm).2
      simp [hmj, hmI]
    simp [herase]
  rw [hI, hIc]
  ring

private lemma norm_toLp_le_sum_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ j : Fin n, |x.ofLp j| := by
  have hx : x = ∑ i : Fin n, x.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

/-! ### Rational linear subspaces and `V_π` -/

/-- A real linear subspace `L` of `ℝⁿ` is rational if it is the solution set of a finite system of
homogeneous linear equations with rational coefficients. -/
def IsRationalSubspace {n : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (k : ℕ) (B : Matrix (Fin k) (Fin n) ℚ),
    (L : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ l : Fin k, ∑ j : Fin n, (B l j : ℝ) * x.ofLp j = 0}

theorem isRationalSubspace_iff {n : ℕ} {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} :
    IsRationalSubspace L ↔
      ∃ (k : ℕ) (B : Matrix (Fin k) (Fin n) ℚ),
        (L : Set (EuclideanSpace ℝ (Fin n))) =
          {x | ∀ l : Fin k, ∑ j : Fin n, (B l j : ℝ) * x.ofLp j = 0} := by
  rfl

/-- Any submodule of `ℝⁿ` cut out by orthogonality to a finite set of rational vectors is a
rational linear subspace. -/
theorem isRationalSubspace_of_setOf_inner_eq_zero {n : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {R₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : R₀.Finite)
    (hrat : ∀ r ∈ R₀, ∃ q : Fin n → ℚ, r = WithLp.toLp 2 (fun j ↦ (q j : ℝ)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ r ∈ R₀, ⟪r, x⟫_ℝ = 0}) :
    IsRationalSubspace L := by
  classical
  let e : Fin hfin.toFinset.card ≃ ↥hfin.toFinset := (Finset.equivFin hfin.toFinset).symm
  have hmem : ∀ l : Fin hfin.toFinset.card, (e l : EuclideanSpace ℝ (Fin n)) ∈ R₀ :=
    fun l ↦ hfin.mem_toFinset.mp (e l).2
  choose q hq using fun l ↦ hrat (e l) (hmem l)
  refine ⟨hfin.toFinset.card, Matrix.of q, ?_⟩
  rw [hL]
  ext x
  simp only [Set.mem_ofPred_eq, Matrix.of_apply]
  constructor
  · intro hx l
    have hl := hx (e l) (hmem l)
    rw [hq l, inner_ratCast_toLp] at hl
    exact hl
  · intro hx r hr
    let l : Fin hfin.toFinset.card := e.symm ⟨r, hfin.mem_toFinset.mpr hr⟩
    have hel : (e l : EuclideanSpace ℝ (Fin n)) = r := by
      simp [l]
    have hl := hx l
    rw [← inner_ratCast_toLp, ← hq l, hel] at hl
    exact hl

/-- The intersection of orthogonal complements of finitely many rational vectors in `ℝⁿ` is a
rational linear subspace. -/
theorem isRationalSubspace_inf_orthogonal_of_rat {n : ℕ}
    {R₀ : Set (EuclideanSpace ℝ (Fin n))} (hfin : R₀.Finite)
    (hrat : ∀ r ∈ R₀, ∃ q : Fin n → ℚ, r = WithLp.toLp 2 (fun j ↦ (q j : ℝ))) :
    IsRationalSubspace (⨅ r ∈ R₀, (Submodule.span ℝ ({r} : Set (EuclideanSpace ℝ (Fin n))))ᗮ) := by
  refine isRationalSubspace_of_setOf_inner_eq_zero hfin hrat ?_
  ext x
  simp [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]

/-- The orthogonal complement of the real span of finitely many rational vectors in `ℝⁿ` is a
rational linear subspace. -/
theorem isRationalSubspace_span_orthogonal_of_rat {n : ℕ}
    {R₀ : Set (EuclideanSpace ℝ (Fin n))} (hfin : R₀.Finite)
    (hrat : ∀ r ∈ R₀, ∃ q : Fin n → ℚ, r = WithLp.toLp 2 (fun j ↦ (q j : ℝ))) :
    IsRationalSubspace (Submodule.span ℝ R₀)ᗮ := by
  refine isRationalSubspace_of_setOf_inner_eq_zero hfin hrat ?_
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_orthogonal, Set.mem_ofPred_eq]
  constructor
  · intro hx r hr
    exact hx r (Submodule.subset_span hr)
  · intro hx u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro r hr
      exact hx r hr
    · exact inner_zero_left x
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [real_inner_smul_left, ha, mul_zero]

/-- Given `π ∈ ℝⁿ`, the rational annihilator subspace `V_π` consists of all vectors `x ∈ ℝⁿ`
orthogonal to every rational vector whose inner product with `π` is rational. -/
def ratAnnihilatorSubspace {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) |
    ∀ α : Fin n → ℚ,
      (∃ q : ℚ, ⟪WithLp.toLp 2 (fun i ↦ (α i : ℝ)), π⟫_ℝ = (q : ℝ)) →
        ⟪WithLp.toLp 2 (fun i ↦ (α i : ℝ)), x⟫_ℝ = 0}
  add_mem' {x y} hx hy α hα := by
    rw [inner_add_right, hx α hα, hy α hα, add_zero]
  zero_mem' α _ := inner_zero_right _
  smul_mem' c {x} hx α hα := by
    rw [real_inner_smul_right, hx α hα, mul_zero]

theorem ratAnnihilatorSubspace_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ α : Fin n → ℚ,
        (∃ q : ℚ, ⟪WithLp.toLp 2 (fun i ↦ (α i : ℝ)), π⟫_ℝ = (q : ℝ)) →
          ⟪WithLp.toLp 2 (fun i ↦ (α i : ℝ)), x⟫_ℝ = 0} := by
  rfl

@[simp, grind =]
theorem mem_ratAnnihilatorSubspace_iff {n : ℕ} {π x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ratAnnihilatorSubspace π ↔
      ∀ α : Fin n → ℚ,
        (∃ q : ℚ, ⟪WithLp.toLp 2 (fun i ↦ (α i : ℝ)), π⟫_ℝ = (q : ℝ)) →
          ⟪WithLp.toLp 2 (fun i ↦ (α i : ℝ)), x⟫_ℝ = 0 := by
  rfl

@[simp]
theorem ratAnnihilatorSubspace_zero {n : ℕ} :
    ratAnnihilatorSubspace (0 : EuclideanSpace ℝ (Fin n)) = ⊥ := by
  classical
  ext x
  rw [mem_ratAnnihilatorSubspace_iff, Submodule.mem_bot]
  constructor
  · intro hx
    ext j
    let ej : Fin n → ℚ := Pi.single j 1
    have hj := hx ej ⟨0, by simp⟩
    rw [inner_ratCast_toLp] at hj
    have hsum : ∑ i : Fin n, (ej i : ℝ) * x.ofLp i = x.ofLp j := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij
        simp [ej, Pi.single_eq_of_ne hij]
      · intro hj'
        exact (hj' (Finset.mem_univ j)).elim
    rw [PiLp.zero_apply, ← hsum, hj]
  · rintro rfl α _
    exact inner_zero_right _

@[simp]
theorem ratAnnihilatorSubspace_neg {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    ratAnnihilatorSubspace (-π) = ratAnnihilatorSubspace π := by
  ext x
  simp only [mem_ratAnnihilatorSubspace_iff, inner_neg_right]
  refine forall_congr' fun α ↦ imp_congr_left ?_
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨-q, by push_cast; linarith⟩
  · rintro ⟨q, hq⟩
    exact ⟨-q, by push_cast; linarith⟩

/-- Scaling `π` by a nonzero rational cast preserves the rational annihilator subspace `V_π`. -/
theorem ratAnnihilatorSubspace_smul_of_rat {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) {q : ℚ}
    (hq : q ≠ 0) :
    ratAnnihilatorSubspace ((q : ℝ) • π) = ratAnnihilatorSubspace π := by
  ext x
  simp only [mem_ratAnnihilatorSubspace_iff, real_inner_smul_right]
  refine forall_congr' fun α ↦ imp_congr_left ?_
  have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / q, ?_⟩
    rw [Rat.cast_div]
    exact eq_div_of_mul_eq hqR (by linarith)
  · rintro ⟨r, hr⟩
    exact ⟨q * r, by rw [Rat.cast_mul, ← hr]⟩

/-- Scaling `π` over `ℚ` by a nonzero rational preserves the rational annihilator subspace `V_π`. -/
theorem ratAnnihilatorSubspace_rat_smul {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) {q : ℚ}
    (hq : q ≠ 0) :
    ratAnnihilatorSubspace (q • π) = ratAnnihilatorSubspace π := by
  rw [← Rat.cast_smul_eq_qsmul ℝ q π, ratAnnihilatorSubspace_smul_of_rat π hq]

/-- Scaling `π` by a nonzero integer cast preserves the rational annihilator subspace `V_π`. -/
theorem ratAnnihilatorSubspace_smul_of_int {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) {z : ℤ}
    (hz : z ≠ 0) :
    ratAnnihilatorSubspace ((z : ℝ) • π) = ratAnnihilatorSubspace π := by
  have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  simpa using ratAnnihilatorSubspace_smul_of_rat π hq

/-- If `L` is a rational linear subspace of `ℝⁿ` containing `π`, then `V_π ≤ L`. -/
theorem ratAnnihilatorSubspace_le_of_isRationalSubspace {n : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : IsRationalSubspace L)
    {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ L) :
    ratAnnihilatorSubspace π ≤ L := by
  rcases hL with ⟨k, B, hB⟩
  intro x hx
  have hπ' : ∀ l : Fin k, ∑ j : Fin n, (B l j : ℝ) * π.ofLp j = 0 := by
    have hmem : π ∈ (L : Set (EuclideanSpace ℝ (Fin n))) := hπ
    rwa [hB, Set.mem_ofPred_eq] at hmem
  change x ∈ (L : Set (EuclideanSpace ℝ (Fin n)))
  rw [hB, Set.mem_ofPred_eq]
  intro l
  rw [← inner_ratCast_toLp]
  exact hx (B l) ⟨0, by rw [inner_ratCast_toLp, hπ' l, Rat.cast_zero]⟩

/-! ### Coordinate `ℚ`-basis characterization of `V_π` -/

/-- If `{1} ∪ {π_i | i ∈ I}` is linearly independent over `ℚ` and every remaining coordinate `π_j`
(`j ∉ I`) is a `ℚ`-affine combination `q₀_j + ∑_{i ∈ I} q_{j,i} π_i`, then `V_π` is cut out by the
homogeneous rational equations `x_j = ∑_{i ∈ I} q_{j,i} x_i` for `j ∉ I`. -/
theorem ratAnnihilatorSubspace_eq_of_rat_basis {n : ℕ} (π : EuclideanSpace ℝ (Fin n))
    (I : Finset (Fin n)) (q₀ : Fin n → ℚ) (q : Fin n → Fin n → ℚ)
    (hlin : LinearIndependent ℚ (Option.elim · (1 : ℝ) (fun i : I ↦ π.ofLp i.1)))
    (hdep : ∀ j ∉ I, π.ofLp j = (q₀ j : ℝ) + ∑ i ∈ I, (q j i : ℝ) * π.ofLp i) :
    (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ j ∉ I, x.ofLp j = ∑ i ∈ I, (q j i : ℝ) * x.ofLp i} := by
  classical
  ext x
  simp only [SetLike.mem_coe, mem_ratAnnihilatorSubspace_iff, Set.mem_ofPred_eq]
  constructor
  · intro hx j hj
    let α : Fin n → ℚ := fun m ↦ if m = j then 1 else if m ∈ I then -q j m else 0
    have hαπ : ⟪WithLp.toLp 2 (fun i ↦ (α i : ℝ)), π⟫_ℝ = (q₀ j : ℝ) := by
      rw [inner_ratCast_toLp, sum_rat_rel_row hj q π, hdep j hj]
      ring
    have hαx : ⟪WithLp.toLp 2 (fun i ↦ (α i : ℝ)), x⟫_ℝ = 0 := hx α ⟨q₀ j, hαπ⟩
    rw [inner_ratCast_toLp, sum_rat_rel_row hj q x] at hαx
    linarith
  · intro hx α ⟨r, hr⟩
    rw [inner_ratCast_toLp, ← Finset.sum_add_sum_compl I] at hr ⊢
    have hπ_compl :
        ∑ j ∈ Iᶜ, (α j : ℝ) * π.ofLp j =
          ∑ j ∈ Iᶜ, (α j * q₀ j : ℝ) +
            ∑ i ∈ I, (∑ j ∈ Iᶜ, (α j * q j i : ℝ)) * π.ofLp i := by
      calc
        ∑ j ∈ Iᶜ, (α j : ℝ) * π.ofLp j
            = ∑ j ∈ Iᶜ, ((α j : ℝ) * (q₀ j : ℝ) +
                ∑ i ∈ I, ((α j : ℝ) * (q j i : ℝ)) * π.ofLp i) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [hdep j (Finset.mem_compl.mp hj), mul_add, Finset.mul_sum]
              refine congrArg ((α j : ℝ) * (q₀ j : ℝ) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
              ring
        _ = ∑ j ∈ Iᶜ, (α j * q₀ j : ℝ) +
              ∑ j ∈ Iᶜ, ∑ i ∈ I, (α j * q j i : ℝ) * π.ofLp i := Finset.sum_add_distrib
        _ = ∑ j ∈ Iᶜ, (α j * q₀ j : ℝ) +
              ∑ i ∈ I, (∑ j ∈ Iᶜ, (α j * q j i : ℝ)) * π.ofLp i := by
              rw [Finset.sum_comm]
              refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
              rw [Finset.sum_mul]
    rw [hπ_compl] at hr
    let g : Option ↥I → ℚ := fun o ↦
      Option.elim o (∑ j ∈ Iᶜ, α j * q₀ j - r) (fun i ↦ α i.1 + ∑ j ∈ Iᶜ, α j * q j i.1)
    have hg0 : ∑ o : Option ↥I, g o • Option.elim o (1 : ℝ) (fun i : I ↦ π.ofLp i.1) = 0 := by
      rw [Fintype.sum_option]
      simp only [g, Option.elim_none, Option.elim_some, Rat.smul_def, mul_one]
      rw [Finset.sum_coe_sort I (fun i ↦ ((α i + ∑ j ∈ Iᶜ, α j * q j i : ℚ) : ℝ) * π.ofLp i)]
      have hcast0 :
          ((∑ j ∈ Iᶜ, α j * q₀ j - r : ℚ) : ℝ) = ∑ j ∈ Iᶜ, (α j * q₀ j : ℝ) - (r : ℝ) := by
        push_cast
        rfl
      have hcastI :
          ∑ i ∈ I, ((α i + ∑ j ∈ Iᶜ, α j * q j i : ℚ) : ℝ) * π.ofLp i =
            ∑ i ∈ I, (α i : ℝ) * π.ofLp i +
              ∑ i ∈ I, (∑ j ∈ Iᶜ, (α j * q j i : ℝ)) * π.ofLp i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast
        ring
      rw [hcast0, hcastI]
      linarith
    have hg_zero : ∀ o : Option ↥I, g o = 0 := Fintype.linearIndependent_iff.mp hlin g hg0
    have hcoeff : ∀ i ∈ I, (α i : ℝ) + ∑ j ∈ Iᶜ, (α j : ℝ) * (q j i : ℝ) = 0 := by
      intro i hi
      have hi0 : α i + ∑ j ∈ Iᶜ, α j * q j i = 0 := hg_zero (some ⟨i, hi⟩)
      exact_mod_cast hi0
    have hx_compl :
        ∑ j ∈ Iᶜ, (α j : ℝ) * x.ofLp j =
          ∑ i ∈ I, (∑ j ∈ Iᶜ, (α j : ℝ) * (q j i : ℝ)) * x.ofLp i := by
      calc
        ∑ j ∈ Iᶜ, (α j : ℝ) * x.ofLp j
            = ∑ j ∈ Iᶜ, ∑ i ∈ I, ((α j : ℝ) * (q j i : ℝ)) * x.ofLp i := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [hx j (Finset.mem_compl.mp hj), Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = ∑ i ∈ I, (∑ j ∈ Iᶜ, (α j : ℝ) * (q j i : ℝ)) * x.ofLp i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
    rw [hx_compl, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [← add_mul, hcoeff i hi, zero_mul]

private lemma exists_rat_basis_on_finset {n : ℕ} (π : EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin n)) :
    ∃ (I : Finset (Fin n)) (q₀ : Fin n → ℚ) (q : Fin n → Fin n → ℚ),
      I ⊆ S ∧
        LinearIndependent ℚ (Option.elim · (1 : ℝ) (fun i : I ↦ π.ofLp i.1)) ∧
        ∀ j ∈ S, j ∉ I → π.ofLp j = (q₀ j : ℝ) + ∑ i ∈ I, (q j i : ℝ) * π.ofLp i := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine ⟨∅, 0, 0, Finset.Subset.refl _, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg o
      rw [Fintype.sum_option] at hg
      simp only [Option.elim_none, Rat.smul_def, mul_one, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero, Rat.cast_eq_zero] at hg
      cases o with
      | none => exact hg
      | some i => exact (Finset.notMem_empty i.1 i.2).elim
    · intro j hj
      exact (Finset.notMem_empty j hj).elim
  | @insert a S haS ih =>
    rcases ih with ⟨I, q₀, q, hIS, hlin, hdep⟩
    have haI : a ∉ I := fun h ↦ haS (hIS h)
    by_cases hspan : ∃ (r₀ : ℚ) (r : Fin n → ℚ),
        π.ofLp a = (r₀ : ℝ) + ∑ i ∈ I, (r i : ℝ) * π.ofLp i
    · rcases hspan with ⟨r₀, r, hr⟩
      refine ⟨I, Function.update q₀ a r₀, Function.update q a r,
        hIS.trans (Finset.subset_insert a S), hlin, ?_⟩
      intro j hj hjI
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · simpa using hr
      · have hja : j ≠ a := fun h ↦ haS (h ▸ hjS)
        simpa [hja] using hdep j hjS hjI
    · refine ⟨insert a I, q₀, fun j i ↦ if i = a then 0 else q j i,
        Finset.insert_subset_insert a hIS, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fintype.sum_option] at hg
        simp only [Option.elim_none, Option.elim_some, Rat.smul_def, mul_one] at hg
        let g' : Fin n → ℚ := fun x ↦ if hx : x ∈ insert a I then g (some ⟨x, hx⟩) else 0
        have hg'_eq : ∀ i : ↥(insert a I), g (some i) = g' i.1 := by
          intro i
          dsimp only [g']
          split_ifs with hx
          · rfl
          · exact (hx i.2).elim
        have hsum_ins :
            ∑ i : ↥(insert a I), (g (some i) : ℝ) * π.ofLp i.1 =
              (g' a : ℝ) * π.ofLp a + ∑ x ∈ I, (g' x : ℝ) * π.ofLp x := by
          calc
            ∑ i : ↥(insert a I), (g (some i) : ℝ) * π.ofLp i.1
                = ∑ i : ↥(insert a I), (g' i.1 : ℝ) * π.ofLp i.1 := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [hg'_eq i]
            _ = ∑ x ∈ insert a I, (g' x : ℝ) * π.ofLp x :=
                  Finset.sum_coe_sort (insert a I) (fun x ↦ (g' x : ℝ) * π.ofLp x)
            _ = (g' a : ℝ) * π.ofLp a + ∑ x ∈ I, (g' x : ℝ) * π.ofLp x :=
                  Finset.sum_insert haI
        rw [hsum_ins] at hg
        have hga : g' a = 0 := by
          by_contra hga0
          have hcR : (g' a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hga0
          refine hspan ⟨-g none / g' a, fun x ↦ -g' x / g' a, ?_⟩
          have hmul :
              (g' a : ℝ) * ((-g none / g' a : ℚ) +
                  ∑ x ∈ I, ((-g' x / g' a : ℚ) : ℝ) * π.ofLp x) =
                (g' a : ℝ) * π.ofLp a := by
            rw [mul_add, Rat.cast_div, Rat.cast_neg, mul_div_cancel₀ _ hcR, Finset.mul_sum]
            have hsum_cancel :
                ∑ x ∈ I, (g' a : ℝ) * (((-g' x / g' a : ℚ) : ℝ) * π.ofLp x) =
                  -∑ x ∈ I, (g' x : ℝ) * π.ofLp x := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← mul_assoc, Rat.cast_div, Rat.cast_neg, mul_div_cancel₀ _ hcR]
              ring
            rw [hsum_cancel]
            linarith
          exact mul_left_cancel₀ hcR hmul.symm
        let gI : Option ↥I → ℚ := fun o ↦ Option.elim o (g none) (fun i ↦ g' i.1)
        have hgI0 : ∑ o : Option ↥I, gI o • Option.elim o (1 : ℝ) (fun i : I ↦ π.ofLp i.1) = 0 := by
          rw [Fintype.sum_option]
          simp only [gI, Option.elim_none, Option.elim_some, Rat.smul_def, mul_one]
          rw [Finset.sum_coe_sort I (fun x ↦ (g' x : ℝ) * π.ofLp x)]
          have hgaR : (g' a : ℝ) = 0 := by exact_mod_cast hga
          rw [hgaR, zero_mul, zero_add] at hg
          exact hg
        have hgI_zero : ∀ o : Option ↥I, gI o = 0 := Fintype.linearIndependent_iff.mp hlin gI hgI0
        intro o
        cases o with
        | none => exact hgI_zero none
        | some i =>
          rw [hg'_eq i]
          rcases Finset.mem_insert.mp i.2 with hia | hiI
          · rw [hia, hga]
          · exact hgI_zero (some ⟨i.1, hiI⟩)
      · intro j hj hjI
        have hja : j ≠ a := fun h ↦ hjI (h ▸ Finset.mem_insert_self a I)
        have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja
        have hjI' : j ∉ I := fun h ↦ hjI (Finset.mem_insert_of_mem h)
        rw [Finset.sum_insert haI]
        simp only [↓reduceIte, Rat.cast_zero, zero_mul, zero_add]
        rw [hdep j hjS hjI']
        refine congrArg ((q₀ j : ℝ) + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
        have hia : i ≠ a := fun h ↦ haI (h ▸ hi)
        simp [hia]

/-- Every vector `π ∈ ℝⁿ` admits a subset `I` of coordinates such that `{1} ∪ {π_i | i ∈ I}` is
linearly independent over `ℚ` and every coordinate outside `I` is a `ℚ`-affine combination of
`{π_i | i ∈ I}`. -/
theorem exists_rat_basis_of_coords {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    ∃ (I : Finset (Fin n)) (q₀ : Fin n → ℚ) (q : Fin n → Fin n → ℚ),
      LinearIndependent ℚ (Option.elim · (1 : ℝ) (fun i : I ↦ π.ofLp i.1)) ∧
        ∀ j ∉ I, π.ofLp j = (q₀ j : ℝ) + ∑ i ∈ I, (q j i : ℝ) * π.ofLp i := by
  rcases exists_rat_basis_on_finset π Finset.univ with ⟨I, q₀, q, _, hlin, hdep⟩
  exact ⟨I, q₀, q, hlin, fun j hj ↦ hdep j (Finset.mem_univ j) hj⟩

/-- For every `π ∈ ℝⁿ`, the rational annihilator subspace `V_π` is a rational linear subspace. -/
theorem isRationalSubspace_ratAnnihilatorSubspace {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    IsRationalSubspace (ratAnnihilatorSubspace π) := by
  classical
  rcases exists_rat_basis_of_coords π with ⟨I, q₀, q, hlin, hdep⟩
  have hV := ratAnnihilatorSubspace_eq_of_rat_basis π I q₀ q hlin hdep
  let e : Fin Iᶜ.card ≃ ↥Iᶜ := (Finset.equivFin Iᶜ).symm
  let B : Matrix (Fin Iᶜ.card) (Fin n) ℚ :=
    Matrix.of fun l m ↦ if m = (e l).1 then 1 else if m ∈ I then -q (e l).1 m else 0
  refine ⟨Iᶜ.card, B, ?_⟩
  rw [hV]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx l
    have hjl : (e l).1 ∉ I := Finset.mem_compl.mp (e l).2
    have hrow :
        ∑ m : Fin n, (B l m : ℝ) * x.ofLp m =
          x.ofLp (e l).1 - ∑ i ∈ I, (q (e l).1 i : ℝ) * x.ofLp i :=
      sum_rat_rel_row hjl q x
    rw [hrow, hx (e l).1 hjl, sub_self]
  · intro hx j hj
    let l : Fin Iᶜ.card := e.symm ⟨j, Finset.mem_compl.mpr hj⟩
    have hel : (e l).1 = j := by simp [l]
    have hl := hx l
    have hjl : (e l).1 ∉ I := Finset.mem_compl.mp (e l).2
    have hrow :
        ∑ m : Fin n, (B l m : ℝ) * x.ofLp m =
          x.ofLp (e l).1 - ∑ i ∈ I, (q (e l).1 i : ℝ) * x.ofLp i :=
      sum_rat_rel_row hjl q x
    rw [hrow, hel] at hl
    linarith

/-! ### Kronecker simultaneous approximation in `V_π` -/

private lemma exists_int_of_den_dvd {r : ℚ} {D : ℕ} (hdvd : r.den ∣ D) :
    ∃ z : ℤ, (D : ℝ) * (r : ℝ) = (z : ℝ) := by
  rcases hdvd with ⟨t, rfl⟩
  refine ⟨r.num * (t : ℤ), ?_⟩
  have hq : ((r.den * t : ℕ) : ℚ) * r = ((r.num * (t : ℤ) : ℤ) : ℚ) := by
    calc
      ((r.den * t : ℕ) : ℚ) * r = (t : ℚ) * (r * (r.den : ℚ)) := by
        push_cast
        ring
      _ = (t : ℚ) * (r.num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = ((r.num * (t : ℤ) : ℤ) : ℚ) := by
        push_cast
        ring
  exact_mod_cast hq

private lemma exists_rat_clear_denom {n : ℕ} (q₀ : Fin n → ℚ) (q : Fin n → Fin n → ℚ) :
    ∃ (D : ℕ) (a₀ : Fin n → ℤ) (a : Fin n → Fin n → ℤ),
      0 < D ∧
        (∀ j, (D : ℝ) * (q₀ j : ℝ) = (a₀ j : ℝ)) ∧
        (∀ j i, (D : ℝ) * (q j i : ℝ) = (a j i : ℝ)) := by
  let D₁ : ℕ := ∏ j : Fin n, (q₀ j).den
  let D₂ : ℕ := ∏ j : Fin n, ∏ i : Fin n, (q j i).den
  let D : ℕ := D₁ * D₂
  have hD₁ : 0 < D₁ := Finset.prod_pos fun j _ ↦ (q₀ j).den_pos
  have hD₂ : 0 < D₂ := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ (q j i).den_pos
  have hdvd₀ : ∀ j : Fin n, (q₀ j).den ∣ D := fun j ↦
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j' ↦ (q₀ j').den) (Finset.mem_univ j)) D₂
  have hdvd : ∀ j i : Fin n, (q j i).den ∣ D := fun j i ↦
    dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i' ↦ (q j i').den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun j' ↦ ∏ i' : Fin n, (q j' i').den) (Finset.mem_univ j)))
      D₁
  choose a₀ ha₀ using fun j ↦ exists_int_of_den_dvd (hdvd₀ j)
  choose a ha using fun j i ↦ exists_int_of_den_dvd (hdvd j i)
  exact ⟨D, a₀, a, Nat.mul_pos hD₁ hD₂, ha₀, ha⟩

private lemma exists_shift_approx_mem_ratAnnihilatorSubspace {n : ℕ} (N₀ : ℕ)
    (π : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ ratAnnihilatorSubspace π) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Fin n → ℤ) (m : ℕ),
      N₀ < m ∧
        WithLp.toLp 2 (fun j ↦ (c j : ℝ)) - (m : ℝ) • π ∈ ratAnnihilatorSubspace π ∧
        ‖(WithLp.toLp 2 (fun j ↦ (c j : ℝ)) - (m : ℝ) • π) - w‖ < ε := by
  classical
  rcases exists_rat_basis_of_coords π with ⟨I, q₀, q, hlin, hdep⟩
  have hV := ratAnnihilatorSubspace_eq_of_rat_basis π I q₀ q hlin hdep
  rcases exists_rat_clear_denom q₀ q with ⟨D, a₀, a, hD_pos, ha₀, ha⟩
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hDR_ne : (D : ℝ) ≠ 0 := hDR_pos.ne'
  let M : ℝ := 1 + ∑ j : Fin n, ∑ i ∈ I, |(q j i : ℝ)|
  have hM_ge_one : 1 ≤ M := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, ∑ i ∈ I, |(q j i : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let δ : ℝ := ε / (2 * ((n : ℝ) + 1) * M)
  have hδ_pos : 0 < δ := by positivity
  have hα : ∀ x : ℤ × (↥I → ℤ), (x.1 : ℝ) + ∑ i : ↥I, (x.2 i : ℝ) * π.ofLp i.1 = 0 → x = 0 := by
    intro x hx
    let g : Option ↥I → ℚ := fun o ↦ Option.elim o (x.1 : ℚ) (fun i ↦ (x.2 i : ℚ))
    have hg0 : ∑ o : Option ↥I, g o • Option.elim o (1 : ℝ) (fun i : I ↦ π.ofLp i.1) = 0 := by
      rw [Fintype.sum_option]
      simpa [g, Rat.smul_def] using hx
    have hg_zero : ∀ o : Option ↥I, g o = 0 := Fintype.linearIndependent_iff.mp hlin g hg0
    ext
    · have h1 : (x.1 : ℚ) = 0 := hg_zero none
      exact Int.cast_eq_zero.mp h1
    · rename_i i
      have h2 : (x.2 i : ℚ) = 0 := hg_zero (some i)
      exact Int.cast_eq_zero.mp h2
  let θ : ↥I → ℝ := fun i ↦ -(w.ofLp i.1 / (D : ℝ))
  have hε' : 0 < δ / (D : ℝ) := div_pos hδ_pos hDR_pos
  have hinf := TauCeti.kronecker_approximation_nat hα θ hε'
  rcases hinf.exists_gt N₀ with ⟨m', ⟨k, hk⟩, hm'⟩
  let m : ℕ := D * m'
  have hm_gt : N₀ < m := lt_of_lt_of_le hm' (Nat.le_mul_of_pos_left m' hD_pos)
  let c : Fin n → ℤ := fun j ↦
    if hj : j ∈ I then (D : ℤ) * k ⟨j, hj⟩ else (m' : ℤ) * a₀ j + ∑ i : ↥I, k i * a j i.1
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ (c j : ℝ)) - (m : ℝ) • π
  have hv_I : ∀ i : ↥I, v.ofLp i.1 = (D : ℝ) * ((k i : ℝ) - (m' : ℝ) * π.ofLp i.1) := by
    intro i
    simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, i.2, ↓reduceDIte, m,
      Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    ring
  have hv_mem : v ∈ ratAnnihilatorSubspace π := by
    change v ∈ (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n)))
    rw [hV, Set.mem_ofPred_eq]
    intro j hj
    have hcj :
        (c j : ℝ) = (m : ℝ) * (q₀ j : ℝ) +
          ∑ i : ↥I, (q j i.1 : ℝ) * ((D : ℝ) * (k i : ℝ)) := by
      simp only [c, hj, ↓reduceDIte, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_sum, m, Nat.cast_mul]
      have hsum_eq :
          ∑ x : ↥I, (k x : ℝ) * (a j x.1 : ℝ) =
            ∑ i : ↥I, (q j i.1 : ℝ) * ((D : ℝ) * (k i : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ha j i.1]
        ring
      rw [← ha₀ j, hsum_eq]
      ring
    have hπj :
        (m : ℝ) * π.ofLp j =
          (m : ℝ) * (q₀ j : ℝ) +
            ∑ i : ↥I, (q j i.1 : ℝ) * ((D : ℝ) * ((m' : ℝ) * π.ofLp i.1)) := by
      rw [hdep j hj, mul_add, ← Finset.sum_coe_sort I (fun i ↦ (q j i : ℝ) * π.ofLp i),
        Finset.mul_sum]
      refine congrArg ((m : ℝ) * (q₀ j : ℝ) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [m, Nat.cast_mul]
      ring
    have hvj : v.ofLp j = (c j : ℝ) - (m : ℝ) * π.ofLp j := by
      simp [v]
    rw [hvj, hcj, hπj, ← Finset.sum_coe_sort I (fun i ↦ (q j i : ℝ) * v.ofLp i)]
    have hdiff :
        (m : ℝ) * (q₀ j : ℝ) + ∑ i : ↥I, (q j i.1 : ℝ) * ((D : ℝ) * (k i : ℝ)) -
            ((m : ℝ) * (q₀ j : ℝ) +
              ∑ i : ↥I, (q j i.1 : ℝ) * ((D : ℝ) * ((m' : ℝ) * π.ofLp i.1))) =
          ∑ i : ↥I, (q j i.1 : ℝ) * ((D : ℝ) * ((k i : ℝ) - (m' : ℝ) * π.ofLp i.1)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdiff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv_I i]
  have hu_mem : v - w ∈ ratAnnihilatorSubspace π := (ratAnnihilatorSubspace π).sub_mem hv_mem hw
  have hu_rel : ∀ j ∉ I, (v - w).ofLp j = ∑ i ∈ I, (q j i : ℝ) * (v - w).ofLp i := by
    have hmem : v - w ∈ (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) := hu_mem
    rwa [hV, Set.mem_ofPred_eq] at hmem
  have hu_I : ∀ i : ↥I, |(v - w).ofLp i.1| ≤ δ := by
    intro i
    have hi := hk i
    have hmul :
        |(D : ℝ) * (π.ofLp i.1 * (m' : ℝ) - (k i : ℝ) - θ i)| ≤ (D : ℝ) * (δ / (D : ℝ)) := by
      rw [abs_mul, abs_of_pos hDR_pos]
      exact mul_le_mul_of_nonneg_left hi hDR_pos.le
    rw [mul_div_cancel₀ _ hDR_ne] at hmul
    have heq :
        (D : ℝ) * (π.ofLp i.1 * (m' : ℝ) - (k i : ℝ) - θ i) = -((v - w).ofLp i.1) := by
      simp only [θ, PiLp.sub_apply]
      rw [hv_I i]
      field_simp [hDR_ne]
      ring
    rwa [heq, abs_neg] at hmul
  have hu_coord : ∀ j : Fin n, |(v - w).ofLp j| ≤ M * δ := by
    intro j
    by_cases hj : j ∈ I
    · have hj_le : |(v - w).ofLp j| ≤ δ := hu_I ⟨j, hj⟩
      exact hj_le.trans (by nlinarith)
    · rw [hu_rel j hj]
      have h1 :
          |∑ i ∈ I, (q j i : ℝ) * (v - w).ofLp i| ≤
            ∑ i ∈ I, |(q j i : ℝ)| * δ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hu_I ⟨i, hi⟩) (abs_nonneg _)
      rw [← Finset.sum_mul] at h1
      have hsum_le_M : ∑ i ∈ I, |(q j i : ℝ)| ≤ M := by
        have hle_all :
            ∑ i ∈ I, |(q j i : ℝ)| ≤ ∑ j' : Fin n, ∑ i ∈ I, |(q j' i : ℝ)| :=
          Finset.single_le_sum (f := fun j' : Fin n ↦ ∑ i ∈ I, |(q j' i : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hsum_le_M hδ_pos.le)
  have hnorm : ‖v - w‖ < ε := by
    have hle : ‖v - w‖ ≤ (n : ℝ) * (M * δ) := by
      refine (norm_toLp_le_sum_abs (v - w)).trans ?_
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j ↦ |(v - w).ofLp j|) (M * δ)
        (fun j _ ↦ hu_coord j)
    have hlt : (n : ℝ) * (M * δ) < ε := by
      have hprod : ((n : ℝ) + 1) * (M * δ) = ε / 2 := by
        simp only [δ]
        field_simp [hM_pos.ne', hn1_pos.ne']
      have hstep : (n : ℝ) * (M * δ) < ((n : ℝ) + 1) * (M * δ) := by nlinarith
      linarith
    exact lt_of_le_of_lt hle hlt
  exact ⟨c, m, hm_gt, hv_mem, hnorm⟩

/-- Kronecker simultaneous approximation in `V_π`: for any `N₀ : ℕ` and nonzero `π ∈ ℝⁿ`, the
shifted lattice `{c - m • π | c ∈ ℤⁿ, m > N₀}` contains a subset of `V_π` whose closure in `ℝⁿ` is
equal to `V_π`. -/
theorem exists_dense_subset_ratAnnihilatorSubspace {n : ℕ} (N₀ : ℕ)
    {π : EuclideanSpace ℝ (Fin n)} (hπ : π ≠ 0) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n)),
      S ⊆ (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) ∧
        S ⊆ {v | ∃ (c : Fin n → ℤ) (m : ℤ),
          (N₀ : ℤ) < m ∧ v = WithLp.toLp 2 (fun i ↦ (c i : ℝ)) - (m : ℝ) • π} ∧
        closure S = (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) := by
  cases n with
  | zero => exact (hπ (Subsingleton.elim π 0)).elim
  | succ n =>
    let S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        {v | ∃ (c : Fin (n + 1) → ℤ) (m : ℤ),
          (N₀ : ℤ) < m ∧ v = WithLp.toLp 2 (fun i ↦ (c i : ℝ)) - (m : ℝ) • π}
    refine ⟨S, Set.inter_subset_left, Set.inter_subset_right, ?_⟩
    apply Set.Subset.antisymm
    · exact (ratAnnihilatorSubspace π).isClosed_of_finiteDimensional.closure_subset_iff.mpr
        Set.inter_subset_left
    · intro w hw
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases exists_shift_approx_mem_ratAnnihilatorSubspace N₀ π hw hε with
        ⟨c, m, hm_gt, hv_mem, hv_norm⟩
      refine ⟨WithLp.toLp 2 (fun i ↦ (c i : ℝ)) - (m : ℝ) • π, ?_, ?_⟩
      · refine ⟨hv_mem, c, (m : ℤ), Int.ofNat_lt.mpr hm_gt, ?_⟩
        simp
      · rwa [dist_comm, dist_eq_norm]

/-- Subtype-density form of Kronecker approximation in `V_π`: for any `N₀ : ℕ` and nonzero
`π ∈ ℝⁿ`, `{c - m • π | c ∈ ℤⁿ, m > N₀}` contains a subset of `V_π` that is dense in the subspace
topology of `V_π`. -/
theorem exists_dense_preimage_ratAnnihilatorSubspace {n : ℕ} (N₀ : ℕ)
    {π : EuclideanSpace ℝ (Fin n)} (hπ : π ≠ 0) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n)),
      S ⊆ (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) ∧
        S ⊆ {v | ∃ (c : Fin n → ℤ) (m : ℤ),
          (N₀ : ℤ) < m ∧ v = WithLp.toLp 2 (fun i ↦ (c i : ℝ)) - (m : ℝ) • π} ∧
        Dense (Subtype.val ⁻¹' S : Set (ratAnnihilatorSubspace π)) := by
  rcases exists_dense_subset_ratAnnihilatorSubspace N₀ hπ with ⟨S, hS_sub, hS_lat, hS_cl⟩
  refine ⟨S, hS_sub, hS_lat, ?_⟩
  rw [Metric.dense_iff]
  intro y ε hε
  have hy_cl : (y : EuclideanSpace ℝ (Fin n)) ∈ closure S := by
    rw [hS_cl]
    exact y.2
  rcases Metric.mem_closure_iff.mp hy_cl ε hε with ⟨v, hvS, hdist⟩
  refine ⟨⟨v, hS_sub hvS⟩, ?_, hvS⟩
  rwa [Metric.mem_ball, Subtype.dist_eq, dist_comm]

/-! ### Small-norm simplex around zero in `V_π` -/

private lemma exists_pos_sol_one_add_perturbation {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (p₀ : ι → ℝ)
    (hP : ∀ j, ∑ i : ι, |P j i| ≤ (1 / 4 : ℝ))
    (hp₀ : ∀ j, |p₀ j| ≤ (1 / 4 : ℝ)) :
    ∃ μ : ι → ℝ, (∀ i, 0 < μ i) ∧ ∀ j, μ j + ∑ i : ι, P j i * μ i = 1 + p₀ j := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x j ↦ ∑ i : ι, P j i * x i
      map_add' := fun x y ↦ by
        ext j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext j
        simp [Finset.mul_sum, mul_left_comm] }
  have hT_norm : ∀ x : ι → ℝ, ‖T x‖ ≤ (1 / 4 : ℝ) * ‖x‖ := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |∑ i : ι, P j i * x i| ≤ ∑ i : ι, |P j i| * |x i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
      _ ≤ ∑ i : ι, |P j i| * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      _ = (∑ i : ι, |P j i|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 4 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right (hP j) (norm_nonneg x)
  let b : ι → ℝ := fun j ↦ 1 + p₀ j
  have hb_norm : ‖b‖ ≤ (5 / 4 : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    have hj := abs_le.mp (hp₀ j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let seq : ℕ → (ι → ℝ) := fun t ↦ Nat.rec b (fun _ s ↦ -T s) t
  have hseq_norm : ∀ t : ℕ, ‖seq t‖ ≤ (1 / 4 : ℝ) ^ t * ‖b‖ := by
    intro t
    induction t with
    | zero => simp [seq]
    | succ t ih =>
      calc
        ‖seq (t + 1)‖ = ‖-T (seq t)‖ := rfl
        _ = ‖T (seq t)‖ := norm_neg _
        _ ≤ (1 / 4 : ℝ) * ‖seq t‖ := hT_norm (seq t)
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ t * ‖b‖) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 4 : ℝ) ^ (t + 1) * ‖b‖ := by rw [pow_succ', mul_assoc]
  have hgeom : Summable (fun t : ℕ ↦ (1 / 4 : ℝ) ^ t * ‖b‖) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖b‖
  have hsum : Summable seq := Summable.of_norm_bounded hgeom hseq_norm
  let μ : ι → ℝ := ∑' t : ℕ, seq t
  have hcont : Continuous (fun x : ι → ℝ ↦ (-T) x) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hsub : (-T) y - (-T) x = -(T (y - x)) := by
      simp only [LinearMap.neg_apply, map_sub]
      abel
    rw [hsub, norm_neg]
    have hle := hT_norm (y - x)
    have hnn : 0 ≤ ‖y - x‖ := norm_nonneg _
    linarith
  have hmap : HasSum (fun t : ℕ ↦ (-T) (seq t)) ((-T) μ) :=
    hsum.hasSum.map (-T).toAddMonoidHom hcont
  have hshift : ∑' t : ℕ, seq (t + 1) = -T μ := hmap.tsum_eq
  have hμ_eq : μ = b - T μ := by
    calc
      μ = seq 0 + ∑' t : ℕ, seq (t + 1) := hsum.tsum_eq_zero_add
      _ = b + (-T μ) := by rw [hshift]; rfl
      _ = b - T μ := sub_eq_add_neg _ _
  have hμ_norm : ‖μ‖ ≤ (5 / 3 : ℝ) := by
    calc
      ‖μ‖ ≤ ∑' t : ℕ, ‖seq t‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' t : ℕ, ((1 / 4 : ℝ) ^ t * ‖b‖) :=
        hsum.norm.tsum_le_tsum hseq_norm hgeom
      _ = (∑' t : ℕ, (1 / 4 : ℝ) ^ t) * ‖b‖ := tsum_mul_right
      _ = (1 - (1 / 4 : ℝ))⁻¹ * ‖b‖ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ (4 / 3 : ℝ) * (5 / 4 : ℝ) := by linarith
      _ = (5 / 3 : ℝ) := by norm_num
  refine ⟨μ, ?_, ?_⟩
  · intro i
    have hTi : |(T μ) i| ≤ (5 / 12 : ℝ) := by
      calc
        |(T μ) i| ≤ ‖T μ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (T μ) i
        _ ≤ (1 / 4 : ℝ) * ‖μ‖ := hT_norm μ
        _ ≤ (1 / 4 : ℝ) * (5 / 3 : ℝ) := by linarith
        _ = (5 / 12 : ℝ) := by norm_num
    have hμi : μ i = 1 + p₀ i - (T μ) i := by
      have hi := congrFun hμ_eq i
      simpa [b] using hi
    have hp₀i := abs_le.mp (hp₀ i)
    have hTi' := abs_le.mp hTi
    linarith
  · intro j
    have hj := congrFun hμ_eq j
    simp only [Pi.sub_apply, b, T, LinearMap.coe_mk, AddHom.coe_mk] at hj
    linarith

private lemma exists_rat_basis_lift {n : ℕ} {π : EuclideanSpace ℝ (Fin n)} {I : Finset (Fin n)}
    {q : Fin n → Fin n → ℚ}
    (hV : (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ j ∉ I, x.ofLp j = ∑ i ∈ I, (q j i : ℝ) * x.ofLp i}) :
    ∃ (M : ℝ) (lift : (↥I → ℝ) → EuclideanSpace ℝ (Fin n)),
      0 < M ∧
        (∀ y : ↥I → ℝ, ∀ i : ↥I, (lift y).ofLp i.1 = y i) ∧
        (∀ y : ↥I → ℝ, lift y ∈ ratAnnihilatorSubspace π) ∧
        (∀ y : ↥I → ℝ, ‖lift y‖ ≤ ((n : ℝ) + 1) * M * ‖y‖) := by
  classical
  let M : ℝ := 1 + ∑ j : Fin n, ∑ i ∈ I, |(q j i : ℝ)|
  have hM_ge_one : 1 ≤ M := by
    have hnn : 0 ≤ ∑ j : Fin n, ∑ i ∈ I, |(q j i : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  let lift : (↥I → ℝ) → EuclideanSpace ℝ (Fin n) := fun y ↦
    WithLp.toLp 2 fun j ↦ if hj : j ∈ I then y ⟨j, hj⟩ else ∑ i : ↥I, (q j i.1 : ℝ) * y i
  refine ⟨M, lift, hM_pos, ?_, ?_, ?_⟩
  · intro y i
    simp [lift, i.2]
  · intro y
    change lift y ∈ (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n)))
    rw [hV, Set.mem_ofPred_eq]
    intro j hj
    simp only [lift, hj, ↓reduceDIte]
    rw [← Finset.sum_coe_sort I (fun i ↦ (q j i : ℝ) * (lift y).ofLp i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lift, i.2]
  · intro y
    have hcoord : ∀ j : Fin n, |(lift y).ofLp j| ≤ M * ‖y‖ := by
      intro j
      have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
      by_cases hj : j ∈ I
      · simp only [lift, hj, ↓reduceDIte]
        have hj_le : |y ⟨j, hj⟩| ≤ ‖y‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm y ⟨j, hj⟩
        exact hj_le.trans (by nlinarith)
      · simp only [lift, hj, ↓reduceDIte]
        have h1 :
            |∑ i : ↥I, (q j i.1 : ℝ) * y i| ≤ ∑ i : ↥I, |(q j i.1 : ℝ)| * ‖y‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
        rw [← Finset.sum_mul, Finset.sum_coe_sort I (fun i ↦ |(q j i : ℝ)|)] at h1
        have hsum_le_M : ∑ i ∈ I, |(q j i : ℝ)| ≤ M := by
          have hle_all :
              ∑ i ∈ I, |(q j i : ℝ)| ≤ ∑ j' : Fin n, ∑ i ∈ I, |(q j' i : ℝ)| :=
            Finset.single_le_sum (f := fun j' : Fin n ↦ ∑ i ∈ I, |(q j' i : ℝ)|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hsum_le_M hy_nn)
    have hle : ‖lift y‖ ≤ (n : ℝ) * (M * ‖y‖) := by
      refine (norm_toLp_le_sum_abs (lift y)).trans ?_
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j ↦ |(lift y).ofLp j|) (M * ‖y‖)
        (fun j _ ↦ hcoord j)
    have hy_nn : 0 ≤ M * ‖y‖ := mul_nonneg hM_pos.le (norm_nonneg y)
    nlinarith

private lemma exists_option_simplex_of_rat_basis {n : ℕ} (N₀ : ℕ)
    (π : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin n)} {q : Fin n → Fin n → ℚ}
    (hV : (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ j ∉ I, x.ofLp j = ∑ i ∈ I, (q j i : ℝ) * x.ofLp i})
    (hI : I.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ (c₀ : Fin n → ℤ) (m₀ : ℕ) (cI : ↥I → Fin n → ℤ) (mI : ↥I → ℕ) (μ : ↥I → ℝ),
      (∀ i, 0 < μ i) ∧
        N₀ < m₀ ∧
        (∀ i, N₀ < mI i) ∧
        WithLp.toLp 2 (fun j ↦ (c₀ j : ℝ)) - (m₀ : ℝ) • π ∈ ratAnnihilatorSubspace π ∧
        (∀ i, WithLp.toLp 2 (fun j ↦ (cI i j : ℝ)) - (mI i : ℝ) • π ∈
          ratAnnihilatorSubspace π) ∧
        ‖WithLp.toLp 2 (fun j ↦ (c₀ j : ℝ)) - (m₀ : ℝ) • π‖ ≤ r ∧
        (∀ i, ‖WithLp.toLp 2 (fun j ↦ (cI i j : ℝ)) - (mI i : ℝ) • π‖ ≤ r) ∧
        (WithLp.toLp 2 (fun j ↦ (c₀ j : ℝ)) - (m₀ : ℝ) • π) +
            ∑ i : ↥I, μ i • (WithLp.toLp 2 (fun j ↦ (cI i j : ℝ)) - (mI i : ℝ) • π) =
          0 := by
  classical
  let k : ℕ := I.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hI
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases exists_rat_basis_lift hV with ⟨M, lift, hM_pos, hlift_apply, hlift_mem, hlift_norm⟩
  let ρ : ℝ := r / (2 * ((n : ℝ) + 1) * M)
  have hρ_pos : 0 < ρ := by positivity
  let uI : ↥I → EuclideanSpace ℝ (Fin n) := fun i ↦
    lift (fun i' : ↥I ↦ if i' = i then ρ else 0)
  let u₀ : EuclideanSpace ℝ (Fin n) := lift (fun _ : ↥I ↦ -ρ)
  have huI_norm : ∀ i : ↥I, ‖uI i‖ ≤ r / 2 := by
    intro i
    have hy_le : ‖(fun i' : ↥I ↦ if i' = i then ρ else 0)‖ ≤ ρ := by
      refine (pi_norm_le_iff_of_nonneg hρ_pos.le).mpr fun i' ↦ ?_
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos hρ_pos, hρ_pos.le]
    have h1 := (hlift_norm _).trans (mul_le_mul_of_nonneg_left hy_le (by positivity))
    have h2 : ((n : ℝ) + 1) * M * ρ = r / 2 := by
      simp only [ρ]
      field_simp [hM_pos.ne', hn1_pos.ne']
    linarith
  have hu₀_norm : ‖u₀‖ ≤ r / 2 := by
    have hy_le : ‖(fun _ : ↥I ↦ -ρ)‖ ≤ ρ := by
      refine (pi_norm_le_iff_of_nonneg hρ_pos.le).mpr fun _ ↦ ?_
      simp [Real.norm_eq_abs, abs_of_pos hρ_pos]
    have h1 := (hlift_norm _).trans (mul_le_mul_of_nonneg_left hy_le (by positivity))
    have h2 : ((n : ℝ) + 1) * M * ρ = r / 2 := by
      simp only [ρ]
      field_simp [hM_pos.ne', hn1_pos.ne']
    linarith
  let η : ℝ := min (r / 2) (ρ / (4 * (k : ℝ)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_r2 : η ≤ r / 2 := min_le_left _ _
  have hη_le_ρ : η ≤ ρ / (4 * (k : ℝ)) := min_le_right _ _
  choose cI mI hmI_gt hvI_mem hvI_err using fun i : ↥I ↦
    exists_shift_approx_mem_ratAnnihilatorSubspace N₀ π (hlift_mem _) (ε := η) hη_pos (w := uI i)
  rcases exists_shift_approx_mem_ratAnnihilatorSubspace N₀ π (hlift_mem _) (ε := η) hη_pos
      (w := u₀) with ⟨c₀, m₀, hm₀_gt, hv₀_mem, hv₀_err⟩
  let vI : ↥I → EuclideanSpace ℝ (Fin n) := fun i ↦
    WithLp.toLp 2 (fun j ↦ (cI i j : ℝ)) - (mI i : ℝ) • π
  let v₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j ↦ (c₀ j : ℝ)) - (m₀ : ℝ) • π
  have hvI_norm : ∀ i : ↥I, ‖vI i‖ ≤ r := by
    intro i
    have htri : ‖vI i‖ ≤ ‖uI i‖ + ‖vI i - uI i‖ := norm_le_insert' (vI i) (uI i)
    have herr : ‖vI i - uI i‖ < η := hvI_err i
    linarith [huI_norm i]
  have hv₀_norm : ‖v₀‖ ≤ r := by
    have htri : ‖v₀‖ ≤ ‖u₀‖ + ‖v₀ - u₀‖ := norm_le_insert' v₀ u₀
    linarith [hu₀_norm]
  let P : ↥I → ↥I → ℝ := fun j i ↦ (vI i - uI i).ofLp j.1 / ρ
  let p₀ : ↥I → ℝ := fun j ↦ -(v₀ - u₀).ofLp j.1 / ρ
  have hP_entry : ∀ j i : ↥I, |P j i| ≤ 1 / (4 * (k : ℝ)) := by
    intro j i
    have hcoord_le : |(vI i - uI i).ofLp j.1| ≤ ‖vI i - uI i‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vI i - uI i) j.1
    have hlt : |(vI i - uI i).ofLp j.1| ≤ ρ / (4 * (k : ℝ)) :=
      (hcoord_le.trans (hvI_err i).le).trans hη_le_ρ
    simp only [P, abs_div, abs_of_pos hρ_pos]
    exact (div_le_div_of_nonneg_right hlt hρ_pos.le).trans_eq (by
      field_simp [hρ_pos.ne', hkR_pos.ne'])
  have hP_sum : ∀ j : ↥I, ∑ i : ↥I, |P j i| ≤ (1 / 4 : ℝ) := by
    intro j
    have h1 : ∑ i : ↥I, |P j i| ≤ (k : ℝ) * (1 / (4 * (k : ℝ))) := by
      simpa [k] using Finset.sum_le_card_nsmul Finset.univ (fun i : ↥I ↦ |P j i|)
        (1 / (4 * (k : ℝ))) (fun i _ ↦ hP_entry j i)
    have h2 : (k : ℝ) * (1 / (4 * (k : ℝ))) = (1 / 4 : ℝ) := by field_simp [hkR_pos.ne']
    linarith
  have hp₀_bound : ∀ j : ↥I, |p₀ j| ≤ (1 / 4 : ℝ) := by
    intro j
    have hcoord_le : |(v₀ - u₀).ofLp j.1| ≤ ‖v₀ - u₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v₀ - u₀) j.1
    have hlt : |(v₀ - u₀).ofLp j.1| ≤ ρ / (4 * (k : ℝ)) :=
      (hcoord_le.trans hv₀_err.le).trans hη_le_ρ
    have h1 : |p₀ j| ≤ 1 / (4 * (k : ℝ)) := by
      simp only [p₀, abs_div, abs_neg, abs_of_pos hρ_pos]
      exact (div_le_div_of_nonneg_right hlt hρ_pos.le).trans_eq (by
        field_simp [hρ_pos.ne', hkR_pos.ne'])
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have h2 : 1 / (4 * (k : ℝ)) ≤ (1 / 4 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact h1.trans h2
  rcases exists_pos_sol_one_add_perturbation P p₀ hP_sum hp₀_bound with ⟨μ, hμ_pos, hμ_eq⟩
  let z : EuclideanSpace ℝ (Fin n) := v₀ + ∑ i : ↥I, μ i • vI i
  have hz_mem : z ∈ ratAnnihilatorSubspace π :=
    (ratAnnihilatorSubspace π).add_mem hv₀_mem
      ((ratAnnihilatorSubspace π).sum_mem fun i _ ↦
        (ratAnnihilatorSubspace π).smul_mem (μ i) (hvI_mem i))
  have hz_I : ∀ j : ↥I, z.ofLp j.1 = 0 := by
    intro j
    have hvI_j : ∀ i : ↥I, (vI i).ofLp j.1 = ρ * ((if j = i then 1 else 0) + P j i) := by
      intro i
      have huij : (uI i).ofLp j.1 = if j = i then ρ else 0 := hlift_apply _ j
      simp only [P]
      rw [← sub_add_cancel ((vI i).ofLp j.1) ((uI i).ofLp j.1)]
      change (vI i - uI i).ofLp j.1 + (uI i).ofLp j.1 = _
      rw [huij]
      split_ifs <;> field_simp [hρ_pos.ne'] <;> ring
    have hv₀_j : v₀.ofLp j.1 = -ρ * (1 + p₀ j) := by
      have hu₀j : u₀.ofLp j.1 = -ρ := hlift_apply _ j
      simp only [p₀]
      rw [← sub_add_cancel (v₀.ofLp j.1) (u₀.ofLp j.1)]
      change (v₀ - u₀).ofLp j.1 + u₀.ofLp j.1 = _
      rw [hu₀j]
      field_simp [hρ_pos.ne']
      ring
    have hzj : z.ofLp j.1 = v₀.ofLp j.1 + ∑ i : ↥I, μ i * (vI i).ofLp j.1 := by
      simp [z, Finset.sum_apply]
    rw [hzj, hv₀_j]
    have hsum_j :
        ∑ i : ↥I, μ i * (vI i).ofLp j.1 = ρ * (μ j + ∑ i : ↥I, P j i * μ i) := by
      calc
        ∑ i : ↥I, μ i * (vI i).ofLp j.1
            = ∑ i : ↥I, (ρ * (if j = i then μ i else 0) + ρ * (P j i * μ i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hvI_j i]
              split_ifs <;> ring
        _ = ρ * ∑ i : ↥I, (if j = i then μ i else 0) + ρ * ∑ i : ↥I, P j i * μ i := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = ρ * (μ j + ∑ i : ↥I, P j i * μ i) := by simp [mul_add]
    rw [hsum_j, hμ_eq j]
    ring
  have hz_zero : z = 0 := by
    have hz_rel : ∀ j ∉ I, z.ofLp j = ∑ i ∈ I, (q j i : ℝ) * z.ofLp i := by
      have hmem : z ∈ (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) := hz_mem
      rwa [hV, Set.mem_ofPred_eq] at hmem
    ext j
    simp only [PiLp.zero_apply]
    by_cases hj : j ∈ I
    · exact hz_I ⟨j, hj⟩
    · rw [hz_rel j hj, ← Finset.sum_coe_sort I (fun i ↦ (q j i : ℝ) * z.ofLp i)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hz_I i, mul_zero]
  exact ⟨c₀, m₀, cI, mI, μ, hμ_pos, hm₀_gt, hmI_gt, hv₀_mem, hvI_mem, hv₀_norm, hvI_norm, hz_zero⟩

/-- For any `N₀ : ℕ`, any `π ∈ ℝⁿ`, and any radius `r > 0`, there exist finitely many shifted
integer vectors `c_l - m_l • π ∈ V_π` of norm at most `r` with `m_l > N₀` whose convex combination
equals `0`. -/
theorem exists_convex_comb_zero_ratAnnihilatorSubspace {n : ℕ} (N₀ : ℕ)
    (π : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (c : Fin (k + 1) → Fin n → ℤ) (m : Fin (k + 1) → ℕ) (w : Fin (k + 1) → ℝ),
      (∀ l, 0 ≤ w l) ∧
        ∑ l, w l = 1 ∧
        (∀ l, N₀ < m l) ∧
        (∀ l, WithLp.toLp 2 (fun j ↦ (c l j : ℝ)) - (m l : ℝ) • π ∈
          ratAnnihilatorSubspace π) ∧
        (∀ l, ‖WithLp.toLp 2 (fun j ↦ (c l j : ℝ)) - (m l : ℝ) • π‖ ≤ r) ∧
        ∑ l, w l • (WithLp.toLp 2 (fun j ↦ (c l j : ℝ)) - (m l : ℝ) • π) = 0 := by
  classical
  rcases exists_rat_basis_of_coords π with ⟨I, q₀, q, hlin, hdep⟩
  have hV := ratAnnihilatorSubspace_eq_of_rat_basis π I q₀ q hlin hdep
  by_cases hI : I.Nonempty
  · rcases exists_option_simplex_of_rat_basis N₀ π hV hI hr with
      ⟨c₀, m₀, cI, mI, μ, hμ_pos, hm₀_gt, hmI_gt, hv₀_mem, hvI_mem, hv₀_norm, hvI_norm, hz_zero⟩
    let k : ℕ := I.card
    have hcard : Fintype.card (Option ↥I) = k + 1 := by simp [k]
    let e : Fin (k + 1) ≃ Option ↥I := (Fintype.equivFinOfCardEq hcard).symm
    let Z : ℝ := 1 + ∑ i : ↥I, μ i
    have hZ_pos : 0 < Z := by
      have hsum_nn : 0 ≤ ∑ i : ↥I, μ i := Finset.sum_nonneg fun i _ ↦ (hμ_pos i).le
      linarith
    let c : Fin (k + 1) → Fin n → ℤ := fun l ↦ Option.elim (e l) c₀ cI
    let m : Fin (k + 1) → ℕ := fun l ↦ Option.elim (e l) m₀ mI
    let w : Fin (k + 1) → ℝ := fun l ↦ Option.elim (e l) (1 / Z) (fun i ↦ μ i / Z)
    refine ⟨k, c, m, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      dsimp only [w]
      cases e l with
      | none => exact div_nonneg zero_le_one hZ_pos.le
      | some i => exact div_nonneg (hμ_pos i).le hZ_pos.le
    · calc
        ∑ l : Fin (k + 1), w l
            = ∑ o : Option ↥I, Option.elim o (1 / Z) (fun i ↦ μ i / Z) :=
              Equiv.sum_comp e (fun o ↦ Option.elim o (1 / Z) (fun i ↦ μ i / Z))
        _ = 1 / Z + ∑ i : ↥I, μ i / Z := Fintype.sum_option _
        _ = (1 + ∑ i : ↥I, μ i) / Z := by rw [← Finset.sum_div, add_div]
        _ = 1 := div_self hZ_pos.ne'
    · intro l
      dsimp only [m]
      cases e l with
      | none => exact hm₀_gt
      | some i => exact hmI_gt i
    · intro l
      dsimp only [c, m]
      cases e l with
      | none => exact hv₀_mem
      | some i => exact hvI_mem i
    · intro l
      dsimp only [c, m]
      cases e l with
      | none => exact hv₀_norm
      | some i => exact hvI_norm i
    · let v₀ : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun j ↦ (c₀ j : ℝ)) - (m₀ : ℝ) • π
      let vI : ↥I → EuclideanSpace ℝ (Fin n) := fun i ↦
        WithLp.toLp 2 (fun j ↦ (cI i j : ℝ)) - (mI i : ℝ) • π
      have hsum_vec :
          ∑ l : Fin (k + 1),
              w l • (WithLp.toLp 2 (fun j ↦ (c l j : ℝ)) - (m l : ℝ) • π) =
            (1 / Z) • (v₀ + ∑ i : ↥I, μ i • vI i) := by
        calc
          ∑ l : Fin (k + 1),
                w l • (WithLp.toLp 2 (fun j ↦ (c l j : ℝ)) - (m l : ℝ) • π)
              = ∑ o : Option ↥I,
                  Option.elim o (1 / Z) (fun i ↦ μ i / Z) •
                    (WithLp.toLp 2 (fun j ↦ ((Option.elim o c₀ cI) j : ℝ)) -
                      ((Option.elim o m₀ mI : ℕ) : ℝ) • π) :=
                Equiv.sum_comp e fun o ↦
                  Option.elim o (1 / Z) (fun i ↦ μ i / Z) •
                    (WithLp.toLp 2 (fun j ↦ ((Option.elim o c₀ cI) j : ℝ)) -
                      ((Option.elim o m₀ mI : ℕ) : ℝ) • π)
          _ = (1 / Z) • v₀ + ∑ i : ↥I, (μ i / Z) • vI i := Fintype.sum_option _
          _ = (1 / Z) • v₀ + (1 / Z) • ∑ i : ↥I, μ i • vI i := by
                rw [Finset.smul_sum]
                refine congrArg ((1 / Z) • v₀ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
                rw [smul_smul, div_eq_inv_mul, one_div]
          _ = (1 / Z) • (v₀ + ∑ i : ↥I, μ i • vI i) := (smul_add (1 / Z) v₀ _).symm
      rw [hsum_vec, hz_zero, smul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    rcases exists_shift_approx_mem_ratAnnihilatorSubspace N₀ π
        (ratAnnihilatorSubspace π).zero_mem hr with ⟨c₀, m₀, hm₀_gt, hv₀_mem, _⟩
    have hv₀_zero : WithLp.toLp 2 (fun j ↦ (c₀ j : ℝ)) - (m₀ : ℝ) • π = 0 := by
      have hrel :
          ∀ j ∉ (∅ : Finset (Fin n)),
            (WithLp.toLp 2 (fun j' ↦ (c₀ j' : ℝ)) - (m₀ : ℝ) • π).ofLp j =
              ∑ i ∈ (∅ : Finset (Fin n)),
                (q j i : ℝ) *
                  (WithLp.toLp 2 (fun j' ↦ (c₀ j' : ℝ)) - (m₀ : ℝ) • π).ofLp i := by
        have hmem :
            WithLp.toLp 2 (fun j ↦ (c₀ j : ℝ)) - (m₀ : ℝ) • π ∈
              (ratAnnihilatorSubspace π : Set (EuclideanSpace ℝ (Fin n))) := hv₀_mem
        rwa [hV, Set.mem_ofPred_eq] at hmem
      ext j
      simpa using hrel j (Finset.notMem_empty j)
    refine ⟨0, fun _ ↦ c₀, fun _ ↦ m₀, fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      exact zero_le_one
    · simp
    · intro _
      exact hm₀_gt
    · intro _
      exact hv₀_mem
    · intro _
      rw [hv₀_zero, norm_zero]
      exact hr.le
    · simp [hv₀_zero]

end Papers.arxiv_2106_00295
