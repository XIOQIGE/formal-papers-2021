module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12172.BoundarySeriesSystem
public import Papers.arxiv_2103_12172.GridPotentialDefs

/-!
# Two-Subdomain Coupling, Supplemental System, and Unknown Elimination

Formalizes Section 3.3 (``) of North, Tsynkov, and Turkel
(`arXiv:2103.12172v1`) under standard Lean axioms:

* Block-diagonal two-subdomain matrix `twoDomainBlockMatrix` (``).
* Edgewise exterior Robin and generalized/standard interface jump series equivalences
  (``--``).
* Complete `(2|γ| + 8 M*) × 16 M*` matrix `twoDomainCompleteMatrix` (``).
* Bijective affine elimination (``) to `twoDomainReducedMatrix` of
  dimension `2|γ| × 8 M*` via `twoDomainCompleteReducedSolEquiv`.

## Main declarations

* `Papers.arxiv_2103_12172.exteriorEdges_twoSquareTiling`,
  `Papers.arxiv_2103_12172.twoDomainBlockMatrix`,
  `Papers.arxiv_2103_12172.twoDomainBlockRHS`,
  `Papers.arxiv_2103_12172.twoDomainRobinSeries_iff_coeffs`,
  `Papers.arxiv_2103_12172.twoDomainInterfaceSeries_iff_coeffs`,
  `Papers.arxiv_2103_12172.twoDomainGeneralJumpSeries_iff_coeffs`,
  `Papers.arxiv_2103_12172.twoDomainCompleteMatrix`,
  `Papers.arxiv_2103_12172.twoDomainCompleteRHS`,
  `Papers.arxiv_2103_12172.TwoDomainReducedCol`,
  `Papers.arxiv_2103_12172.card_twoDomainReducedCol`,
  `Papers.arxiv_2103_12172.twoDomainReducedMatrix`,
  `Papers.arxiv_2103_12172.twoDomainReducedRHS`,
  `Papers.arxiv_2103_12172.twoDomainLiftCoeffs`,
  `Papers.arxiv_2103_12172.twoDomainCompleteReducedSolEquiv`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  `` (lines 725--826), ``,
  ``, and ``.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2103_12172

open scoped SquareSide

/-! ### 3. Two-Subdomain Coupling (Section 3.3) -/

private lemma notMem_exteriorEdges_twoSquareTiling_iff (e : Fin 2 × SquareSide) :
    e ∉ exteriorEdges twoSquareTiling ↔ e = (0, .right) ∨ e = (1, .left) := by
  rw [← mem_interfaceEdges_iff_notMem_exteriorEdges, twoSquareTiling_interface_edges.1]; simp

/-- Explicit six-element exterior boundary edge set `B` of `twoSquareTiling`
(``, line 726). -/
theorem exteriorEdges_twoSquareTiling :
    exteriorEdges twoSquareTiling =
      {(0, .bottom), (0, .top), (0, .left), (1, .bottom), (1, .top), (1, .right)} := by
  ext ⟨i, s⟩; rw [← not_iff_not, notMem_exteriorEdges_twoSquareTiling_iff]
  fin_cases i <;> cases s <;> decide

/-- Two-subdomain block-diagonal BEP matrix $\mathrm{diag}(Q_1, Q_2)$ (``).
-/
def twoDomainBlockMatrix {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) :
    Matrix (R₁ ⊕ R₂) ((SquareSide × Fin 2 × Fin Mstar) ⊕ (SquareSide × Fin 2 × Fin Mstar)) ℂ :=
  Matrix.fromBlocks Q₁ 0 0 Q₂

/-- Definitional unfolding of `twoDomainBlockMatrix`. -/
theorem twoDomainBlockMatrix_def {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) :
    twoDomainBlockMatrix Q₁ Q₂ = Matrix.fromBlocks Q₁ 0 0 Q₂ := by rfl

/-- Concatenated two-subdomain right-hand side `[F₁; F₂]` (``). -/
def twoDomainBlockRHS {R₁ R₂ : Type*} (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ) : R₁ ⊕ R₂ → ℂ := Sum.elim F₁ F₂

/-- Definitional unfolding of `twoDomainBlockRHS`. -/
theorem twoDomainBlockRHS_def {R₁ R₂ : Type*} (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ) :
    twoDomainBlockRHS F₁ F₂ = Sum.elim F₁ F₂ := by rfl

/-- **Two-Subdomain Block-Diagonal Equivalence (``)**:
`twoDomainBlockMatrix Q₁ Q₂ *ᵥ Sum.elim c₁ c₂ = twoDomainBlockRHS F₁ F₂` holds iff
`Q₁ *ᵥ c₁ = F₁` and `Q₂ *ᵥ c₂ = F₂`. -/
theorem twoDomainBlockMatrix_mulVec_eq_iff {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ) (c₁ c₂ : SquareSide × Fin 2 × Fin Mstar → ℂ) :
    twoDomainBlockMatrix Q₁ Q₂ *ᵥ Sum.elim c₁ c₂ = twoDomainBlockRHS F₁ F₂ ↔
      Q₁ *ᵥ c₁ = F₁ ∧ Q₂ *ᵥ c₂ = F₂ := by
  rw [twoDomainBlockMatrix_def, twoDomainBlockRHS_def, Matrix.fromBlocks_mulVec,
    show Sum.elim c₁ c₂ ∘ Sum.inl = c₁ from rfl, show Sum.elim c₁ c₂ ∘ Sum.inr = c₂ from rfl,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  exact ⟨fun h ↦ ⟨funext fun x ↦ congr_fun h (Sum.inl x),
    funext fun y ↦ congr_fun h (Sum.inr y)⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma linear_comb_sum_eq {Mstar : ℕ} (ψ : ℕ → ℝ → ℂ) (a b : ℂ) (u v : Fin Mstar → ℂ)
    (t : ℝ) : a * (∑ m : Fin Mstar, u m * ψ m.1 t) + b * (∑ m : Fin Mstar, v m * ψ m.1 t) =
      ∑ m : Fin Mstar, (a * u m + b * v m) * ψ m.1 t := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exterior Robin Boundary Series-to-Coefficient Equivalence (``--
``, lines 748--764)**: for any `μ`-orthogonal family `ψ` with `w m ≠ 0`
(`m < Mstar`), the edgewise Robin series equations on `exteriorEdges twoSquareTiling` hold `μ`-a.e.
iff all `6 * Mstar` scalar Robin equations hold. -/
theorem twoDomainRobinSeries_iff_coeffs {μ : Measure ℝ} {ψ : ℕ → ℝ → ℂ} {w : ℕ → ℂ} {Mstar : ℕ}
    (h_int : ∀ m n : ℕ, Integrable (fun t ↦ ψ m t * starRingEnd ℂ (ψ n t)) μ)
    (h_orth : ∀ m n : ℕ, ∫ t, ψ m t * starRingEnd ℂ (ψ n t) ∂μ = if m = n then w m else 0)
    (hw : ∀ m < Mstar, w m ≠ 0) (α β : Fin 2 × SquareSide → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) (c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ) :
    (∀ e ∈ exteriorEdges twoSquareTiling,
      (fun t ↦ α e * (∑ m : Fin Mstar, c (e.1, e.2, 0, m) * ψ m.1 t) +
          β e * (∑ m : Fin Mstar, c (e.1, e.2, 1, m) * ψ m.1 t)) =ᵐ[μ]
        (fun t ↦ ∑ m : Fin Mstar, d e m * ψ m.1 t)) ↔
      ∀ e ∈ exteriorEdges twoSquareTiling, ∀ m : Fin Mstar,
        α e * c (e.1, e.2, 0, m) + β e * c (e.1, e.2, 1, m) = d e m := by
  simp_rw [linear_comb_sum_eq]
  refine ⟨fun h e he m ↦ congr_fun (eq_of_ae_eq_sum_orthogonal h_int h_orth hw (h e he)) m,
    fun h e he ↦ Filter.Eventually.of_forall fun t ↦ ?_⟩
  dsimp only; simp_rw [h e he]

/-- Pointwise Chebyshev specialization of `twoDomainRobinSeries_iff_coeffs` on `[-1, 1]`. -/
theorem twoDomainRobinSeries_chebyshevSideBasis_Icc_iff {Mstar : ℕ}
    (α β : Fin 2 × SquareSide → ℂ) (d : Fin 2 × SquareSide → Fin Mstar → ℂ)
    (c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ) :
    (∀ e ∈ exteriorEdges twoSquareTiling,
      Set.EqOn
        (fun t ↦ α e * (∑ m : Fin Mstar, c (e.1, e.2, 0, m) * chebyshevSideBasis m.1 t) +
          β e * (∑ m : Fin Mstar, c (e.1, e.2, 1, m) * chebyshevSideBasis m.1 t))
        (fun t ↦ ∑ m : Fin Mstar, d e m * chebyshevSideBasis m.1 t) (Set.Icc (-1) 1)) ↔
      ∀ e ∈ exteriorEdges twoSquareTiling, ∀ m : Fin Mstar,
        α e * c (e.1, e.2, 0, m) + β e * c (e.1, e.2, 1, m) = d e m := by
  simp_rw [linear_comb_sum_eq, eqOn_sum_chebyshevSideBasis_Icc_iff, funext_iff]

/-- **Generalized Jump Interface Series Equivalence (``, line 795)**:
for weights `a₀ b₀ a₁ b₁ : ℂ` and jump expansions `η₀ η₁`, the generalized interface series
equations across `(0, .right)` and `(1, .left)` hold `μ`-a.e. iff
`a₀ * c (0, .right, 0, m) + b₀ * c (1, .left, 0, m) = η₀ m` and
`a₁ * c (0, .right, 1, m) + b₁ * c (1, .left, 1, m) = η₁ m` for all `m`. -/
theorem twoDomainGeneralJumpSeries_iff_coeffs {μ : Measure ℝ} {ψ : ℕ → ℝ → ℂ} {w : ℕ → ℂ}
    {Mstar : ℕ} (h_int : ∀ m n : ℕ, Integrable (fun t ↦ ψ m t * starRingEnd ℂ (ψ n t)) μ)
    (h_orth : ∀ m n : ℕ, ∫ t, ψ m t * starRingEnd ℂ (ψ n t) ∂μ = if m = n then w m else 0)
    (hw : ∀ m < Mstar, w m ≠ 0) (a₀ b₀ a₁ b₁ : ℂ) (η₀ η₁ : Fin Mstar → ℂ)
    (c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ) :
    (((fun t ↦ a₀ * (∑ m : Fin Mstar, c (0, .right, 0, m) * ψ m.1 t) +
          b₀ * (∑ m : Fin Mstar, c (1, .left, 0, m) * ψ m.1 t)) =ᵐ[μ]
        (fun t ↦ ∑ m : Fin Mstar, η₀ m * ψ m.1 t)) ∧
      ((fun t ↦ a₁ * (∑ m : Fin Mstar, c (0, .right, 1, m) * ψ m.1 t) +
          b₁ * (∑ m : Fin Mstar, c (1, .left, 1, m) * ψ m.1 t)) =ᵐ[μ]
        (fun t ↦ ∑ m : Fin Mstar, η₁ m * ψ m.1 t))) ↔
      ∀ m : Fin Mstar,
        a₀ * c (0, .right, 0, m) + b₀ * c (1, .left, 0, m) = η₀ m ∧
          a₁ * c (0, .right, 1, m) + b₁ * c (1, .left, 1, m) = η₁ m := by
  simp_rw [linear_comb_sum_eq]
  refine ⟨fun ⟨hD, hN⟩ m ↦ ⟨congr_fun (eq_of_ae_eq_sum_orthogonal h_int h_orth hw hD) m,
    congr_fun (eq_of_ae_eq_sum_orthogonal h_int h_orth hw hN) m⟩, fun h ↦
    ⟨Filter.Eventually.of_forall fun t ↦ ?_, Filter.Eventually.of_forall fun t ↦ ?_⟩⟩
  · dsimp only; simp_rw [(h _).1]
  · dsimp only; simp_rw [(h _).2]

private lemma ae_eq_lin_zero_iff {μ : Measure ℝ} {ψ : ℕ → ℝ → ℂ} {Mstar : ℕ}
    {f g : ℝ → ℂ} {b : ℂ} (hb : b = -1 ∨ b = 1) :
    (f =ᵐ[μ] fun t ↦ b * (-g t)) ↔
      ((fun t ↦ 1 * f t + b * g t) =ᵐ[μ] fun t ↦ ∑ m : Fin Mstar, (0 : Fin Mstar → ℂ) m * ψ m.1 t)
    := by
  have hzero (t : ℝ) : (∑ m : Fin Mstar, (0 : Fin Mstar → ℂ) m * ψ m.1 t) = 0 := by simp
  rcases hb with rfl | rfl <;>
    exact ⟨fun h ↦ h.mono fun t ht ↦ by dsimp only at ht ⊢; rw [hzero]; linear_combination ht,
      fun h ↦ h.mono fun t ht ↦ by dsimp only at ht ⊢; rw [hzero] at ht; linear_combination ht⟩

/-- **Standard Continuity Interface Series Equivalence (``--
``, lines 775--790)**: specializing
`twoDomainGeneralJumpSeries_iff_coeffs` to `(1, -1, 1, 1, 0, 0)` shows that solution and
outward-normal flux continuity across `(0, .right)` and `(1, .left)` hold `μ`-a.e. iff
`c (0, .right, 0, m) - c (1, .left, 0, m) = 0` and `c (0, .right, 1, m) + c (1, .left, 1, m) = 0`.
-/
theorem twoDomainInterfaceSeries_iff_coeffs {μ : Measure ℝ} {ψ : ℕ → ℝ → ℂ} {w : ℕ → ℂ} {Mstar : ℕ}
    (h_int : ∀ m n : ℕ, Integrable (fun t ↦ ψ m t * starRingEnd ℂ (ψ n t)) μ)
    (h_orth : ∀ m n : ℕ, ∫ t, ψ m t * starRingEnd ℂ (ψ n t) ∂μ = if m = n then w m else 0)
    (hw : ∀ m < Mstar, w m ≠ 0) (c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ) :
    (((fun t ↦ ∑ m : Fin Mstar, c (0, .right, 0, m) * ψ m.1 t) =ᵐ[μ]
        (fun t ↦ ∑ m : Fin Mstar, c (1, .left, 0, m) * ψ m.1 t)) ∧
      ((fun t ↦ ∑ m : Fin Mstar, c (0, .right, 1, m) * ψ m.1 t) =ᵐ[μ]
        (fun t ↦ -∑ m : Fin Mstar, c (1, .left, 1, m) * ψ m.1 t))) ↔
      ∀ m : Fin Mstar,
        c (0, .right, 0, m) - c (1, .left, 0, m) = 0 ∧
          c (0, .right, 1, m) + c (1, .left, 1, m) = 0 := by
  have hspec := twoDomainGeneralJumpSeries_iff_coeffs h_int h_orth hw 1 (-1) 1 1 0 0 c
  have hD := ae_eq_lin_zero_iff (μ := μ) (ψ := ψ) (Mstar := Mstar)
    (f := fun t ↦ ∑ m : Fin Mstar, c (0, .right, 0, m) * ψ m.1 t)
    (g := fun t ↦ ∑ m : Fin Mstar, c (1, .left, 0, m) * ψ m.1 t) (b := -1) (Or.inl rfl)
  have hN := ae_eq_lin_zero_iff (μ := μ) (ψ := ψ) (Mstar := Mstar)
    (f := fun t ↦ ∑ m : Fin Mstar, c (0, .right, 1, m) * ψ m.1 t)
    (g := fun t ↦ ∑ m : Fin Mstar, c (1, .left, 1, m) * ψ m.1 t) (b := 1) (Or.inr rfl)
  simp only [neg_mul, one_mul, neg_neg] at hD hN
  simp only [one_mul, neg_mul] at hspec
  rw [hD, hN, hspec]; simp [sub_eq_add_neg]

/-- Pointwise Chebyshev specialization of `twoDomainInterfaceSeries_iff_coeffs` on `[-1, 1]`. -/
theorem twoDomainInterfaceSeries_chebyshevSideBasis_Icc_iff {Mstar : ℕ}
    (c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ) :
    (Set.EqOn (fun t ↦ ∑ m : Fin Mstar, c (0, .right, 0, m) * chebyshevSideBasis m.1 t)
        (fun t ↦ ∑ m : Fin Mstar, c (1, .left, 0, m) * chebyshevSideBasis m.1 t)
        (Set.Icc (-1) 1) ∧
      Set.EqOn (fun t ↦ ∑ m : Fin Mstar, c (0, .right, 1, m) * chebyshevSideBasis m.1 t)
        (fun t ↦ -∑ m : Fin Mstar, c (1, .left, 1, m) * chebyshevSideBasis m.1 t)
        (Set.Icc (-1) 1)) ↔
      ∀ m : Fin Mstar,
        c (0, .right, 0, m) - c (1, .left, 0, m) = 0 ∧
          c (0, .right, 1, m) + c (1, .left, 1, m) = 0 := by
  rw [show (fun t ↦ -∑ m : Fin Mstar, c (1, .left, 1, m) * chebyshevSideBasis m.1 t) =
    fun t ↦ ∑ m : Fin Mstar, (-c (1, .left, 1, m)) * chebyshevSideBasis m.1 t from
    funext fun _ ↦ by simp [Finset.sum_neg_distrib],
    eqOn_sum_chebyshevSideBasis_Icc_iff, eqOn_sum_chebyshevSideBasis_Icc_iff]
  simp only [funext_iff]
  exact ⟨fun ⟨hD, hN⟩ m ↦ ⟨sub_eq_zero.mpr (hD m), by linear_combination hN m⟩,
    fun h ↦ ⟨fun m ↦ sub_eq_zero.mp (h m).1, fun m ↦ by linear_combination (h m).2⟩⟩

/-- Canonical equivalence between `Fin 2 × SquareSide × Fin 2 × Fin Mstar` and the block-sum
column index of `twoDomainBlockMatrix`. -/
def twoDomainColSumEquiv (Mstar : ℕ) :
    (Fin 2 × SquareSide × Fin 2 × Fin Mstar) ≃
      ((SquareSide × Fin 2 × Fin Mstar) ⊕ (SquareSide × Fin 2 × Fin Mstar)) where
  toFun idx := if idx.1 = 0 then Sum.inl idx.2 else Sum.inr idx.2
  invFun s := Sum.elim (fun idx ↦ (0, idx)) (fun idx ↦ (1, idx)) s
  left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun s ↦ by cases s <;> rfl

/-- Explicit evaluation of `twoDomainColSumEquiv`. -/
@[simp]
theorem twoDomainColSumEquiv_apply (Mstar : ℕ) (idx : Fin 2 × SquareSide × Fin 2 × Fin Mstar) :
    twoDomainColSumEquiv Mstar idx = if idx.1 = 0 then Sum.inl idx.2 else Sum.inr idx.2 := by rfl

/-- Reduced `8 * Mstar` unknown/equation index type for the eliminated two-subdomain system
(`6 * Mstar` exterior edge modes plus `2 * Mstar` interface modes). -/
inductive TwoDomainReducedCol (Mstar : ℕ) : Type
  | exterior (e : ↥(exteriorEdges twoSquareTiling)) (m : Fin Mstar)
  | interface (kind : Fin 2) (m : Fin Mstar)
  deriving DecidableEq

/-- Canonical equivalence between `TwoDomainReducedCol Mstar` and the sum index type
`(↥(exteriorEdges twoSquareTiling) × Fin Mstar) ⊕ (Fin 2 × Fin Mstar)`. -/
def TwoDomainReducedCol.toSumEquiv (Mstar : ℕ) :
    TwoDomainReducedCol Mstar ≃
      (↥(exteriorEdges twoSquareTiling) × Fin Mstar) ⊕ (Fin 2 × Fin Mstar) where
  toFun
    | .exterior e m => Sum.inl (e, m)
    | .interface kind m => Sum.inr (kind, m)
  invFun
    | Sum.inl (e, m) => .exterior e m
    | Sum.inr (kind, m) => .interface kind m
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨e, m⟩ | ⟨kind, m⟩ <;> rfl

/-- Finite type instance for `TwoDomainReducedCol`. -/
scoped instance instFintypeTwoDomainReducedCol (Mstar : ℕ) : Fintype (TwoDomainReducedCol Mstar) :=
  Fintype.ofEquiv _ (TwoDomainReducedCol.toSumEquiv Mstar).symm

/-- Linear order instance for `TwoDomainReducedCol`. -/
noncomputable scoped instance instLinearOrderTwoDomainReducedCol (Mstar : ℕ) :
    LinearOrder (TwoDomainReducedCol Mstar) :=
  let toFin : TwoDomainReducedCol Mstar → Fin (8 * Mstar + 2 * Mstar)
    | .exterior e m => finSumFinEquiv (Sum.inl (finProdFinEquiv
        (finProdFinEquiv (e.1.1, SquareSide.toFin4Equiv e.1.2), m)))
    | .interface kind m => finSumFinEquiv (Sum.inr (finProdFinEquiv (kind, m)))
  LinearOrder.lift' toFin fun a b h ↦ by
    cases a <;> cases b <;> simp only [toFin, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, Prod.mk.injEq] at h
    · obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      exact congrArg (TwoDomainReducedCol.exterior · _) (Subtype.ext (Prod.ext h1 h2))
    · obtain ⟨rfl, rfl⟩ := h; rfl

/-- Exact `8 * Mstar` cardinality of `TwoDomainReducedCol Mstar`. -/
theorem card_twoDomainReducedCol (Mstar : ℕ) :
    Fintype.card (TwoDomainReducedCol Mstar) = 8 * Mstar := by
  rw [Fintype.card_congr (TwoDomainReducedCol.toSumEquiv Mstar)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    twoSquareTiling_edge_cards.1]; ring

/-- Complete augmented two-subdomain matrix $\overline{Q}$ of dimension
`(|γ₁| + |γ₂| + 8 * Mstar) × (16 * Mstar)` (``). -/
noncomputable def twoDomainCompleteMatrix {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) (α β : Fin 2 × SquareSide → ℂ) :
    Matrix ((R₁ ⊕ R₂) ⊕ TwoDomainReducedCol Mstar)
      (Fin 2 × SquareSide × Fin 2 × Fin Mstar) ℂ :=
  Matrix.of fun row col ↦ match row with
    | Sum.inl q => twoDomainBlockMatrix Q₁ Q₂ q (twoDomainColSumEquiv Mstar col)
    | Sum.inr (.exterior e m) =>
        if col = (e.1.1, e.1.2, 0, m) then α e.1
        else if col = (e.1.1, e.1.2, 1, m) then β e.1 else 0
    | Sum.inr (.interface kind m) =>
        if kind = 0 then
          if col = (0, .right, 0, m) then 1 else if col = (1, .left, 0, m) then -1 else 0
        else if col = (0, .right, 1, m) then 1 else if col = (1, .left, 1, m) then 1 else 0

/-- Entrywise specification of `twoDomainCompleteMatrix`. -/
theorem twoDomainCompleteMatrix_apply {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) (α β : Fin 2 × SquareSide → ℂ)
    (row : (R₁ ⊕ R₂) ⊕ TwoDomainReducedCol Mstar) (col : Fin 2 × SquareSide × Fin 2 × Fin Mstar) :
    twoDomainCompleteMatrix Q₁ Q₂ α β row col = match row with
      | Sum.inl q => twoDomainBlockMatrix Q₁ Q₂ q (twoDomainColSumEquiv Mstar col)
      | Sum.inr (.exterior e m) =>
          if col = (e.1.1, e.1.2, 0, m) then α e.1
          else if col = (e.1.1, e.1.2, 1, m) then β e.1 else 0
      | Sum.inr (.interface kind m) =>
          if kind = 0 then
            if col = (0, .right, 0, m) then 1 else if col = (1, .left, 0, m) then -1 else 0
          else
            if col = (0, .right, 1, m) then 1 else if col = (1, .left, 1, m) then 1 else 0 := by
  rfl

/-- Complete augmented two-subdomain right-hand side $\overline{F}$ (``). -/
def twoDomainCompleteRHS {R₁ R₂ : Type*} {Mstar : ℕ} (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) : (R₁ ⊕ R₂) ⊕ TwoDomainReducedCol Mstar → ℂ :=
  Sum.elim (twoDomainBlockRHS F₁ F₂) fun rcol ↦ match rcol with
    | .exterior e m => d e.1 m
    | .interface _ _ => 0

/-- Definitional unfolding of `twoDomainCompleteRHS`. -/
theorem twoDomainCompleteRHS_def {R₁ R₂ : Type*} {Mstar : ℕ} (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) :
    twoDomainCompleteRHS F₁ F₂ d =
      Sum.elim (twoDomainBlockRHS F₁ F₂) (fun rcol ↦ match rcol with
        | .exterior e m => d e.1 m
        | .interface _ _ => 0) := by rfl

/-- Exact `(2 * |γ| + 8 * Mstar) × (16 * Mstar)` dimensions of `twoDomainCompleteMatrix` on
congruent subdomain grids (``, line 812). -/
theorem twoDomainCompleteMatrix_dims {M N : ℕ} (G : SubdomainGridSets M N) (Mstar : ℕ) :
    Fintype.card ((↥G.gamma ⊕ ↥G.gamma) ⊕ TwoDomainReducedCol Mstar) =
      2 * G.gamma.card + 8 * Mstar ∧
    Fintype.card (Fin 2 × SquareSide × Fin 2 × Fin Mstar) = 16 * Mstar :=
  ⟨by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, card_twoDomainReducedCol]; ring,
   by simp only [Fintype.card_prod, Fintype.card_fin, SquareSide.card_squareSide]; ring⟩

private lemma sum_two_col_ite {α : Type*} [Fintype α] [DecidableEq α] {idx0 idx1 : α}
    (hne : idx0 ≠ idx1) (a b : ℂ) (c : α → ℂ) :
    (∑ col : α, (if col = idx0 then a else if col = idx1 then b else 0) * c col) =
      a * c idx0 + b * c idx1 := by
  have hpt (col : α) : (if col = idx0 then a else if col = idx1 then b else 0) * c col =
      (if col = idx0 then a * c idx0 else 0) + (if col = idx1 then b * c idx1 else 0) := by
    by_cases h0 : col = idx0
    · subst h0; simp [hne]
    · by_cases h1 : col = idx1 <;> simp [h0, h1, hne.symm]
  simp_rw [hpt, Finset.sum_add_distrib]; simp

private lemma twoDomainBlock_submatrix_mulVec {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ) :
    (twoDomainBlockMatrix Q₁ Q₂).submatrix id (twoDomainColSumEquiv Mstar) *ᵥ c =
      twoDomainBlockMatrix Q₁ Q₂ *ᵥ Sum.elim (fun idx ↦ c (0, idx)) (fun idx ↦ c (1, idx)) := by
  ext q; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← (twoDomainColSumEquiv Mstar).sum_comp]
  exact Finset.sum_congr rfl fun ⟨i, _⟩ _ ↦ by fin_cases i <;> rfl

/-- **Complete Two-Subdomain Linear System Equivalence (``)**:
`twoDomainCompleteMatrix Q₁ Q₂ α β *ᵥ c = twoDomainCompleteRHS F₁ F₂ d` holds iff `c` solves both
subdomain base systems, all `6 * Mstar` exterior Robin equations, and all `2 * Mstar` interface
continuity equations. -/
theorem twoDomainCompleteMatrix_mulVec_eq_iff {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ) (α β : Fin 2 × SquareSide → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) (c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ) :
    twoDomainCompleteMatrix Q₁ Q₂ α β *ᵥ c = twoDomainCompleteRHS F₁ F₂ d ↔
      (Q₁ *ᵥ (fun idx ↦ c (0, idx)) = F₁ ∧ Q₂ *ᵥ (fun idx ↦ c (1, idx)) = F₂) ∧
      (∀ e ∈ exteriorEdges twoSquareTiling, ∀ m : Fin Mstar,
        α e * c (e.1, e.2, 0, m) + β e * c (e.1, e.2, 1, m) = d e m) ∧
      (∀ m : Fin Mstar,
        c (0, .right, 0, m) - c (1, .left, 0, m) = 0 ∧
          c (0, .right, 1, m) + c (1, .left, 1, m) = 0) := by
  have hblk_row (q : R₁ ⊕ R₂) :
      (twoDomainCompleteMatrix Q₁ Q₂ α β *ᵥ c) (Sum.inl q) =
        (twoDomainBlockMatrix Q₁ Q₂ *ᵥ
          Sum.elim (fun idx ↦ c (0, idx)) (fun idx ↦ c (1, idx))) q := by
    rw [← twoDomainBlock_submatrix_mulVec]; rfl
  have hrob_row (e : ↥(exteriorEdges twoSquareTiling)) (m : Fin Mstar) :
      (twoDomainCompleteMatrix Q₁ Q₂ α β *ᵥ c) (Sum.inr (.exterior e m)) =
        α e.1 * c (e.1.1, e.1.2, 0, m) + β e.1 * c (e.1.1, e.1.2, 1, m) :=
    sum_two_col_ite (by simp) (α e.1) (β e.1) c
  have hint0_row (m : Fin Mstar) :
      (twoDomainCompleteMatrix Q₁ Q₂ α β *ᵥ c) (Sum.inr (.interface 0 m)) =
        c (0, .right, 0, m) - c (1, .left, 0, m) := by
    change (∑ col, (if col = ((0 : Fin 2), .right, (0 : Fin 2), m) then (1 : ℂ)
      else if col = ((1 : Fin 2), .left, (0 : Fin 2), m) then -1 else 0) * c col) = _
    rw [sum_two_col_ite (by simp) 1 (-1) c]; ring
  have hint1_row (m : Fin Mstar) :
      (twoDomainCompleteMatrix Q₁ Q₂ α β *ᵥ c) (Sum.inr (.interface 1 m)) =
        c (0, .right, 1, m) + c (1, .left, 1, m) := by
    change (∑ col, (if col = ((0 : Fin 2), .right, (1 : Fin 2), m) then (1 : ℂ)
      else if col = ((1 : Fin 2), .left, (1 : Fin 2), m) then 1 else 0) * c col) = _
    rw [sum_two_col_ite (by simp) 1 1 c]; ring
  rw [← twoDomainBlockMatrix_mulVec_eq_iff]
  refine ⟨fun h ↦ ⟨funext fun q ↦ ?_, fun e he m ↦ ?_, fun m ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · simpa [hblk_row, twoDomainCompleteRHS] using congr_fun h (Sum.inl q)
  · simpa [hrob_row ⟨e, he⟩ m, twoDomainCompleteRHS] using
      congr_fun h (Sum.inr (.exterior ⟨e, he⟩ m))
  · simpa [hint0_row m, twoDomainCompleteRHS] using congr_fun h (Sum.inr (.interface 0 m))
  · simpa [hint1_row m, twoDomainCompleteRHS] using congr_fun h (Sum.inr (.interface 1 m))
  · rintro ⟨hblk, hrob, hint⟩; ext row; rcases row with q | (⟨e, m⟩ | ⟨kind, m⟩)
    · simpa [hblk_row, twoDomainCompleteRHS] using congr_fun hblk q
    · simpa [hrob_row e m, twoDomainCompleteRHS] using hrob e.1 e.2 m
    · fin_cases kind
      · simpa [hint0_row m, twoDomainCompleteRHS] using (hint m).1
      · simpa [hint1_row m, twoDomainCompleteRHS] using (hint m).2

private noncomputable def twoDomainHomLift {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (c_red : TwoDomainReducedCol Mstar → ℂ) (idx : Fin 2 × SquareSide × Fin 2 × Fin Mstar) : ℂ := by
  classical
  exact if he : (idx.1, idx.2.1) ∈ exteriorEdges twoSquareTiling then
      if β (idx.1, idx.2.1) ≠ 0 then
        if idx.2.2.1 = 0 then c_red (.exterior ⟨(idx.1, idx.2.1), he⟩ idx.2.2.2)
        else -(α (idx.1, idx.2.1) / β (idx.1, idx.2.1)) *
          c_red (.exterior ⟨(idx.1, idx.2.1), he⟩ idx.2.2.2)
      else if idx.2.2.1 = 0 then 0 else c_red (.exterior ⟨(idx.1, idx.2.1), he⟩ idx.2.2.2)
    else if idx.1 = 0 then c_red (.interface idx.2.2.1 idx.2.2.2)
      else if idx.2.2.1 = 0 then c_red (.interface 0 idx.2.2.2) else -c_red (.interface 1 idx.2.2.2)

private noncomputable def twoDomainInhomLift {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ)
    (idx : Fin 2 × SquareSide × Fin 2 × Fin Mstar) : ℂ := by
  classical
  exact if (idx.1, idx.2.1) ∈ exteriorEdges twoSquareTiling then
      if β (idx.1, idx.2.1) ≠ 0 then
        if idx.2.2.1 = 0 then 0 else (1 / β (idx.1, idx.2.1)) * d (idx.1, idx.2.1) idx.2.2.2
      else if idx.2.2.1 = 0 then (1 / α (idx.1, idx.2.1)) * d (idx.1, idx.2.1) idx.2.2.2 else 0
    else 0

/-- Affine unknown-elimination lift reconstructing the full `16 * Mstar` two-subdomain coefficient
vector from the `8 * Mstar` reduced unknowns via `` and interface
continuity across `(0, .right)` and `(1, .left)`. -/
noncomputable def twoDomainLiftCoeffs {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) (c_red : TwoDomainReducedCol Mstar → ℂ) :
    Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ :=
  twoDomainHomLift α β c_red + twoDomainInhomLift α β d

/-- Explicit `` Robin elimination formula on exterior edges (`β e ≠ 0`). -/
theorem twoDomainLiftCoeffs_exterior_of_ne_zero {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) (c_red : TwoDomainReducedCol Mstar → ℂ)
    (e : ↥(exteriorEdges twoSquareTiling)) (hβ : β e.1 ≠ 0) (m : Fin Mstar) :
    twoDomainLiftCoeffs α β d c_red (e.1.1, e.1.2, 0, m) = c_red (.exterior e m) ∧
      twoDomainLiftCoeffs α β d c_red (e.1.1, e.1.2, 1, m) =
        (1 / β e.1) * d e.1 m - (α e.1 / β e.1) * c_red (.exterior e m) := by
  have he : (e.1.1, e.1.2) ∈ exteriorEdges twoSquareTiling := e.2
  simp only [twoDomainLiftCoeffs, Pi.add_apply, twoDomainHomLift, twoDomainInhomLift, he, hβ,
    ne_eq, not_false_eq_true, ↓reduceDIte, ↓reduceIte, one_ne_zero]
  exact ⟨by simp, by ring⟩

/-- Explicit Dirichlet elimination formula on exterior edges when `β e = 0`
(``, line 814). -/
theorem twoDomainLiftCoeffs_exterior_of_eq_zero {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) (c_red : TwoDomainReducedCol Mstar → ℂ)
    (e : ↥(exteriorEdges twoSquareTiling)) (hβ : β e.1 = 0) (m : Fin Mstar) :
    twoDomainLiftCoeffs α β d c_red (e.1.1, e.1.2, 0, m) = (1 / α e.1) * d e.1 m ∧
      twoDomainLiftCoeffs α β d c_red (e.1.1, e.1.2, 1, m) = c_red (.exterior e m) := by
  have he : (e.1.1, e.1.2) ∈ exteriorEdges twoSquareTiling := e.2
  simp [twoDomainLiftCoeffs, twoDomainHomLift, twoDomainInhomLift, he, hβ, one_ne_zero]

/-- Explicit interface continuity assignment of `twoDomainLiftCoeffs` across `(0, .right)` and
`(1, .left)` (``). -/
theorem twoDomainLiftCoeffs_interface {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) (c_red : TwoDomainReducedCol Mstar → ℂ)
    (m : Fin Mstar) :
    twoDomainLiftCoeffs α β d c_red (0, .right, 0, m) = c_red (.interface 0 m) ∧
      twoDomainLiftCoeffs α β d c_red (1, .left, 0, m) = c_red (.interface 0 m) ∧
      twoDomainLiftCoeffs α β d c_red (0, .right, 1, m) = c_red (.interface 1 m) ∧
      twoDomainLiftCoeffs α β d c_red (1, .left, 1, m) = -c_red (.interface 1 m) := by
  have hnot0 : ((0 : Fin 2), SquareSide.right) ∉ exteriorEdges twoSquareTiling :=
    (notMem_exteriorEdges_twoSquareTiling_iff _).mpr (Or.inl rfl)
  have hnot1 : ((1 : Fin 2), SquareSide.left) ∉ exteriorEdges twoSquareTiling :=
    (notMem_exteriorEdges_twoSquareTiling_iff _).mpr (Or.inr rfl)
  simp [twoDomainLiftCoeffs, twoDomainHomLift, twoDomainInhomLift, hnot0, hnot1, one_ne_zero]

/-- Eliminated `(|γ₁| + |γ₂|) × (8 * Mstar)` two-subdomain matrix obtained by substituting
`` and `` into `twoDomainBlockMatrix`
(``, lines 814--825). -/
noncomputable def twoDomainReducedMatrix {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) (α β : Fin 2 × SquareSide → ℂ) :
    Matrix (R₁ ⊕ R₂) (TwoDomainReducedCol Mstar) ℂ := by
  classical
  exact Matrix.of fun row rcol ↦
    ((twoDomainBlockMatrix Q₁ Q₂).submatrix id (twoDomainColSumEquiv Mstar) *ᵥ
      twoDomainHomLift α β (Pi.single rcol 1)) row

/-- Eliminated two-subdomain right-hand side vector after subtracting the inhomogeneous Robin
boundary contribution (``, lines 814--820). -/
noncomputable def twoDomainReducedRHS {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ)
    (α β : Fin 2 × SquareSide → ℂ) (d : Fin 2 × SquareSide → Fin Mstar → ℂ) : R₁ ⊕ R₂ → ℂ :=
  twoDomainBlockRHS F₁ F₂ -
    (twoDomainBlockMatrix Q₁ Q₂).submatrix id (twoDomainColSumEquiv Mstar) *ᵥ
      twoDomainInhomLift α β d

/-- Exact `(2 * |γ|) × (8 * Mstar)` dimensions of `twoDomainReducedMatrix` on congruent subdomain
grids (``, line 825). -/
theorem twoDomainReducedMatrix_dims {M N : ℕ} (G : SubdomainGridSets M N) (Mstar : ℕ) :
    Fintype.card (↥G.gamma ⊕ ↥G.gamma) = 2 * G.gamma.card ∧
      Fintype.card (TwoDomainReducedCol Mstar) = 8 * Mstar :=
  ⟨by rw [Fintype.card_sum, Fintype.card_coe]; ring, card_twoDomainReducedCol Mstar⟩

private lemma twoDomainHomLift_single_inl {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (e : ↥(exteriorEdges twoSquareTiling)) (m : Fin Mstar) :
    twoDomainHomLift α β (Pi.single (.exterior e m) 1) = fun col ↦
      if β e.1 ≠ 0 then
        if col = (e.1.1, e.1.2, 0, m) then 1
        else if col = (e.1.1, e.1.2, 1, m) then -(α e.1 / β e.1) else 0
      else if col = (e.1.1, e.1.2, 1, m) then 1 else 0 := by
  classical
  rcases e with ⟨⟨ei, es⟩, he_mem⟩
  ext ⟨i, s, k, m'⟩
  by_cases he : (i, s) ∈ exteriorEdges twoSquareTiling
  · by_cases his : (i, s) = (ei, es)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj his
      by_cases hβ : β (i, s) = 0 <;> fin_cases k <;> by_cases hm : m' = m <;>
        simp [twoDomainHomLift, he, hβ, hm]
    · have h2 : ¬(i = ei ∧ s = es) := fun ⟨a, b⟩ ↦ his (Prod.ext a b)
      have hne0 : (i, s, k, m') ≠ (ei, es, 0, m) := by rintro ⟨rfl, rfl, _, _⟩; exact his rfl
      have hne1 : (i, s, k, m') ≠ (ei, es, 1, m) := by rintro ⟨rfl, rfl, _, _⟩; exact his rfl
      by_cases hβ : β (ei, es) = 0 <;> by_cases hβ' : β (i, s) = 0 <;>
        simp [twoDomainHomLift, he, hβ, hβ', hne0, hne1, h2]
  · have his : (i, s) ≠ (ei, es) := fun h ↦ he (h ▸ he_mem)
    by_cases hβ : β (ei, es) = 0 <;>
      simp [twoDomainHomLift, he, hβ,
        show (i, s, k, m') ≠ (ei, es, 0, m) by rintro ⟨rfl, rfl, _, _⟩; exact his rfl,
        show (i, s, k, m') ≠ (ei, es, 1, m) by rintro ⟨rfl, rfl, _, _⟩; exact his rfl]

/-- **Exterior Column Combination Formula (``, lines 814--820)**:
in `twoDomainReducedMatrix`, an exterior column `.exterior e m` combines `Q^{(i,j,0)}_m -
(α / β) Q^{(i,j,1)}_m` when `β e.1 ≠ 0`, and retains `Q^{(i,j,1)}_m` when `β e.1 = 0`. -/
theorem twoDomainReducedMatrix_exterior_apply {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) (α β : Fin 2 × SquareSide → ℂ)
    (row : R₁ ⊕ R₂) (e : ↥(exteriorEdges twoSquareTiling)) (m : Fin Mstar) :
    twoDomainReducedMatrix Q₁ Q₂ α β row (.exterior e m) =
      if β e.1 ≠ 0 then
        twoDomainBlockMatrix Q₁ Q₂ row (twoDomainColSumEquiv Mstar (e.1.1, e.1.2, 0, m)) -
          (α e.1 / β e.1) *
            twoDomainBlockMatrix Q₁ Q₂ row (twoDomainColSumEquiv Mstar (e.1.1, e.1.2, 1, m))
      else twoDomainBlockMatrix Q₁ Q₂ row (twoDomainColSumEquiv Mstar (e.1.1, e.1.2, 1, m)) := by
  classical
  let Bcol := fun col ↦ twoDomainBlockMatrix Q₁ Q₂ row (twoDomainColSumEquiv Mstar col)
  change (∑ col, Bcol col * twoDomainHomLift α β (Pi.single (.exterior e m) 1) col) = _
  rw [twoDomainHomLift_single_inl]
  by_cases hβ : β e.1 = 0
  · simp [hβ, Bcol]
  · simp only [ne_eq, hβ, not_false_eq_true, ↓reduceIte]
    have hcomm : (∑ col, Bcol col * (if col = (e.1.1, e.1.2, 0, m) then 1
        else if col = (e.1.1, e.1.2, 1, m) then -(α e.1 / β e.1) else 0)) =
      ∑ col, (if col = (e.1.1, e.1.2, 0, m) then (1 : ℂ)
        else if col = (e.1.1, e.1.2, 1, m) then -(α e.1 / β e.1) else 0) * Bcol col :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, sum_two_col_ite (by simp) 1 (-(α e.1 / β e.1)) Bcol]; dsimp only [Bcol]; ring

private lemma twoDomainHomLift_single_inr {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (kind : Fin 2) (m : Fin Mstar) :
    twoDomainHomLift α β (Pi.single (.interface kind m) 1) = fun col ↦
      if col = (0, .right, kind, m) then 1
      else if col = (1, .left, kind, m) then (if kind = 0 then 1 else -1) else 0 := by
  classical
  ext ⟨i, s, k, m'⟩
  by_cases he : (i, s) ∈ exteriorEdges twoSquareTiling
  · have hne0 : (i, s, k, m') ≠ (0, .right, kind, m) := by
      rintro ⟨rfl, rfl, _, _⟩
      exact ((notMem_exteriorEdges_twoSquareTiling_iff _).mpr (Or.inl rfl)) he
    have hne1 : (i, s, k, m') ≠ (1, .left, kind, m) := by
      rintro ⟨rfl, rfl, _, _⟩
      exact ((notMem_exteriorEdges_twoSquareTiling_iff _).mpr (Or.inr rfl)) he
    simp [twoDomainHomLift, he, hne0, hne1]
  · rcases (notMem_exteriorEdges_twoSquareTiling_iff (i, s)).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases kind <;> fin_cases k <;> by_cases hm : m' = m <;>
      simp [twoDomainHomLift, he, hm]

/-- **Interface Column Sum and Difference Formula (``,
lines 822--823)**: in `twoDomainReducedMatrix`, column `.interface 0 m` equals
`Q^{(1,4,0)}_m + Q^{(2,3,0)}_m`, and `.interface 1 m` equals `Q^{(1,4,1)}_m - Q^{(2,3,1)}_m`.
Here the paper's 1-based side indices `(1, 2, 3, 4)` (top, bottom, left, right in Figures
`fig:gamma_decomp` / `2_square_labels.png`, with `(5..8)` on `Ω₂`) map `(1, 4)` and `(2, 3)` to
`((0 : Fin 2), .right)` (`Sum.inl (.right, ·, m)`) and `((1 : Fin 2), .left)`
(`Sum.inr (.left, ·, m)`) in `SquareSide`. -/
theorem twoDomainReducedMatrix_interface_apply {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (α β : Fin 2 × SquareSide → ℂ) (row : R₁ ⊕ R₂) (m : Fin Mstar) :
    twoDomainReducedMatrix Q₁ Q₂ α β row (.interface 0 m) =
        twoDomainBlockMatrix Q₁ Q₂ row (Sum.inl (.right, 0, m)) +
          twoDomainBlockMatrix Q₁ Q₂ row (Sum.inr (.left, 0, m)) ∧
      twoDomainReducedMatrix Q₁ Q₂ α β row (.interface 1 m) =
        twoDomainBlockMatrix Q₁ Q₂ row (Sum.inl (.right, 1, m)) -
          twoDomainBlockMatrix Q₁ Q₂ row (Sum.inr (.left, 1, m)) := by
  classical
  let Bcol := fun col ↦ twoDomainBlockMatrix Q₁ Q₂ row (twoDomainColSumEquiv Mstar col)
  refine ⟨?_, ?_⟩
  · change (∑ col, Bcol col * twoDomainHomLift α β (Pi.single (.interface 0 m) 1) col) = _
    rw [twoDomainHomLift_single_inr]
    rw [show (∑ col, Bcol col * (if col = (0, .right, 0, m) then 1
        else if col = (1, .left, 0, m) then (if (0 : Fin 2) = 0 then 1 else -1) else 0)) =
      ∑ col, (if col = (0, .right, 0, m) then (1 : ℂ)
        else if col = (1, .left, 0, m) then 1 else 0) * Bcol col from
      Finset.sum_congr rfl fun _ _ ↦ by simp only [↓reduceIte]; ring,
      sum_two_col_ite (by simp) 1 1 Bcol]; dsimp only [Bcol]; simp [one_mul]
  · change (∑ col, Bcol col * twoDomainHomLift α β (Pi.single (.interface 1 m) 1) col) = _
    rw [twoDomainHomLift_single_inr]
    rw [show (∑ col, Bcol col * (if col = (0, .right, 1, m) then 1
        else if col = (1, .left, 1, m) then (if (1 : Fin 2) = 0 then 1 else -1) else 0)) =
      ∑ col, (if col = (0, .right, 1, m) then (1 : ℂ)
        else if col = (1, .left, 1, m) then -1 else 0) * Bcol col from
      Finset.sum_congr rfl fun _ _ ↦ by simp only [one_ne_zero, ↓reduceIte]; ring,
      sum_two_col_ite (by simp) 1 (-1) Bcol]
    dsimp only [Bcol]; simp only [twoDomainColSumEquiv_apply, ↓reduceIte, one_ne_zero]; ring

private noncomputable def twoDomainProjectCoeffs {Mstar : ℕ} (β : Fin 2 × SquareSide → ℂ)
    (c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ) : TwoDomainReducedCol Mstar → ℂ := by
  classical
  exact fun rcol ↦ match rcol with
    | .exterior e m => if β e.1 ≠ 0 then c (e.1.1, e.1.2, 0, m) else c (e.1.1, e.1.2, 1, m)
    | .interface kind m => c (0, .right, kind, m)

private lemma twoDomainHomLift_linear {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (c_red : TwoDomainReducedCol Mstar → ℂ) :
    twoDomainHomLift α β c_red = ∑ rcol : TwoDomainReducedCol Mstar,
      c_red rcol • twoDomainHomLift α β (Pi.single rcol 1) := by
  classical
  ext idx; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [twoDomainHomLift]; split_ifs <;> simp [Pi.single_apply, eq_comm]; ring

private lemma twoDomainReducedMatrix_mulVec {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (α β : Fin 2 × SquareSide → ℂ) (c_red : TwoDomainReducedCol Mstar → ℂ) :
    twoDomainReducedMatrix Q₁ Q₂ α β *ᵥ c_red =
      (twoDomainBlockMatrix Q₁ Q₂).submatrix id (twoDomainColSumEquiv Mstar) *ᵥ
        twoDomainHomLift α β c_red := by
  classical
  let B := (twoDomainBlockMatrix Q₁ Q₂).submatrix id (twoDomainColSumEquiv Mstar)
  rw [twoDomainHomLift_linear α β c_red, Matrix.mulVec_sum]; ext row
  simp only [Matrix.mulVec, dotProduct, twoDomainReducedMatrix, Matrix.of_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun rcol _ ↦ ?_
  change (B *ᵥ twoDomainHomLift α β (Pi.single rcol 1)) row * c_red rcol =
    (B *ᵥ (c_red rcol • twoDomainHomLift α β (Pi.single rcol 1))) row
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma twoDomainProjectCoeffs_liftCoeffs {Mstar : ℕ} (α β : Fin 2 × SquareSide → ℂ)
    (d : Fin 2 × SquareSide → Fin Mstar → ℂ) (c_red : TwoDomainReducedCol Mstar → ℂ) :
    twoDomainProjectCoeffs β (twoDomainLiftCoeffs α β d c_red) = c_red := by
  classical
  ext rcol; rcases rcol with ⟨⟨e, he⟩, m⟩ | ⟨kind, m⟩
  · by_cases hβ : β e = 0 <;> simp [twoDomainProjectCoeffs, twoDomainLiftCoeffs,
      twoDomainHomLift, twoDomainInhomLift, he, hβ, one_ne_zero]
  · have hnot : ((0 : Fin 2), SquareSide.right) ∉ exteriorEdges twoSquareTiling :=
      (notMem_exteriorEdges_twoSquareTiling_iff _).mpr (Or.inl rfl)
    simp [twoDomainProjectCoeffs, twoDomainLiftCoeffs, twoDomainHomLift, twoDomainInhomLift, hnot]

private lemma twoDomainLiftCoeffs_Robin_and_interface {Mstar : ℕ}
    (α β : Fin 2 × SquareSide → ℂ) (d : Fin 2 × SquareSide → Fin Mstar → ℂ)
    (hrobin : ∀ e ∈ exteriorEdges twoSquareTiling, (α e, β e) ≠ (0, 0))
    (c_red : TwoDomainReducedCol Mstar → ℂ) :
    (∀ e ∈ exteriorEdges twoSquareTiling, ∀ m : Fin Mstar,
      α e * twoDomainLiftCoeffs α β d c_red (e.1, e.2, 0, m) +
        β e * twoDomainLiftCoeffs α β d c_red (e.1, e.2, 1, m) = d e m) ∧
    (∀ m : Fin Mstar,
      twoDomainLiftCoeffs α β d c_red (0, .right, 0, m) -
          twoDomainLiftCoeffs α β d c_red (1, .left, 0, m) = 0 ∧
        twoDomainLiftCoeffs α β d c_red (0, .right, 1, m) +
          twoDomainLiftCoeffs α β d c_red (1, .left, 1, m) = 0) := by
  refine ⟨fun e he m ↦ ?_, fun m ↦ ?_⟩
  · by_cases hβ : β e = 0
    · have hα : α e ≠ 0 := fun h0 ↦ hrobin e he (Prod.ext h0 hβ)
      obtain ⟨h0, h1⟩ := twoDomainLiftCoeffs_exterior_of_eq_zero α β d c_red ⟨e, he⟩ hβ m
      dsimp only at h0 h1; rw [h0, h1, hβ]; field_simp [hα]; ring
    · obtain ⟨h0, h1⟩ := twoDomainLiftCoeffs_exterior_of_ne_zero α β d c_red ⟨e, he⟩ hβ m
      dsimp only at h0 h1; rw [h0, h1]; field_simp [hβ]; ring
  · obtain ⟨h0, h1, h2, h3⟩ := twoDomainLiftCoeffs_interface α β d c_red m
    rw [h0, h1, h2, h3]; exact ⟨by ring, by ring⟩

private lemma twoDomainLiftCoeffs_projectCoeffs_of_supp {Mstar : ℕ}
    (α β : Fin 2 × SquareSide → ℂ) (d : Fin 2 × SquareSide → Fin Mstar → ℂ)
    (hrobin : ∀ e ∈ exteriorEdges twoSquareTiling, (α e, β e) ≠ (0, 0))
    {c : Fin 2 × SquareSide × Fin 2 × Fin Mstar → ℂ}
    (hrob : ∀ e ∈ exteriorEdges twoSquareTiling, ∀ m : Fin Mstar,
      α e * c (e.1, e.2, 0, m) + β e * c (e.1, e.2, 1, m) = d e m)
    (hint : ∀ m : Fin Mstar,
      c (0, .right, 0, m) - c (1, .left, 0, m) = 0 ∧
        c (0, .right, 1, m) + c (1, .left, 1, m) = 0) :
    twoDomainLiftCoeffs α β d (twoDomainProjectCoeffs β c) = c := by
  classical
  ext ⟨i, s, kind, m⟩
  by_cases he : (i, s) ∈ exteriorEdges twoSquareTiling
  · have hbc := hrob (i, s) he m
    by_cases hβ : β (i, s) = 0
    · have hα : α (i, s) ≠ 0 := fun h0 ↦ hrobin (i, s) he (Prod.ext h0 hβ)
      obtain ⟨h0, h1⟩ :=
        twoDomainLiftCoeffs_exterior_of_eq_zero α β d (twoDomainProjectCoeffs β c) ⟨(i, s), he⟩ hβ m
      dsimp only at h0 h1 hbc; fin_cases kind <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · rw [h0]; rw [hβ, zero_mul, add_zero] at hbc; rw [← hbc]; field_simp [hα]
      · rw [h1]; simp [twoDomainProjectCoeffs, hβ]
    · obtain ⟨h0, h1⟩ :=
        twoDomainLiftCoeffs_exterior_of_ne_zero α β d (twoDomainProjectCoeffs β c) ⟨(i, s), he⟩ hβ m
      dsimp only at h0 h1 hbc; fin_cases kind <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · rw [h0]; simp [twoDomainProjectCoeffs, hβ]
      · rw [h1]; simp only [twoDomainProjectCoeffs, ne_eq, hβ, not_false_eq_true, ↓reduceIte]
        rw [← hbc]; field_simp [hβ]; ring
  · obtain ⟨hD0, hD1, hN0, hN1⟩ :=
      twoDomainLiftCoeffs_interface α β d (twoDomainProjectCoeffs β c) m
    rcases (notMem_exteriorEdges_twoSquareTiling_iff (i, s)).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases kind <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · rw [hD0]; rfl
    · rw [hN0]; rfl
    · rw [hD1]; change c (0, .right, 0, m) = c (1, .left, 0, m); exact sub_eq_zero.mp (hint m).1
    · rw [hN1]; change -c (0, .right, 1, m) = c (1, .left, 1, m); linear_combination -(hint m).2

private lemma twoDomainCompleteMatrix_liftCoeffs_iff_reduced {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ)
    (α β : Fin 2 × SquareSide → ℂ) (d : Fin 2 × SquareSide → Fin Mstar → ℂ)
    (hrobin : ∀ e ∈ exteriorEdges twoSquareTiling, (α e, β e) ≠ (0, 0))
    (c_red : TwoDomainReducedCol Mstar → ℂ) :
    twoDomainCompleteMatrix Q₁ Q₂ α β *ᵥ twoDomainLiftCoeffs α β d c_red =
        twoDomainCompleteRHS F₁ F₂ d ↔
      twoDomainReducedMatrix Q₁ Q₂ α β *ᵥ c_red = twoDomainReducedRHS Q₁ Q₂ F₁ F₂ α β d := by
  obtain ⟨hrob, hint⟩ := twoDomainLiftCoeffs_Robin_and_interface α β d hrobin c_red
  rw [twoDomainCompleteMatrix_mulVec_eq_iff, ← twoDomainBlockMatrix_mulVec_eq_iff,
    ← twoDomainBlock_submatrix_mulVec, and_iff_left ⟨hrob, hint⟩, twoDomainLiftCoeffs,
    Matrix.mulVec_add, twoDomainReducedMatrix_mulVec, twoDomainReducedRHS]
  constructor <;> intro h <;> ext q <;>
    { have hq := congr_fun h q; simp only [Pi.add_apply, Pi.sub_apply] at hq ⊢
      linear_combination hq }

/-- **Exact Bijective Equivalence Between Complete and Eliminated Two-Subdomain Solutions
(``, ``, lines 807--826)**: whenever `(α e, β e) ≠
(0, 0)` on all six exterior edges, `twoDomainLiftCoeffs` and restriction to uneliminated coordinates
give a bijection between solutions of the complete `(2|γ| + 8 M*) × 16 M*` and eliminated
`2|γ| × 8 M*` systems. -/
noncomputable def twoDomainCompleteReducedSolEquiv {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ)
    (α β : Fin 2 × SquareSide → ℂ) (d : Fin 2 × SquareSide → Fin Mstar → ℂ)
    (hrobin : ∀ e ∈ exteriorEdges twoSquareTiling, (α e, β e) ≠ (0, 0)) :
    {c // twoDomainCompleteMatrix Q₁ Q₂ α β *ᵥ c = twoDomainCompleteRHS F₁ F₂ d} ≃
      {c_red // twoDomainReducedMatrix Q₁ Q₂ α β *ᵥ c_red =
        twoDomainReducedRHS Q₁ Q₂ F₁ F₂ α β d} where
  toFun c := ⟨twoDomainProjectCoeffs β c.1, by
    obtain ⟨_, hrob, hint⟩ := (twoDomainCompleteMatrix_mulVec_eq_iff Q₁ Q₂ F₁ F₂ α β d c.1).mp c.2
    rw [← twoDomainCompleteMatrix_liftCoeffs_iff_reduced Q₁ Q₂ F₁ F₂ α β d hrobin,
      twoDomainLiftCoeffs_projectCoeffs_of_supp α β d hrobin hrob hint]
    exact c.2⟩
  invFun c_red := ⟨twoDomainLiftCoeffs α β d c_red.1,
    (twoDomainCompleteMatrix_liftCoeffs_iff_reduced Q₁ Q₂ F₁ F₂ α β d hrobin c_red.1).mpr c_red.2⟩
  left_inv c := Subtype.ext <| by
    obtain ⟨_, hrob, hint⟩ := (twoDomainCompleteMatrix_mulVec_eq_iff Q₁ Q₂ F₁ F₂ α β d c.1).mp c.2
    exact twoDomainLiftCoeffs_projectCoeffs_of_supp α β d hrobin hrob hint
  right_inv c_red := Subtype.ext (twoDomainProjectCoeffs_liftCoeffs α β d c_red.1)

/-- Inverse of `twoDomainCompleteReducedSolEquiv` evaluates via `twoDomainLiftCoeffs`. -/
@[simp]
theorem twoDomainCompleteReducedSolEquiv_symm_coe {R₁ R₂ : Type*} {Mstar : ℕ}
    (Q₁ : Matrix R₁ (SquareSide × Fin 2 × Fin Mstar) ℂ)
    (Q₂ : Matrix R₂ (SquareSide × Fin 2 × Fin Mstar) ℂ) (F₁ : R₁ → ℂ) (F₂ : R₂ → ℂ)
    (α β : Fin 2 × SquareSide → ℂ) (d : Fin 2 × SquareSide → Fin Mstar → ℂ)
    (hrobin : ∀ e ∈ exteriorEdges twoSquareTiling, (α e, β e) ≠ (0, 0))
    (c_red : {c_red // twoDomainReducedMatrix Q₁ Q₂ α β *ᵥ c_red =
      twoDomainReducedRHS Q₁ Q₂ F₁ F₂ α β d}) :
    ((twoDomainCompleteReducedSolEquiv Q₁ Q₂ F₁ F₂ α β d hrobin).symm c_red).1 =
      twoDomainLiftCoeffs α β d c_red.1 := by rfl

end Papers.arxiv_2103_12172
