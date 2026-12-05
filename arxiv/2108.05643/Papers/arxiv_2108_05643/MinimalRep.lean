module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dereich, S. Kassing, "On minimal
   representations of shallow ReLU networks", arXiv:2108.05643 (v1),
   https://arxiv.org/abs/2108.05643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05643.StandardRep
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Classification of Minimal Shallow ReLU Representations: Cases (i) and (ii)

Formalizes minimal-width non-degeneracy, free neuron-permutation orbits `EffectiveModPerm`, and
Theorem 3.2(i)–(ii) (``, Eq. ``) together with non-representability
at width `n + 1` when `J(\mathfrak{m}) = \emptyset` for all `\mathfrak{m} \in \mathcal{N}`,
following Section 3 of Dereich and Kassing (`arXiv:2108.05643v1`) under standard Lean axioms.
Theorem 3.2(iii) and Remark 3.3 (`d_0 = 1`) are formalized in `MinimalRepCaseThree`.

## Main declarations

- `Papers.arxiv_2108_05643.isNonDegenerate_of_isMinimalWidth`,
  `Papers.arxiv_2108_05643.injective_breakline_orientation_of_isMinimalWidth`: minimal-width
  realizations are non-degenerate and have pairwise distinct `(breakline, orientation)` pairs.
- `Papers.arxiv_2108_05643.EffectiveTuple.perm`,
  `Papers.arxiv_2108_05643.EffectiveModPerm`,
  `Papers.arxiv_2108_05643.perm_eq_self_iff_of_isMinimalWidth`,
  `Papers.arxiv_2108_05643.effectiveRealizationEquivPermProd`: neuron-permutation action,
  quotient of realizing effective tuples modulo `Equiv.Perm (Fin d₁)`, and free-orbit splitting.
- `Papers.arxiv_2108_05643.breaklineNormalSet`,
  `Papers.arxiv_2108_05643.caseOneTuple`,
  `Papers.arxiv_2108_05643.minimalRepCaseOneEquiv`,
  `Papers.arxiv_2108_05643.minimalRep_case_one`,
  `Papers.arxiv_2108_05643.not_hasWidthRep_n_of_zeroSlopeOrientations_empty`: Theorem 3.2(i).
- `Papers.arxiv_2108_05643.caseTwoIndexSet`,
  `Papers.arxiv_2108_05643.caseTwoTuple`,
  `Papers.arxiv_2108_05643.minimalRepCaseTwoEquiv`,
  `Papers.arxiv_2108_05643.minimalRep_case_two`,
  `Papers.arxiv_2108_05643.not_hasWidthRep_succ_of_singleNormalOrientations_empty`:
  Theorem 3.2(ii) and width-`(n + 1)` impossibility under `∀ m ∈ \mathcal{N}, J(m) = \emptyset`.

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 3 (lines 483–559):
  - Theorem 3.2(i) (lines 486–489 & 510–517): `minimalRepCaseOneEquiv`, `minimalRep_case_one`.
  - Theorem 3.2(ii) (lines 490–496 & 518–558, Eq. ``): `minimalRepCaseTwoEquiv`,
    `minimalRep_case_two`, `not_hasWidthRep_succ_of_singleNormalOrientations_empty`.

## Formalization Notes

None.
-/

public section

open Function Module Set
open scoped InnerProductSpace

namespace Papers.arxiv_2108_05643

/-! ### Non-degeneracy and distinct `(breakline, orientation)` pairs of minimal networks -/

/-- Canonical unit-scale parameter network realizing an effective tuple `E`. -/
noncomputable def paramOfEffectiveTuple {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) : ParamSpace d₀ d₁ :=
  (fun j ↦ E.orientations j • E.normals j,
   fun j ↦ -E.orientations j * E.offsets j,
   E.kinks,
   E.outBias)

/-- The canonical parameter network `paramOfEffectiveTuple E` is non-degenerate. -/
theorem isNonDegenerate_paramOfEffectiveTuple {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    IsNonDegenerate (paramOfEffectiveTuple E) := by
  rw [isNonDegenerate_iff]
  intro j
  have hσ : E.orientations j ≠ 0 := by
    rcases E.orientations_mem j with h | h <;> simp [h]
  exact ⟨E.kinks_ne_zero j,
    smul_ne_zero hσ (O.ne_zero_of_mem_unitSphere (E.normals_mem j))⟩

@[simp]
theorem effectiveTupleOf_paramOfEffectiveTuple {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    effectiveTupleOf O (paramOfEffectiveTuple E) (isNonDegenerate_paramOfEffectiveTuple E) =
      E := by
  have hnd := isNonDegenerate_paramOfEffectiveTuple E
  have hnorm : ∀ j : Fin d₁, ‖(paramOfEffectiveTuple E).1 j‖ = 1 := fun j ↦ by
    have hσabs : |E.orientations j| = 1 := by
      rcases E.orientations_mem j with h | h <;> simp [h]
    change ‖E.orientations j • E.normals j‖ = 1
    rw [norm_smul, Real.norm_eq_abs, hσabs, one_mul,
      O.norm_eq_one_of_mem_unitSphere (E.normals_mem j)]
  have horient : ∀ j : Fin d₁, O.orient ((paramOfEffectiveTuple E).1 j) = E.orientations j :=
    fun j ↦ by
      have h1 : E.orientations j • E.normals j = (E.orientations j * 1) • E.normals j := by
        rw [mul_one]
      change O.orient (E.orientations j • E.normals j) = E.orientations j
      rw [h1]
      exact O.orient_smul_sign (E.orientations_mem j) zero_lt_one
        (O.mem_posSet_of_mem_unitSphere (E.normals_mem j))
  refine EffectiveTuple.ext ?_ ?_ ?_ ?_ (effectiveTupleOf_outBias O (paramOfEffectiveTuple E) hnd)
  · ext j : 1
    simp only [effectiveTupleOf_normals, OrientationCone.posNormal_def, hnorm j, horient j]
    change (E.orientations j / 1) • (E.orientations j • E.normals j) = E.normals j
    have hsq : E.orientations j * E.orientations j = 1 := by
      rcases E.orientations_mem j with h | h <;> simp [h]
    rw [div_one, smul_smul, hsq, one_smul]
  · ext j
    simp only [effectiveTupleOf_offsets, OrientationCone.offsetOf_def, hnorm j, horient j]
    change -(E.orientations j / 1) * (-E.orientations j * E.offsets j) = E.offsets j
    have hsq : E.orientations j * E.orientations j = 1 := by
      rcases E.orientations_mem j with h | h <;> simp [h]
    calc -(E.orientations j / 1) * (-E.orientations j * E.offsets j)
        = (E.orientations j * E.orientations j) * E.offsets j := by ring
      _ = E.offsets j := by rw [hsq, one_mul]
  · ext j
    simp only [effectiveTupleOf_kinks, hnorm j, one_mul]
    rfl
  · ext j
    simp only [effectiveTupleOf_orientations, horient j]

@[simp]
theorem response_paramOfEffectiveTuple {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    response (paramOfEffectiveTuple E) = effectiveTupleResponse E := by
  ext x
  rw [response_eq_effectiveTupleResponse O (paramOfEffectiveTuple E)
    (isNonDegenerate_paramOfEffectiveTuple E) x, effectiveTupleOf_paramOfEffectiveTuple E]

/-- Any effective tuple realizing `f` gives a parameter representation of `f` of the same width. -/
theorem hasWidthRep_of_effectiveTupleResponse {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} (E : EffectiveTuple O d₁) (hE : effectiveTupleResponse E = f) :
    HasWidthRep d₁ f :=
  hasWidthRep_iff.mpr ⟨paramOfEffectiveTuple E, (response_paramOfEffectiveTuple E).trans hE⟩

/-- Every minimal-width network realizing `f` is non-degenerate: any neuron with vanishing
incoming or outgoing weight contributes at most a constant that absorbs into `b^2`, yielding a
strictly smaller width. -/
theorem isNonDegenerate_of_isMinimalWidth {d₀ d₁ : ℕ} {f : InputSpace d₀ → ℝ}
    {W : ParamSpace d₀ d₁} (hMin : IsMinimalWidth d₁ f) (hW : response W = f) :
    IsNonDegenerate W := by
  by_contra hdeg
  rw [isNonDegenerate_iff] at hdeg
  have hex : ∃ j : Fin d₁, W.2.2.1 j = 0 ∨ W.1 j = 0 := by
    by_contra hall
    apply hdeg
    intro j
    exact ⟨fun h1 ↦ hall ⟨j, Or.inl h1⟩, fun h2 ↦ hall ⟨j, Or.inr h2⟩⟩
  obtain ⟨j₀, hj₀⟩ := hex
  cases d₁ with
  | zero => exact Fin.elim0 j₀
  | succ m =>
    let c₀ : ℝ := W.2.2.1 j₀ * Real.relu (W.2.1 j₀)
    let W' : ParamSpace d₀ m :=
      (fun k ↦ W.1 (j₀.succAbove k),
       fun k ↦ W.2.1 (j₀.succAbove k),
       fun k ↦ W.2.2.1 (j₀.succAbove k),
       W.2.2.2 + c₀)
    have hresp : response W' = f := by
      rw [← hW]
      ext x
      rw [response_apply, response_apply,
        Fin.sum_univ_succAbove (fun j ↦ W.2.2.1 j * Real.relu (⟪W.1 j, x⟫_ℝ + W.2.1 j)) j₀]
      have hj₀_val : W.2.2.1 j₀ * Real.relu (⟪W.1 j₀, x⟫_ℝ + W.2.1 j₀) = c₀ := by
        rcases hj₀ with hw2 | hw1
        · simp [c₀, hw2]
        · simp [c₀, hw1]
      rw [hj₀_val]
      dsimp only [W']
      ring
    exact (isMinimalWidth_iff.mp hMin).2 m (Nat.lt_succ_self m) (hasWidthRep_iff.mpr ⟨W', hresp⟩)

/-- In any minimal-width effective tuple `E` realizing `f`, distinct neurons cannot share both
the same breakline and the same orientation (line 540 & line 616). -/
theorem injective_breakline_orientation_of_isMinimalWidth {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} (hMin : IsMinimalWidth d₁ f) (E : EffectiveTuple O d₁)
    (hE : effectiveTupleResponse E = f) :
    Function.Injective (fun j : Fin d₁ ↦ (E.breakline j, E.orientations j)) := by
  classical
  intro i₁ i₂ hEq
  by_contra hne
  cases d₁ with
  | zero => exact Fin.elim0 i₁
  | succ m =>
    have hi₁_mem : i₁ ∈ Set.range (Fin.succAboveOrderEmb i₂) := by
      rw [Fin.range_succAboveOrderEmb]
      exact hne
    obtain ⟨k₁, hk₁⟩ := hi₁_mem
    have hk₁' : i₂.succAbove k₁ = i₁ := hk₁
    let W' : ParamSpace d₀ m :=
      (fun k ↦ E.orientations (i₂.succAbove k) • E.normals (i₂.succAbove k),
       fun k ↦ -E.orientations (i₂.succAbove k) * E.offsets (i₂.succAbove k),
       fun k ↦ if k = k₁ then E.kinks i₁ + E.kinks i₂ else E.kinks (i₂.succAbove k),
       E.outBias)
    have hB_eq : E.breakline i₁ = E.breakline i₂ := congrArg Prod.fst hEq
    rw [EffectiveTuple.breakline_apply, EffectiveTuple.breakline_apply] at hB_eq
    have hn_eq : E.normals i₁ = E.normals i₂ := congrArg Prod.fst hB_eq
    have ho_eq : E.offsets i₁ = E.offsets i₂ := congrArg Prod.snd hB_eq
    have hσ_eq : E.orientations i₁ = E.orientations i₂ := congrArg Prod.snd hEq
    have hresp : response W' = f := by
      rw [← hE]
      ext x
      rw [response_apply, effectiveTupleResponse_apply, effectiveResponse_apply]
      let term : Fin (m + 1) → ℝ :=
        fun j ↦ E.kinks j * Real.relu (E.orientations j * (⟪E.normals j, x⟫_ℝ - E.offsets j))
      have harg : ∀ k : Fin m,
          ⟪W'.1 k, x⟫_ℝ + W'.2.1 k =
            E.orientations (i₂.succAbove k) *
              (⟪E.normals (i₂.succAbove k), x⟫_ℝ - E.offsets (i₂.succAbove k)) := fun k ↦ by
        dsimp only [W']
        rw [real_inner_smul_left]
        ring
      have hsum_W' : (∑ k : Fin m, W'.2.2.1 k * Real.relu (⟪W'.1 k, x⟫_ℝ + W'.2.1 k)) =
          term i₂ + ∑ k : Fin m, term (i₂.succAbove k) := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun k ↦ W'.2.2.1 k * Real.relu (⟪W'.1 k, x⟫_ℝ + W'.2.1 k)) (Finset.mem_univ k₁)]
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ term (i₂.succAbove k))
          (Finset.mem_univ k₁)]
        have hrest : (∑ k ∈ Finset.univ.erase k₁,
            W'.2.2.1 k * Real.relu (⟪W'.1 k, x⟫_ℝ + W'.2.1 k)) =
            ∑ k ∈ Finset.univ.erase k₁, term (i₂.succAbove k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkk₁ : k ≠ k₁ := (Finset.mem_erase.mp hk).1
          rw [harg k]
          dsimp only [W', term]
          simp only [hkk₁, ↓reduceIte]
        have hk₁_term : W'.2.2.1 k₁ * Real.relu (⟪W'.1 k₁, x⟫_ℝ + W'.2.1 k₁) =
            term i₂ + term (i₂.succAbove k₁) := by
          rw [harg k₁]
          dsimp only [W', term]
          simp only [↓reduceIte, hk₁']
          rw [add_mul, hn_eq, ho_eq, hσ_eq]
          ring
        rw [hrest, hk₁_term]
        ring
      change E.outBias + ∑ k : Fin m, W'.2.2.1 k * Real.relu (⟪W'.1 k, x⟫_ℝ + W'.2.1 k) =
        E.outBias + ∑ j : Fin (m + 1), term j
      rw [hsum_W', Fin.sum_univ_succAbove term i₂]
    exact (isMinimalWidth_iff.mp hMin).2 m (Nat.lt_succ_self m) (hasWidthRep_iff.mpr ⟨W', hresp⟩)

/-! ### Neuron permutation action and quotient `EffectiveModPerm` -/

/-- Reindexing the neurons of an effective tuple `E` by a permutation `π : Equiv.Perm (Fin d₁)`. -/
def EffectiveTuple.perm {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) : EffectiveTuple O d₁ where
  normals j := E.normals (π j)
  normals_mem j := E.normals_mem (π j)
  offsets j := E.offsets (π j)
  kinks j := E.kinks (π j)
  kinks_ne_zero j := E.kinks_ne_zero (π j)
  orientations j := E.orientations (π j)
  orientations_mem j := E.orientations_mem (π j)
  outBias := E.outBias

@[simp]
theorem EffectiveTuple.perm_normals {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) (j : Fin d₁) :
    (E.perm π).normals j = E.normals (π j) :=
  by rfl

@[simp]
theorem EffectiveTuple.perm_offsets {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) (j : Fin d₁) :
    (E.perm π).offsets j = E.offsets (π j) :=
  by rfl

@[simp]
theorem EffectiveTuple.perm_kinks {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) (j : Fin d₁) :
    (E.perm π).kinks j = E.kinks (π j) :=
  by rfl

@[simp]
theorem EffectiveTuple.perm_orientations {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) (j : Fin d₁) :
    (E.perm π).orientations j = E.orientations (π j) :=
  by rfl

@[simp]
theorem EffectiveTuple.perm_outBias {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) :
    (E.perm π).outBias = E.outBias :=
  by rfl

/-- Permuting neurons commutes with taking the `j`-th breakline. -/
theorem EffectiveTuple.perm_breakline {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) (j : Fin d₁) :
    (E.perm π).breakline j = E.breakline (π j) := by
  simp only [EffectiveTuple.breakline_apply, EffectiveTuple.perm_normals,
    EffectiveTuple.perm_offsets]

@[simp]
theorem EffectiveTuple.perm_one {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    E.perm 1 = E := by
  ext <;> rfl

/-- Composition law for neuron permutations on effective tuples. -/
theorem EffectiveTuple.perm_perm {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π₁ π₂ : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) :
    (E.perm π₁).perm π₂ = E.perm (π₁ * π₂) := by
  ext <;> rfl

@[simp]
theorem EffectiveTuple.perm_symm {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) :
    (E.perm π).perm π.symm = E := by
  rw [EffectiveTuple.perm_perm, ← Equiv.Perm.inv_def, mul_inv_cancel, EffectiveTuple.perm_one]

@[simp]
theorem EffectiveTuple.symm_perm {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) :
    (E.perm π.symm).perm π = E := by
  rw [EffectiveTuple.perm_perm, ← Equiv.Perm.inv_def, inv_mul_cancel, EffectiveTuple.perm_one]

/-- Left `MulAction` of `Equiv.Perm (Fin d₁)` on `EffectiveTuple O d₁` via `π • E = E.perm π⁻¹`. -/
instance EffectiveTuple.instMulActionPerm {d₀ d₁ : ℕ} {O : OrientationCone d₀} :
    MulAction (Equiv.Perm (Fin d₁)) (EffectiveTuple O d₁) where
  smul π E := E.perm π.symm
  one_smul E := EffectiveTuple.perm_one E
  mul_smul π₁ π₂ E := by
    change E.perm (π₁ * π₂).symm = (E.perm π₂.symm).perm π₁.symm
    rw [EffectiveTuple.perm_perm]
    rfl

/-- Permuting hidden neurons preserves the effective realization function. -/
@[simp]
theorem effectiveTupleResponse_perm {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) :
    effectiveTupleResponse (E.perm π) = effectiveTupleResponse E := by
  ext x
  simp only [effectiveTupleResponse_apply, effectiveResponse_apply, EffectiveTuple.perm_outBias,
    EffectiveTuple.perm_kinks, EffectiveTuple.perm_orientations, EffectiveTuple.perm_normals,
    EffectiveTuple.perm_offsets]
  congr 1
  exact Equiv.sum_comp π fun j ↦
    E.kinks j * Real.relu (E.orientations j * (⟪E.normals j, x⟫_ℝ - E.offsets j))

/-- Equivalence relation on `{E : EffectiveTuple O d₁ // effectiveTupleResponse E = f}` identifying
effective tuples that differ by a permutation of hidden neurons. -/
def effectiveRealizationSetoid {d₀ : ℕ} (O : OrientationCone d₀) (d₁ : ℕ)
    (f : InputSpace d₀ → ℝ) : Setoid {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f} where
  r x y := ∃ π : Equiv.Perm (Fin d₁), y.1 = x.1.perm π
  iseqv :=
    { refl := fun x ↦ ⟨1, (EffectiveTuple.perm_one x.1).symm⟩
      symm := by
        rintro x y ⟨π, hπ⟩
        exact ⟨π.symm, by rw [hπ, EffectiveTuple.perm_symm]⟩
      trans := by
        rintro x y z ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩
        exact ⟨π₁ * π₂, by rw [hπ₂, hπ₁, EffectiveTuple.perm_perm]⟩ }

/-- Quotient of all effective tuples `E ∈ \mathcal{E}_{d_1}` having response `f` modulo neuron
permutation `Equiv.Perm (Fin d₁)` (Theorem 3.2, lines 486, 493, 498). -/
def EffectiveModPerm {d₀ : ℕ} (O : OrientationCone d₀) (d₁ : ℕ)
    (f : InputSpace d₀ → ℝ) : Type :=
  Quotient (effectiveRealizationSetoid O d₁ f)

/-- Projection of a realizing effective tuple into `EffectiveModPerm O d₁ f`. -/
def EffectiveModPerm.mk {d₀ d₁ : ℕ} {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ}
    (x : {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f}) :
    EffectiveModPerm O d₁ f :=
  Quotient.mk (effectiveRealizationSetoid O d₁ f) x

theorem EffectiveModPerm.mk_eq_mk_iff {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ}
    {x y : {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f}} :
    EffectiveModPerm.mk x = EffectiveModPerm.mk y ↔
      ∃ π : Equiv.Perm (Fin d₁), y.1 = x.1.perm π :=
  Quotient.eq

/-- Every class in `EffectiveModPerm O d₁ f` is represented by a realizing effective tuple. -/
theorem EffectiveModPerm.exists_rep {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} (q : EffectiveModPerm O d₁ f) :
    ∃ x : {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f},
      EffectiveModPerm.mk x = q :=
  Quotient.inductionOn q fun x ↦ ⟨x, rfl⟩

/-- Free action of `Equiv.Perm (Fin d₁)` on minimal-width effective tuples: `E.perm π = E ↔ π = 1`.
-/
theorem perm_eq_self_iff_of_isMinimalWidth {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} (hMin : IsMinimalWidth d₁ f)
    (E : EffectiveTuple O d₁) (hE : effectiveTupleResponse E = f)
    (π : Equiv.Perm (Fin d₁)) :
    E.perm π = E ↔ π = 1 := by
  refine ⟨fun hEq ↦ ?_, fun h1 ↦ by rw [h1, EffectiveTuple.perm_one]⟩
  have hinj := injective_breakline_orientation_of_isMinimalWidth hMin E hE
  refine Equiv.ext fun j ↦ hinj ?_
  have hB : E.breakline (π j) = E.breakline j := by
    rw [← EffectiveTuple.perm_breakline, hEq]
  have hσ : E.orientations (π j) = E.orientations j := by
    rw [← EffectiveTuple.perm_orientations, hEq]
  exact Prod.ext hB hσ

/-- Injectivity of the orbit map `π ↦ E.perm π` at minimal width. -/
theorem perm_injective_of_isMinimalWidth {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} (hMin : IsMinimalWidth d₁ f)
    (E : EffectiveTuple O d₁) (hE : effectiveTupleResponse E = f) :
    Function.Injective (fun π : Equiv.Perm (Fin d₁) ↦ E.perm π) := by
  intro π₁ π₂ hEq
  dsimp only at hEq
  have h1 : E.perm (π₁ * π₂.symm) = E := by
    rw [← EffectiveTuple.perm_perm, hEq, EffectiveTuple.perm_symm]
  have hmul := (perm_eq_self_iff_of_isMinimalWidth hMin E hE (π₁ * π₂.symm)).mp h1
  rw [← Equiv.Perm.inv_def] at hmul
  exact mul_inv_eq_one.mp hmul

/-- When `d₁` is the minimal width of `f`, any equivalence `EffectiveModPerm O d₁ f ≃ α` lifts via
orbit freeness to a bijection `Equiv.Perm (Fin d₁) × α ≃ {E // effectiveTupleResponse E = f}`. -/
noncomputable def effectiveRealizationEquivPermProd {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} (hMin : IsMinimalWidth d₁ f) {α : Type*}
    (e : EffectiveModPerm O d₁ f ≃ α) :
    Equiv.Perm (Fin d₁) × α ≃ {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f} := by
  classical
  let sec : α → {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f} :=
    fun a ↦ Quotient.out (s := effectiveRealizationSetoid O d₁ f) (e.symm a)
  have hsec : ∀ a : α, EffectiveModPerm.mk (sec a) = e.symm a :=
    fun a ↦ Quotient.out_eq (e.symm a)
  let toF : Equiv.Perm (Fin d₁) × α → {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f} :=
    fun p ↦ ⟨(sec p.2).1.perm p.1, by rw [effectiveTupleResponse_perm, (sec p.2).2]⟩
  have hinj : Function.Injective toF := by
    rintro ⟨π₁, a₁⟩ ⟨π₂, a₂⟩ hEq
    have hE : (sec a₁).1.perm π₁ = (sec a₂).1.perm π₂ := congrArg Subtype.val hEq
    have hrel : EffectiveModPerm.mk (sec a₁) = EffectiveModPerm.mk (sec a₂) := by
      rw [EffectiveModPerm.mk_eq_mk_iff]
      refine ⟨π₁ * π₂.symm, ?_⟩
      rw [← EffectiveTuple.perm_perm, hE, EffectiveTuple.perm_symm]
    rw [hsec a₁, hsec a₂] at hrel
    have ha : a₁ = a₂ := e.symm.injective hrel
    subst ha
    have hπ : π₁ = π₂ :=
      perm_injective_of_isMinimalWidth hMin (sec a₁).1 (sec a₁).2 hE
    exact Prod.ext hπ rfl
  have hsurj : Function.Surjective toF := by
    intro x
    let a : α := e (EffectiveModPerm.mk x)
    have hmk : EffectiveModPerm.mk (sec a) = EffectiveModPerm.mk x := by
      rw [hsec a, Equiv.symm_apply_apply]
    obtain ⟨π, hπ⟩ := EffectiveModPerm.mk_eq_mk_iff.mp hmk
    exact ⟨(π, a), Subtype.ext hπ.symm⟩
  exact Equiv.ofBijective toF ⟨hinj, hsurj⟩

/-! ### Breakline normal set and shared structural lemmas for Theorem 3.2 -/

/-- Set `\mathcal{N} = \{\mathfrak{n}_1, \dots, \mathfrak{n}_n\}` of breakline unit normals of a
standard representation `S : Fin n → Breakline d₀` (line 469). -/
def breaklineNormalSet {d₀ n : ℕ} (S : Fin n → Breakline d₀) : Set (InputSpace d₀) :=
  Set.range fun j ↦ (S j).1

@[simp]
theorem mem_breaklineNormalSet_iff {d₀ n : ℕ} {S : Fin n → Breakline d₀} {m : InputSpace d₀} :
    m ∈ breaklineNormalSet S ↔ ∃ j : Fin n, (S j).1 = m :=
  by rfl

/-- Two affine functions on `InputSpace d₀` agree everywhere iff their slopes and biases agree. -/
theorem affine_eq_iff {d₀ : ℕ} {a₁ a₂ : InputSpace d₀} {b₁ b₂ : ℝ} :
    (∀ x : InputSpace d₀, ⟪a₁, x⟫_ℝ + b₁ = ⟪a₂, x⟫_ℝ + b₂) ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ x ↦ by rw [ha, hb]⟩
  have hb : b₁ = b₂ := by simpa using h 0
  refine ⟨?_, hb⟩
  have hdiff : ∀ x : InputSpace d₀, ⟪a₁ - a₂, x⟫_ℝ = 0 := fun x ↦ by
    have hx := h x
    rw [hb] at hx
    rw [inner_sub_left]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff (a₁ - a₂)))

/-- Opposite-orientation ReLU pair identity:
`dPos * (t)_+ + dNeg * (-t)_+ = (dPos + dNeg) * (t)_+ - dNeg * t`. -/
theorem relu_pos_add_neg (dPos dNeg t : ℝ) :
    dPos * Real.relu (1 * t) + dNeg * Real.relu (-1 * t) =
      (dPos + dNeg) * Real.relu t - dNeg * t := by
  rw [one_mul, neg_one_mul]
  have h := congrArg (fun u ↦ dNeg * u) (relu_sub_relu_neg t)
  linarith

/-- Effective-kink sum identity for any effective tuple `E` realizing `f`. -/
theorem sum_kinks_eq_stdBreaklineKink {d₀ d₁ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (E : EffectiveTuple O d₁) (hE : effectiveTupleResponse E = f) (B : Breakline d₀) :
    (∑ j : Fin d₁, if E.breakline j = B then E.kinks j else 0) = stdBreaklineKink S Δ B := by
  classical
  let W := paramOfEffectiveTuple E
  have hW_nd := isNonDegenerate_paramOfEffectiveTuple E
  have hW_resp : response W = f := (response_paramOfEffectiveTuple E).trans hE
  have haff : IsAffineFunc (fun x ↦ response W x - f x) := by
    have hz : (fun x ↦ response W x - f x) = fun _ ↦ 0 := by ext x; rw [hW_resp, sub_self]
    rw [hz]; exact isAffineFunc_const 0
  have hk := (agrees_up_to_affine_iff_effectiveKink O hStd W).mp haff B
  rw [effectiveKink_eq_sum_effectiveTupleOf O W hW_nd B,
    effectiveTupleOf_paramOfEffectiveTuple E] at hk
  exact hk

/-- Multiplicity of breakline `B` among the neurons of `E` (invariant under `perm`). -/
noncomputable def breaklineMult {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (B : Breakline d₀) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin d₁ ↦ E.breakline j = B).card

/-- Finset-cardinality formula for `breaklineMult`. -/
theorem breaklineMult_eq_card_filter {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (B : Breakline d₀)
    [DecidablePred fun j : Fin d₁ ↦ E.breakline j = B] :
    breaklineMult E B = (Finset.univ.filter fun j : Fin d₁ ↦ E.breakline j = B).card := by
  dsimp only [breaklineMult]
  congr 2

/-- Permuting neurons preserves breakline multiplicity. -/
theorem breaklineMult_perm {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (π : Equiv.Perm (Fin d₁)) (E : EffectiveTuple O d₁) (B : Breakline d₀) :
    breaklineMult (E.perm π) B = breaklineMult E B := by
  classical
  simp only [breaklineMult, EffectiveTuple.perm_breakline]
  refine Finset.card_bij (fun j _ ↦ π j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ hEq
    exact π.injective hEq
  · intro j hj
    exact ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hj).2⟩, π.apply_symm_apply j⟩

/-- Extending an injection `g : Fin n → Fin (n + k)` to a permutation `π` of `Fin (n + k)` with
`π (Fin.castAdd k i) = g i`. -/
noncomputable def extendInjToPerm {n k : ℕ} (g : Fin n → Fin (n + k))
    (hg : Function.Injective g) : Equiv.Perm (Fin (n + k)) := by
  classical
  let A : Finset (Fin (n + k)) := Finset.univ.image g
  have hcardA : A.card = n := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  have hcardAc : Aᶜ.card = k := by
    rw [Finset.card_compl, Fintype.card_fin, hcardA, Nat.add_sub_cancel_left]
  let eAc : Fin k ≃ {j : Fin (n + k) // j ∈ Aᶜ} := (Finset.equivFinOfCardEq hcardAc).symm
  let f : Fin (n + k) → Fin (n + k) := Fin.addCases g fun l ↦ (eAc l).1
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hEq
    refine Fin.addCases (m := n) (n := k)
      (motive := fun u₁ ↦ f u₁ = f u₂ → u₁ = u₂)
      (fun i₁ ↦ Fin.addCases (m := n) (n := k)
        (motive := fun u₂ ↦ f (Fin.castAdd k i₁) = f u₂ → Fin.castAdd k i₁ = u₂)
        (fun i₂ h ↦ by
          simp only [f, Fin.addCases_left] at h
          exact congrArg (Fin.castAdd k) (hg h))
        (fun l₂ h ↦ by
          simp only [f, Fin.addCases_left, Fin.addCases_right] at h
          have hmem : (eAc l₂).1 ∈ A := h ▸ Finset.mem_image_of_mem g (Finset.mem_univ i₁)
          exact False.elim ((Finset.mem_compl.mp (eAc l₂).2) hmem)) u₂)
      (fun l₁ ↦ Fin.addCases (m := n) (n := k)
        (motive := fun u₂ ↦ f (Fin.natAdd n l₁) = f u₂ → Fin.natAdd n l₁ = u₂)
        (fun i₂ h ↦ by
          simp only [f, Fin.addCases_left, Fin.addCases_right] at h
          have hmem : (eAc l₁).1 ∈ A := h.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ i₂)
          exact False.elim ((Finset.mem_compl.mp (eAc l₁).2) hmem))
        (fun l₂ h ↦ by
          simp only [f, Fin.addCases_right] at h
          exact congrArg (Fin.natAdd n) (eAc.injective (Subtype.ext h))) u₂) u₁ hEq
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

/-- Value of `extendInjToPerm g hg` on `Fin.castAdd k i` equals `g i`. -/
theorem extendInjToPerm_castAdd {n k : ℕ} (g : Fin n → Fin (n + k))
    (hg : Function.Injective g) (i : Fin n) :
    extendInjToPerm g hg (Fin.castAdd k i) = g i := by
  classical
  simp only [extendInjToPerm, Equiv.ofBijective_apply, Fin.addCases_left]

/-- Scalar coefficient `\delta_\sigma` such that `v = \langle m, v \rangle m` when
`v \in \mathbb{R} m` and `\|m\| = 1`. -/
theorem eq_smul_of_mem_span_unit {d₀ : ℕ} {O : OrientationCone d₀}
    {v m : InputSpace d₀} (hm : m ∈ O.unitSphere) (hv : v ∈ Submodule.span ℝ {m}) :
    v = ⟪m, v⟫_ℝ • m := by
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hinner : ⟪m, c • m⟫_ℝ = c := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      O.norm_eq_one_of_mem_unitSphere hm, one_pow, mul_one]
  rw [hinner]

/-! ### Theorem 3.2(i): Case `J ≠ ∅` (minimal width `n`) -/

/-- Effective tuple with `n` neurons constructed from `σ ∈ zeroSlopeOrientations` (line 514). -/
noncomputable def caseOneTuple {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) : EffectiveTuple O n where
  normals j := (S j).1
  normals_mem j := hStd.normals_mem j
  offsets j := (S j).2
  kinks := Δ
  kinks_ne_zero := hStd.kinks_ne_zero
  orientations := σ.1
  orientations_mem := isOrientationVec_iff.mp (mem_zeroSlopeOrientations_iff.mp σ.2).1
  outBias := flippedBias (fun j ↦ (S j).2) Δ b σ.1

@[simp]
theorem caseOneTuple_normals {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) (j : Fin n) :
    (caseOneTuple hStd σ).normals j = (S j).1 := by
  rfl

@[simp]
theorem caseOneTuple_offsets {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) (j : Fin n) :
    (caseOneTuple hStd σ).offsets j = (S j).2 := by
  rfl

/-- Breakline of neuron `j` in `caseOneTuple hStd σ` equals `S j`. -/
theorem caseOneTuple_breakline {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) (j : Fin n) :
    (caseOneTuple hStd σ).breakline j = S j := by
  rw [EffectiveTuple.breakline_apply, caseOneTuple_normals, caseOneTuple_offsets]

@[simp]
theorem caseOneTuple_kinks {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) (j : Fin n) :
    (caseOneTuple hStd σ).kinks j = Δ j := by
  rfl

@[simp]
theorem caseOneTuple_orientations {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) (j : Fin n) :
    (caseOneTuple hStd σ).orientations j = σ.1 j := by
  rfl

@[simp]
theorem caseOneTuple_outBias {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) :
    (caseOneTuple hStd σ).outBias = flippedBias (fun j ↦ (S j).2) Δ b σ.1 := by
  rfl

/-- The `n`-neuron effective tuple `caseOneTuple hStd σ` realizes `f`. -/
theorem effectiveTupleResponse_caseOneTuple {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) :
    effectiveTupleResponse (caseOneTuple hStd σ) = f := by
  ext x
  have hσ := mem_zeroSlopeOrientations_iff.mp σ.2
  have hflip := stdRep_orientation_flip hStd hσ.1 x
  rw [hflip, hσ.2, inner_zero_left, add_zero]
  simp only [effectiveTupleResponse_apply, effectiveResponse_apply, caseOneTuple_outBias,
    caseOneTuple_kinks, caseOneTuple_orientations, caseOneTuple_normals, caseOneTuple_offsets,
    zero_add]
  ring

/-- Any width-`n` effective tuple realizing `f` yields an orientation vector in `J` after
aligning its `n` neurons with `S`. -/
theorem caseOne_exists_perm {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (E : EffectiveTuple O n) (hE : effectiveTupleResponse E = f) :
    ∃ (σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) (π : Equiv.Perm (Fin n)),
      E = (caseOneTuple hStd σ).perm π := by
  classical
  have hex : ∀ i : Fin n, ∃ j : Fin n, E.breakline j = S i := fun i ↦ by
    have hk := sum_kinks_eq_stdBreaklineKink hStd E hE (S i)
    rw [stdBreaklineKink_apply_eq hStd.injective_breaklines Δ i] at hk
    have hne : (∑ j : Fin n, if E.breakline j = S i then E.kinks j else 0) ≠ 0 := by
      rw [hk]; exact hStd.kinks_ne_zero i
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hj with hB
    · exact ⟨j, hB⟩
    · exact False.elim (hj rfl)
  choose g hg using hex
  have hg_inj : Function.Injective g := fun i₁ i₂ hEq ↦
    hStd.injective_breaklines ((hg i₁).symm.trans (by rw [hEq]; exact hg i₂))
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let E' : EffectiveTuple O n := E.perm π
  have hE'_resp : effectiveTupleResponse E' = f := by
    rw [effectiveTupleResponse_perm, hE]
  have hE'_B : ∀ i : Fin n, E'.breakline i = S i := fun i ↦ by
    dsimp only [E']
    rw [EffectiveTuple.perm_breakline]
    exact hg i
  have hE'_n : ∀ i : Fin n, E'.normals i = (S i).1 := fun i ↦ by
    have hb := hE'_B i; rw [EffectiveTuple.breakline_apply] at hb; exact congrArg Prod.fst hb
  have hE'_o : ∀ i : Fin n, E'.offsets i = (S i).2 := fun i ↦ by
    have hb := hE'_B i; rw [EffectiveTuple.breakline_apply] at hb; exact congrArg Prod.snd hb
  have hE'_Δ : ∀ i : Fin n, E'.kinks i = Δ i := fun i ↦ by
    have hk := sum_kinks_eq_stdBreaklineKink hStd E' hE'_resp (S i)
    rw [stdBreaklineKink_apply_eq hStd.injective_breaklines Δ i] at hk
    rw [Finset.sum_eq_single i] at hk
    · rw [hE'_B i] at hk; simpa using hk
    · intro j _ hji
      have hne : E'.breakline j ≠ S i := by
        rw [hE'_B j]; exact fun h ↦ hji (hStd.injective_breaklines h)
      simp only [hne, ↓reduceIte]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hE'_σ : IsOrientationVec E'.orientations :=
    isOrientationVec_iff.mpr E'.orientations_mem
  have haff : ∀ x : InputSpace d₀,
      ⟪flippedSlope (fun j ↦ (S j).1) Δ a E'.orientations, x⟫_ℝ +
        flippedBias (fun j ↦ (S j).2) Δ b E'.orientations =
      ⟪(0 : InputSpace d₀), x⟫_ℝ + E'.outBias := fun x ↦ by
    have h1 := stdRep_orientation_flip hStd hE'_σ x
    have h2 : f x = effectiveTupleResponse E' x := congrFun hE'_resp.symm x
    have h3 : effectiveTupleResponse E' x =
        effectiveResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ E'.orientations 0 x +
          E'.outBias := by
      simp only [effectiveTupleResponse_apply, effectiveResponse_apply, zero_add]
      have hsum :
          (∑ j : Fin n,
            E'.kinks j * Real.relu (E'.orientations j * (⟪E'.normals j, x⟫_ℝ - E'.offsets j))) =
          ∑ j : Fin n,
            Δ j * Real.relu (E'.orientations j * (⟪(S j).1, x⟫_ℝ - (S j).2)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hE'_Δ j, hE'_n j, hE'_o j]
      rw [hsum]; ring
    rw [h2, h3] at h1
    simp only [inner_zero_left, zero_add]
    linarith
  have haff' := affine_eq_iff.mp haff
  have hσ_mem : E'.orientations ∈ zeroSlopeOrientations (fun j ↦ (S j).1) Δ a :=
    mem_zeroSlopeOrientations_iff.mpr ⟨hE'_σ, haff'.1⟩
  let σSub : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a := ⟨E'.orientations, hσ_mem⟩
  have hE'_eq : E' = caseOneTuple hStd σSub :=
    EffectiveTuple.ext (funext hE'_n) (funext hE'_o) (funext hE'_Δ) rfl haff'.2.symm
  refine ⟨σSub, π.symm, ?_⟩
  rw [← hE'_eq, EffectiveTuple.perm_symm]

/-- Explicit bijection of Theorem 3.2(i) between `EffectiveModPerm O n f` and `J` (line 488). -/
noncomputable def minimalRepCaseOneEquiv {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b) :
    EffectiveModPerm O n f ≃ zeroSlopeOrientations (fun j ↦ (S j).1) Δ a :=
  (Equiv.ofBijective
    (fun σ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a ↦
      EffectiveModPerm.mk ⟨caseOneTuple hStd σ, effectiveTupleResponse_caseOneTuple hStd σ⟩)
    ⟨by
      intro σ₁ σ₂ hEq
      obtain ⟨π, hπ⟩ := EffectiveModPerm.mk_eq_mk_iff.mp hEq
      dsimp only at hπ
      have hπ_id : π = 1 := Equiv.ext fun j ↦ by
        have hB : (caseOneTuple hStd σ₂).breakline j =
            ((caseOneTuple hStd σ₁).perm π).breakline j := by rw [hπ]
        simp only [EffectiveTuple.perm_breakline, caseOneTuple_breakline] at hB
        exact (hStd.injective_breaklines hB).symm
      rw [hπ_id, EffectiveTuple.perm_one] at hπ
      apply Subtype.ext
      ext j
      have ho : (caseOneTuple hStd σ₂).orientations j =
          (caseOneTuple hStd σ₁).orientations j := by rw [hπ]
      simpa using ho.symm,
     by
      intro q
      refine Quotient.inductionOn q fun x ↦ ?_
      obtain ⟨σ, π, hπ⟩ := caseOne_exists_perm hStd x.1 x.2
      refine ⟨σ, EffectiveModPerm.mk_eq_mk_iff.mpr ⟨π, hπ⟩⟩⟩).symm

/-- Theorem 3.2(i) (``, lines 486–489, 510–517): if `J ≠ ∅`, then the minimal
representation of `f` uses `n` neurons and `EffectiveModPerm O n f ≃ J`. -/
theorem minimalRep_case_one {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty) :
    IsMinimalWidth n f ∧
      Nonempty (EffectiveModPerm O n f ≃ zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) := by
  obtain ⟨σ₀, hσ₀⟩ := hJ
  refine ⟨isMinimalWidth_iff.mpr
    ⟨hasWidthRep_of_effectiveTupleResponse (caseOneTuple hStd ⟨σ₀, hσ₀⟩)
      (effectiveTupleResponse_caseOneTuple hStd ⟨σ₀, hσ₀⟩), fun m hm hrep ↦ ?_⟩,
    ⟨minimalRepCaseOneEquiv hStd⟩⟩
  obtain ⟨W, hW⟩ := hasWidthRep_iff.mp hrep
  have hle := width_ge_numBreaklines_of_response_eq O hStd W hW
  omega

/-- If `J = ∅`, then `f` has no representation with `n` neurons (line 518). -/
theorem not_hasWidthRep_n_of_zeroSlopeOrientations_empty {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅) :
    ¬ HasWidthRep n f := by
  intro hrep
  have hMin : IsMinimalWidth n f := by
    refine isMinimalWidth_iff.mpr ⟨hrep, fun m hm hrep' ↦ ?_⟩
    obtain ⟨W, hW⟩ := hasWidthRep_iff.mp hrep'
    have hle := width_ge_numBreaklines_of_response_eq O hStd W hW
    omega
  obtain ⟨W, hW⟩ := hasWidthRep_iff.mp hrep
  have hnd := isNonDegenerate_of_isMinimalWidth hMin hW
  let E := effectiveTupleOf O W hnd
  have hE : effectiveTupleResponse E = f := by
    ext x; rw [← response_eq_effectiveTupleResponse O W hnd x, hW]
  obtain ⟨σ, _, _⟩ := caseOne_exists_perm hStd E hE
  exact Set.eq_empty_iff_forall_notMem.mp hJ σ.1 σ.2

/-! ### Theorem 3.2(ii): Case `J = ∅` and `∃ m ∈ 𝓝, J(m) ≠ ∅` (minimal width `n + 1`) -/

/-- Index set of Theorem 3.2(ii) (line 495):
`\bigcup_{\mathfrak{n} \in \mathcal{N} : J(\mathfrak{n}) \neq \emptyset}
  \{(\sigma, j) \in J(\mathfrak{n}) \times \mathbb{I}(\mathfrak{n}) : \sigma_j = 1\}`. -/
def caseTwoIndexSet {d₀ n : ℕ} (S : Fin n → Breakline d₀) (Δ : Fin n → ℝ)
    (a : InputSpace d₀) : Set ((Fin n → ℝ) × Fin n) :=
  ⋃ m ∈ {m ∈ breaklineNormalSet S |
      (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty},
    {p : (Fin n → ℝ) × Fin n |
      p.1 ∈ singleNormalOrientations (fun j ↦ (S j).1) Δ a m ∧
      p.2 ∈ normalIndices (fun j ↦ (S j).1) m ∧
      p.1 p.2 = 1}

@[simp]
theorem mem_caseTwoIndexSet_iff {d₀ n : ℕ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {p : (Fin n → ℝ) × Fin n} :
    p ∈ caseTwoIndexSet S Δ a ↔
      p.1 ∈ singleNormalOrientations (fun j ↦ (S j).1) Δ a (S p.2).1 ∧ p.1 p.2 = 1 := by
  simp only [caseTwoIndexSet, Set.mem_iUnion, Set.mem_ofPred_eq, mem_normalIndices_iff]
  constructor
  · rintro ⟨m, -, hp1, hm, hp2⟩
    rw [hm]; exact ⟨hp1, hp2⟩
  · rintro ⟨hp1, hp2⟩
    exact ⟨(S p.2).1, ⟨⟨p.2, rfl⟩, ⟨p.1, hp1⟩⟩, hp1, rfl, hp2⟩

/-- Effective tuple with `n + 1` neurons constructed from `(σ, j) ∈ caseTwoIndexSet S Δ a`
(lines 519–532, Eq. ``). -/
noncomputable def caseTwoTuple {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) : EffectiveTuple O (n + 1) := by
  classical
  let σ : Fin n → ℝ := p.1.1
  let j₀ : Fin n := p.1.2
  have hp := mem_caseTwoIndexSet_iff.mp p.2
  have hp1 := mem_singleNormalOrientations_iff.mp hp.1
  let δ : ℝ := ⟪(S j₀).1, flippedSlope (fun j ↦ (S j).1) Δ a σ⟫_ℝ
  have ha_eq : flippedSlope (fun j ↦ (S j).1) Δ a σ = δ • (S j₀).1 :=
    eq_smul_of_mem_span_unit (hStd.normals_mem j₀) hp1.2
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hmem : σ ∈ zeroSlopeOrientations (fun j ↦ (S j).1) Δ a :=
      mem_zeroSlopeOrientations_iff.mpr ⟨hp1.1, by rw [ha_eq, h0, zero_smul]⟩
    exact Set.eq_empty_iff_forall_notMem.mp hJ σ hmem
  have hΔj_ne : Δ j₀ + δ ≠ 0 := by
    intro h0
    have hflip_eq : flippedSlope (fun j ↦ (S j).1) Δ a (flipSignAt σ j₀) = 0 := by
      rw [flippedSlope_flipSignAt (fun j ↦ (S j).1) Δ a hp1.1 j₀, hp.2, one_mul, ha_eq,
        ← add_smul, add_comm δ (Δ j₀), h0, zero_smul]
    have hmem : flipSignAt σ j₀ ∈ zeroSlopeOrientations (fun j ↦ (S j).1) Δ a :=
      mem_zeroSlopeOrientations_iff.mpr ⟨isOrientationVec_flipSignAt hp1.1 j₀, hflip_eq⟩
    exact Set.eq_empty_iff_forall_notMem.mp hJ (flipSignAt σ j₀) hmem
  exact
    { normals := Fin.snoc (fun i ↦ (S i).1) (S j₀).1
      normals_mem := Fin.lastCases (by simpa using hStd.normals_mem j₀)
        fun i ↦ by simpa using hStd.normals_mem i
      offsets := Fin.snoc (fun i ↦ (S i).2) (S j₀).2
      kinks := Fin.snoc (fun i ↦ if i = j₀ then Δ j₀ + δ else Δ i) (-δ)
      kinks_ne_zero := Fin.lastCases (by simpa using neg_ne_zero.mpr hδ_ne) fun i ↦ by
        simp only [Fin.snoc_castSucc]
        split_ifs
        · exact hΔj_ne
        · exact hStd.kinks_ne_zero i
      orientations := Fin.snoc σ (-1)
      orientations_mem := Fin.lastCases (by simp)
        fun i ↦ by simpa using (isOrientationVec_iff.mp hp1.1) i
      outBias := δ * (S j₀).2 + flippedBias (fun j ↦ (S j).2) Δ b σ }

@[simp]
theorem caseTwoTuple_normals_castSucc {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) (i : Fin n) :
    (caseTwoTuple hStd hJ p).normals (Fin.castSucc i) = (S i).1 := by
  dsimp only [caseTwoTuple]; exact Fin.snoc_castSucc _ _ i

@[simp]
theorem caseTwoTuple_normals_last {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) :
    (caseTwoTuple hStd hJ p).normals (Fin.last n) = (S p.1.2).1 := by
  dsimp only [caseTwoTuple]; exact Fin.snoc_last _ _

@[simp]
theorem caseTwoTuple_offsets_castSucc {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) (i : Fin n) :
    (caseTwoTuple hStd hJ p).offsets (Fin.castSucc i) = (S i).2 := by
  dsimp only [caseTwoTuple]; exact Fin.snoc_castSucc _ _ i

@[simp]
theorem caseTwoTuple_offsets_last {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) :
    (caseTwoTuple hStd hJ p).offsets (Fin.last n) = (S p.1.2).2 := by
  dsimp only [caseTwoTuple]; exact Fin.snoc_last _ _

/-- Breakline of neuron `Fin.castSucc i` in `caseTwoTuple hStd hJ p` equals `S i`. -/
theorem caseTwoTuple_breakline_castSucc {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) (i : Fin n) :
    (caseTwoTuple hStd hJ p).breakline (Fin.castSucc i) = S i := by
  rw [EffectiveTuple.breakline_apply, caseTwoTuple_normals_castSucc,
    caseTwoTuple_offsets_castSucc]

/-- Breakline of the extra neuron `Fin.last n` in `caseTwoTuple hStd hJ p` equals `S p.1.2`. -/
theorem caseTwoTuple_breakline_last {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) :
    (caseTwoTuple hStd hJ p).breakline (Fin.last n) = S p.1.2 := by
  rw [EffectiveTuple.breakline_apply, caseTwoTuple_normals_last, caseTwoTuple_offsets_last]

@[simp]
theorem caseTwoTuple_orientations_castSucc {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) (i : Fin n) :
    (caseTwoTuple hStd hJ p).orientations (Fin.castSucc i) = p.1.1 i := by
  dsimp only [caseTwoTuple]; exact Fin.snoc_castSucc _ _ i

@[simp]
theorem caseTwoTuple_orientations_last {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) :
    (caseTwoTuple hStd hJ p).orientations (Fin.last n) = -1 := by
  dsimp only [caseTwoTuple]; exact Fin.snoc_last _ _

@[simp]
theorem caseTwoTuple_kinks_castSucc {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) (i : Fin n) :
    (caseTwoTuple hStd hJ p).kinks (Fin.castSucc i) =
      if i = p.1.2
      then Δ p.1.2 + ⟪(S p.1.2).1, flippedSlope (fun j ↦ (S j).1) Δ a p.1.1⟫_ℝ
      else Δ i := by
  dsimp only [caseTwoTuple]; exact Fin.snoc_castSucc _ _ i

@[simp]
theorem caseTwoTuple_kinks_last {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) :
    (caseTwoTuple hStd hJ p).kinks (Fin.last n) =
      -⟪(S p.1.2).1, flippedSlope (fun j ↦ (S j).1) Δ a p.1.1⟫_ℝ := by
  dsimp only [caseTwoTuple]; exact Fin.snoc_last _ _

@[simp]
theorem caseTwoTuple_outBias {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) :
    (caseTwoTuple hStd hJ p).outBias =
      ⟪(S p.1.2).1, flippedSlope (fun j ↦ (S j).1) Δ a p.1.1⟫_ℝ * (S p.1.2).2 +
        flippedBias (fun j ↦ (S j).2) Δ b p.1.1 := by
  rfl

/-- The `n + 1`-neuron effective tuple `caseTwoTuple hStd hJ p` realizes `f`. -/
theorem effectiveTupleResponse_caseTwoTuple {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) :
    effectiveTupleResponse (caseTwoTuple hStd hJ p) = f := by
  classical
  let σ := p.1.1
  let j₀ := p.1.2
  have hp := mem_caseTwoIndexSet_iff.mp p.2
  have hp1 := mem_singleNormalOrientations_iff.mp hp.1
  let δ : ℝ := ⟪(S j₀).1, flippedSlope (fun j ↦ (S j).1) Δ a σ⟫_ℝ
  have hδ : ⟪(S p.1.2).1, flippedSlope (fun j ↦ (S j).1) Δ a p.1.1⟫_ℝ = δ := rfl
  have ha_eq : flippedSlope (fun j ↦ (S j).1) Δ a σ = δ • (S j₀).1 :=
    eq_smul_of_mem_span_unit (hStd.normals_mem j₀) hp1.2
  ext x
  rw [stdRep_orientation_flip hStd hp1.1 x, effectiveTupleResponse_apply, effectiveResponse_apply,
    effectiveResponse_apply, zero_add, Fin.sum_univ_castSucc]
  simp only [caseTwoTuple_normals_castSucc, caseTwoTuple_normals_last,
    caseTwoTuple_offsets_castSucc, caseTwoTuple_offsets_last, caseTwoTuple_kinks_castSucc,
    caseTwoTuple_kinks_last, caseTwoTuple_orientations_castSucc, caseTwoTuple_orientations_last,
    caseTwoTuple_outBias]
  rw [hδ]
  change _ = _ + ⟪flippedSlope (fun j ↦ (S j).1) Δ a σ, x⟫_ℝ +
    flippedBias (fun j ↦ (S j).2) Δ b σ
  rw [← Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦
      (if i = j₀ then Δ j₀ + δ else Δ i) * Real.relu (σ i * (⟪(S i).1, x⟫_ℝ - (S i).2)))
    (Finset.mem_univ j₀)]
  rw [← Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ Δ i * Real.relu (σ i * (⟪(S i).1, x⟫_ℝ - (S i).2)))
    (Finset.mem_univ j₀)]
  have hrest :
      (∑ i ∈ Finset.univ.erase j₀,
        (if i = j₀ then Δ j₀ + δ else Δ i) * Real.relu (σ i * (⟪(S i).1, x⟫_ℝ - (S i).2))) =
      ∑ i ∈ Finset.univ.erase j₀,
        Δ i * Real.relu (σ i * (⟪(S i).1, x⟫_ℝ - (S i).2)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    simp only [hij, ↓reduceIte]
  have hσj₀ : σ j₀ = 1 := hp.2
  rw [hrest, ha_eq, real_inner_smul_left]
  simp only [↓reduceIte]
  rw [hσj₀]
  simp only [one_mul]
  have hpair := relu_pos_add_neg (Δ j₀ + δ) (-δ) (⟪(S j₀).1, x⟫_ℝ - (S j₀).2)
  have hsumk : (Δ j₀ + δ) + -δ = Δ j₀ := by ring
  rw [hsumk, one_mul] at hpair
  dsimp only [σ, j₀] at *
  linarith [hpair]

/-- Multiplicity of breakline `S i` in `caseTwoTuple hStd hJ p` is `2` at `p.1.2` and `1`
elsewhere. -/
theorem breaklineMult_caseTwoTuple {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (p : caseTwoIndexSet S Δ a) (i : Fin n) :
    breaklineMult (caseTwoTuple hStd hJ p) (S i) = if i = p.1.2 then 2 else 1 := by
  classical
  rw [breaklineMult_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun k : Fin (n + 1) ↦ (caseTwoTuple hStd hJ p).breakline k = S i) =
      if i = p.1.2 then {Fin.castSucc i, Fin.last n} else {Fin.castSucc i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · rw [caseTwoTuple_breakline_last]
      split_ifs with h
      · subst h; simp
      · simp only [Finset.mem_singleton]
        constructor
        · intro hEq; exact False.elim (h (hStd.injective_breaklines hEq).symm)
        · intro hEq; exact False.elim (Fin.castSucc_ne_last i hEq.symm)
    · rw [caseTwoTuple_breakline_castSucc]
      split_ifs with h
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj,
          Fin.castSucc_ne_last, or_false]
        exact ⟨fun hEq ↦ hStd.injective_breaklines hEq, fun hEq ↦ by rw [hEq]⟩
      · simp only [Finset.mem_singleton, Fin.castSucc_inj]
        exact ⟨fun hEq ↦ hStd.injective_breaklines hEq, fun hEq ↦ by rw [hEq]⟩
  rw [hfilter]
  split_ifs with h
  · rw [Finset.card_pair (Fin.castSucc_ne_last i)]
  · rw [Finset.card_singleton]

/-- Every minimal-width `(n + 1)`-neuron realization `E` of `f` (when `J = ∅`) arises by
permuting `caseTwoTuple hStd hJ p` for some `p ∈ caseTwoIndexSet S Δ a`. -/
theorem caseTwo_exists_perm {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hMin : IsMinimalWidth (n + 1) f)
    (E : EffectiveTuple O (n + 1)) (hE : effectiveTupleResponse E = f) :
    ∃ (p : caseTwoIndexSet S Δ a) (π : Equiv.Perm (Fin (n + 1))),
      E = (caseTwoTuple hStd hJ p).perm π := by
  classical
  have hex : ∀ i : Fin n, ∃ j : Fin (n + 1), E.breakline j = S i := fun i ↦ by
    have hk := sum_kinks_eq_stdBreaklineKink hStd E hE (S i)
    rw [stdBreaklineKink_apply_eq hStd.injective_breaklines Δ i] at hk
    have hne : (∑ j : Fin (n + 1), if E.breakline j = S i then E.kinks j else 0) ≠ 0 := by
      rw [hk]; exact hStd.kinks_ne_zero i
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hj with hB
    · exact ⟨j, hB⟩
    · exact False.elim (hj rfl)
  choose g hg using hex
  have hg_inj : Function.Injective g := fun i₁ i₂ hEq ↦
    hStd.injective_breaklines ((hg i₁).symm.trans (by rw [hEq]; exact hg i₂))
  let π₀ : Equiv.Perm (Fin (n + 1)) := extendInjToPerm g hg_inj
  let E₁ : EffectiveTuple O (n + 1) := E.perm π₀
  have hE₁_resp : effectiveTupleResponse E₁ = f := by
    rw [effectiveTupleResponse_perm, hE]
  have hE₁_B : ∀ i : Fin n, E₁.breakline (Fin.castSucc i) = S i := fun i ↦ by
    dsimp only [E₁]
    rw [EffectiveTuple.perm_breakline]
    change E.breakline (π₀ (Fin.castAdd 1 i)) = S i
    rw [extendInjToPerm_castAdd g hg_inj i]
    exact hg i
  have hlast_mem : ∃ j₀ : Fin n, E₁.breakline (Fin.last n) = S j₀ := by
    by_contra hnot
    have hall : ∀ i : Fin n, S i ≠ E₁.breakline (Fin.last n) := fun i hEq ↦
      hnot ⟨i, hEq.symm⟩
    have hk := sum_kinks_eq_stdBreaklineKink hStd E₁ hE₁_resp (E₁.breakline (Fin.last n))
    rw [stdBreaklineKink_eq_zero_of_forall_ne S Δ hall] at hk
    rw [Fin.sum_univ_castSucc] at hk
    have hfirst : (∑ i : Fin n,
        if E₁.breakline (Fin.castSucc i) = E₁.breakline (Fin.last n)
        then E₁.kinks (Fin.castSucc i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hE₁_B i]
      simp only [hall i, ↓reduceIte]
    rw [hfirst, zero_add] at hk
    simp only [↓reduceIte] at hk
    exact E₁.kinks_ne_zero (Fin.last n) hk
  obtain ⟨j₀, hj₀_B⟩ := hlast_mem
  have hinj_bo := injective_breakline_orientation_of_isMinimalWidth hMin E₁ hE₁_resp
  have hσ_ne : E₁.orientations (Fin.castSucc j₀) ≠ E₁.orientations (Fin.last n) := by
    intro hEq
    have hB : E₁.breakline (Fin.castSucc j₀) = E₁.breakline (Fin.last n) := by
      rw [hE₁_B j₀, hj₀_B]
    exact Fin.castSucc_ne_last j₀ (hinj_bo (Prod.ext hB hEq))
  let τ : Equiv.Perm (Fin (n + 1)) :=
    if E₁.orientations (Fin.castSucc j₀) = 1 then 1
    else Equiv.swap (Fin.castSucc j₀) (Fin.last n)
  let E₂ : EffectiveTuple O (n + 1) := E₁.perm τ
  have hE₂_resp : effectiveTupleResponse E₂ = f := by
    rw [effectiveTupleResponse_perm, hE₁_resp]
  have hE₂_B_cast : ∀ i : Fin n, E₂.breakline (Fin.castSucc i) = S i := fun i ↦ by
    dsimp only [E₂, τ]
    split_ifs with h1
    · simpa using hE₁_B i
    · by_cases hij : i = j₀
      · subst hij
        simp only [EffectiveTuple.perm_breakline, Equiv.swap_apply_left]
        exact hj₀_B
      · have hne1 : Fin.castSucc i ≠ Fin.castSucc j₀ := fun h ↦ hij (Fin.castSucc_inj.mp h)
        have hne2 : Fin.castSucc i ≠ Fin.last n := Fin.castSucc_ne_last i
        simp only [EffectiveTuple.perm_breakline, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hE₁_B i
  have hE₂_B_last : E₂.breakline (Fin.last n) = S j₀ := by
    dsimp only [E₂, τ]
    split_ifs with h1
    · simpa using hj₀_B
    · simp only [EffectiveTuple.perm_breakline, Equiv.swap_apply_right]
      exact hE₁_B j₀
  have hE₂_σ_pos : E₂.orientations (Fin.castSucc j₀) = 1 := by
    dsimp only [E₂, τ]
    split_ifs with h1
    · simpa using h1
    · simp only [EffectiveTuple.perm_orientations, Equiv.swap_apply_left]
      have hm1 : E₁.orientations (Fin.castSucc j₀) = -1 :=
        (E₁.orientations_mem (Fin.castSucc j₀)).resolve_left h1
      rcases E₁.orientations_mem (Fin.last n) with hl | hl
      · exact hl
      · exact False.elim (hσ_ne (hm1.trans hl.symm))
  have hE₂_σ_neg : E₂.orientations (Fin.last n) = -1 := by
    have hinj₂ := injective_breakline_orientation_of_isMinimalWidth hMin E₂ hE₂_resp
    rcases E₂.orientations_mem (Fin.last n) with hl | hl
    · exfalso
      have hB : E₂.breakline (Fin.castSucc j₀) = E₂.breakline (Fin.last n) := by
        rw [hE₂_B_cast j₀, hE₂_B_last]
      exact Fin.castSucc_ne_last j₀ (hinj₂ (Prod.ext hB (hE₂_σ_pos.trans hl.symm)))
    · exact hl
  have hE₂_Δ_other : ∀ i : Fin n, i ≠ j₀ → E₂.kinks (Fin.castSucc i) = Δ i := fun i hij ↦ by
    have hk := sum_kinks_eq_stdBreaklineKink hStd E₂ hE₂_resp (S i)
    rw [stdBreaklineKink_apply_eq hStd.injective_breaklines Δ i, Fin.sum_univ_castSucc] at hk
    have hlast0 : (if E₂.breakline (Fin.last n) = S i then E₂.kinks (Fin.last n) else 0) = 0 := by
      rw [hE₂_B_last]
      have hne : S j₀ ≠ S i := fun h ↦ hij (hStd.injective_breaklines h).symm
      simp only [hne, ↓reduceIte]
    rw [hlast0, add_zero, Finset.sum_eq_single i] at hk
    · rw [hE₂_B_cast i] at hk; simpa using hk
    · intro k _ hki
      rw [hE₂_B_cast k]
      have hne : S k ≠ S i := fun h ↦ hki (hStd.injective_breaklines h)
      simp only [hne, ↓reduceIte]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hE₂_Δ_j₀ : E₂.kinks (Fin.castSucc j₀) + E₂.kinks (Fin.last n) = Δ j₀ := by
    have hk := sum_kinks_eq_stdBreaklineKink hStd E₂ hE₂_resp (S j₀)
    rw [stdBreaklineKink_apply_eq hStd.injective_breaklines Δ j₀, Fin.sum_univ_castSucc] at hk
    rw [Finset.sum_eq_single j₀] at hk
    · rw [hE₂_B_cast j₀, hE₂_B_last] at hk
      simpa using hk
    · intro k _ hkj
      rw [hE₂_B_cast k]
      have hne : S k ≠ S j₀ := fun h ↦ hkj (hStd.injective_breaklines h)
      simp only [hne, ↓reduceIte]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
  have hE₂_n_cast : ∀ i : Fin n, E₂.normals (Fin.castSucc i) = (S i).1 := fun i ↦ by
    have hb := hE₂_B_cast i; rw [EffectiveTuple.breakline_apply] at hb; exact congrArg Prod.fst hb
  have hE₂_o_cast : ∀ i : Fin n, E₂.offsets (Fin.castSucc i) = (S i).2 := fun i ↦ by
    have hb := hE₂_B_cast i; rw [EffectiveTuple.breakline_apply] at hb; exact congrArg Prod.snd hb
  have hE₂_n_last : E₂.normals (Fin.last n) = (S j₀).1 := by
    have hb := hE₂_B_last; rw [EffectiveTuple.breakline_apply] at hb; exact congrArg Prod.fst hb
  have hE₂_o_last : E₂.offsets (Fin.last n) = (S j₀).2 := by
    have hb := hE₂_B_last; rw [EffectiveTuple.breakline_apply] at hb; exact congrArg Prod.snd hb
  let σ : Fin n → ℝ := fun i ↦ E₂.orientations (Fin.castSucc i)
  have hσ_vec : IsOrientationVec σ :=
    isOrientationVec_iff.mpr fun i ↦ E₂.orientations_mem (Fin.castSucc i)
  let δ : ℝ := -E₂.kinks (Fin.last n)
  have haff : ∀ x : InputSpace d₀,
      ⟪flippedSlope (fun j ↦ (S j).1) Δ a σ, x⟫_ℝ +
        flippedBias (fun j ↦ (S j).2) Δ b σ =
      ⟪δ • (S j₀).1, x⟫_ℝ + (E₂.outBias - δ * (S j₀).2) := fun x ↦ by
    have h1 := stdRep_orientation_flip hStd hσ_vec x
    have h2 : f x = effectiveTupleResponse E₂ x := congrFun hE₂_resp.symm x
    rw [h2, effectiveTupleResponse_apply, effectiveResponse_apply, effectiveResponse_apply,
      zero_add, Fin.sum_univ_castSucc] at h1
    rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦
        E₂.kinks (Fin.castSucc i) *
          Real.relu (E₂.orientations (Fin.castSucc i) *
            (⟪E₂.normals (Fin.castSucc i), x⟫_ℝ - E₂.offsets (Fin.castSucc i))))
      (Finset.mem_univ j₀)] at h1
    rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ Δ i * Real.relu (σ i * (⟪(S i).1, x⟫_ℝ - (S i).2)))
      (Finset.mem_univ j₀)] at h1
    have hrest :
        (∑ i ∈ Finset.univ.erase j₀,
          E₂.kinks (Fin.castSucc i) *
            Real.relu (E₂.orientations (Fin.castSucc i) *
              (⟪E₂.normals (Fin.castSucc i), x⟫_ℝ - E₂.offsets (Fin.castSucc i)))) =
        ∑ i ∈ Finset.univ.erase j₀,
          Δ i * Real.relu (σ i * (⟪(S i).1, x⟫_ℝ - (S i).2)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j₀ := (Finset.mem_erase.mp hi).1
      rw [hE₂_Δ_other i hij, hE₂_n_cast i, hE₂_o_cast i]
    rw [hrest, hE₂_n_cast j₀, hE₂_o_cast j₀, hE₂_n_last, hE₂_o_last,
      hE₂_σ_pos, hE₂_σ_neg] at h1
    have hσj₀ : σ j₀ = 1 := hE₂_σ_pos
    rw [hσj₀, one_mul] at h1
    have hpair := relu_pos_add_neg (E₂.kinks (Fin.castSucc j₀)) (E₂.kinks (Fin.last n))
      (⟪(S j₀).1, x⟫_ℝ - (S j₀).2)
    rw [hE₂_Δ_j₀, one_mul] at hpair
    rw [real_inner_smul_left]
    simp only [δ]
    linarith [h1, hpair]
  obtain ⟨ha_eq, hb_eq⟩ := affine_eq_iff.mp haff
  have hp_mem : (σ, j₀) ∈ caseTwoIndexSet S Δ a := by
    rw [mem_caseTwoIndexSet_iff]
    refine ⟨mem_singleNormalOrientations_iff.mpr ⟨hσ_vec, ?_⟩, hE₂_σ_pos⟩
    rw [ha_eq]
    exact Submodule.smul_mem _ δ (Submodule.mem_span_singleton_self _)
  let p : caseTwoIndexSet S Δ a := ⟨(σ, j₀), hp_mem⟩
  have hδ_eq : ⟪(S j₀).1, flippedSlope (fun j ↦ (S j).1) Δ a σ⟫_ℝ = δ := by
    rw [ha_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
      O.norm_eq_one_of_mem_unitSphere (hStd.normals_mem j₀), one_pow, mul_one]
  have hE₂_eq : E₂ = caseTwoTuple hStd hJ p := by
    refine EffectiveTuple.ext (funext ?_) (funext ?_) (funext ?_) (funext ?_) ?_
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · rw [caseTwoTuple_normals_last]; exact hE₂_n_last
      · rw [caseTwoTuple_normals_castSucc]; exact hE₂_n_cast i
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · rw [caseTwoTuple_offsets_last]; exact hE₂_o_last
      · rw [caseTwoTuple_offsets_castSucc]; exact hE₂_o_cast i
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · rw [caseTwoTuple_kinks_last]
        change E₂.kinks (Fin.last n) = -⟪(S j₀).1, flippedSlope (fun j ↦ (S j).1) Δ a σ⟫_ℝ
        rw [hδ_eq]; simp [δ]
      · rw [caseTwoTuple_kinks_castSucc]
        change E₂.kinks (Fin.castSucc i) =
          if i = j₀ then Δ j₀ + ⟪(S j₀).1, flippedSlope (fun j ↦ (S j).1) Δ a σ⟫_ℝ else Δ i
        split_ifs with h
        · subst h; rw [hδ_eq]; simp only [δ]; linarith [hE₂_Δ_j₀]
        · exact hE₂_Δ_other i h
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · rw [caseTwoTuple_orientations_last]; exact hE₂_σ_neg
      · rw [caseTwoTuple_orientations_castSucc]
    · rw [caseTwoTuple_outBias]
      change E₂.outBias =
        ⟪(S j₀).1, flippedSlope (fun j ↦ (S j).1) Δ a σ⟫_ℝ * (S j₀).2 +
          flippedBias (fun j ↦ (S j).2) Δ b σ
      rw [hδ_eq]; linarith [hb_eq]
  refine ⟨p, (π₀ * τ).symm, ?_⟩
  have hE_perm : E₂ = E.perm (π₀ * τ) := by
    dsimp only [E₂, E₁]; rw [EffectiveTuple.perm_perm]
  rw [← hE₂_eq, hE_perm, EffectiveTuple.perm_symm]

/-- Explicit bijection of Theorem 3.2(ii) between `EffectiveModPerm O (n + 1) f` and
`caseTwoIndexSet S Δ a` (line 495). -/
noncomputable def minimalRepCaseTwoEquiv {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hMin : IsMinimalWidth (n + 1) f) :
    EffectiveModPerm O (n + 1) f ≃ caseTwoIndexSet S Δ a :=
  (Equiv.ofBijective
    (fun p : caseTwoIndexSet S Δ a ↦
      EffectiveModPerm.mk ⟨caseTwoTuple hStd hJ p, effectiveTupleResponse_caseTwoTuple hStd hJ p⟩)
    ⟨by
      intro p₁ p₂ hEq
      obtain ⟨π, hπ⟩ := EffectiveModPerm.mk_eq_mk_iff.mp hEq
      dsimp only at hπ
      have hj_eq : p₁.1.2 = p₂.1.2 := by
        have hmult := breaklineMult_caseTwoTuple hStd hJ p₂ p₁.1.2
        rw [hπ, breaklineMult_perm, breaklineMult_caseTwoTuple hStd hJ p₁ p₁.1.2] at hmult
        simp only [↓reduceIte] at hmult
        by_contra hne
        simp only [hne, ↓reduceIte] at hmult
        omega
      have hσ_eq : p₁.1.1 = p₂.1.1 := by
        ext i
        by_cases hij : i = p₁.1.2
        · rw [hij, (mem_caseTwoIndexSet_iff.mp p₁.2).2, hj_eq,
            (mem_caseTwoIndexSet_iff.mp p₂.2).2]
        · have hB : (caseTwoTuple hStd hJ p₂).breakline (Fin.castSucc i) =
              ((caseTwoTuple hStd hJ p₁).perm π).breakline (Fin.castSucc i) := by rw [hπ]
          simp only [EffectiveTuple.perm_breakline, caseTwoTuple_breakline_castSucc] at hB
          have hπi : π (Fin.castSucc i) = Fin.castSucc i := by
            have hcase := Fin.lastCases (motive := fun k ↦
              (caseTwoTuple hStd hJ p₁).breakline k = S i → k = Fin.castSucc i)
              (fun hlast ↦ by
                rw [caseTwoTuple_breakline_last] at hlast
                exact False.elim (hij (hStd.injective_breaklines hlast).symm))
              (fun r hr ↦ by
                rw [caseTwoTuple_breakline_castSucc] at hr
                exact congrArg Fin.castSucc (hStd.injective_breaklines hr))
              (π (Fin.castSucc i))
            exact hcase hB.symm
          have ho : (caseTwoTuple hStd hJ p₂).orientations (Fin.castSucc i) =
              ((caseTwoTuple hStd hJ p₁).perm π).orientations (Fin.castSucc i) := by rw [hπ]
          simp only [EffectiveTuple.perm_orientations, hπi,
            caseTwoTuple_orientations_castSucc] at ho
          exact ho.symm
      exact Subtype.ext (Prod.ext hσ_eq hj_eq),
     by
      intro q
      refine Quotient.inductionOn q fun x ↦ ?_
      obtain ⟨p, π, hπ⟩ := caseTwo_exists_perm hStd hJ hMin x.1 x.2
      exact ⟨p, EffectiveModPerm.mk_eq_mk_iff.mpr ⟨π, hπ⟩⟩⟩).symm

/-- Theorem 3.2(ii) (``, lines 490–496, 518–558): if `J = ∅` and there exists
`\mathfrak{m} \in \mathcal{N}` with `J(\mathfrak{m}) \neq \emptyset`, then the minimal
representation of `f` uses `n + 1` neurons and `EffectiveModPerm O (n + 1) f ≃ caseTwoIndexSet`. -/
theorem minimalRep_case_two {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hJm : ∃ m ∈ breaklineNormalSet S,
      (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty) :
    IsMinimalWidth (n + 1) f ∧
      Nonempty (EffectiveModPerm O (n + 1) f ≃ caseTwoIndexSet S Δ a) := by
  obtain ⟨m, ⟨j₀, rfl⟩, hne⟩ := hJm
  obtain ⟨σ₀, hσ₀, hσ₀_one⟩ := exists_mem_singleNormalOrientations_eq_one hne
    (mem_normalIndices_iff.mpr rfl)
  let p₀ : caseTwoIndexSet S Δ a := ⟨(σ₀, j₀), mem_caseTwoIndexSet_iff.mpr ⟨hσ₀, hσ₀_one⟩⟩
  have hMin : IsMinimalWidth (n + 1) f := by
    refine isMinimalWidth_iff.mpr
      ⟨hasWidthRep_of_effectiveTupleResponse (caseTwoTuple hStd hJ p₀)
        (effectiveTupleResponse_caseTwoTuple hStd hJ p₀), fun m' hm' hrep ↦ ?_⟩
    obtain ⟨W, hW⟩ := hasWidthRep_iff.mp hrep
    have hle := width_ge_numBreaklines_of_response_eq O hStd W hW
    have hm'_eq : m' = n := by omega
    subst hm'_eq
    exact not_hasWidthRep_n_of_zeroSlopeOrientations_empty hStd hJ hrep
  exact ⟨hMin, ⟨minimalRepCaseTwoEquiv hStd hJ hMin⟩⟩

/-- If `J(\mathfrak{m}) = \emptyset` for every `\mathfrak{m} \in \mathcal{N}`, then
`J = \emptyset` (since `0 < n` makes `\mathcal{N}` nonempty and `0 \in \mathbb{R}\mathfrak{m}`).
-/
theorem zeroSlopeOrientations_eq_empty_of_singleNormalOrientations_empty
    {d₀ n : ℕ} {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ}
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}
    (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S,
      singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hσ
  have hσ' := mem_zeroSlopeOrientations_iff.mp hσ
  let i₀ : Fin n := ⟨0, hStd.pos_width⟩
  have hmem : σ ∈ singleNormalOrientations (fun j ↦ (S j).1) Δ a (S i₀).1 :=
    mem_singleNormalOrientations_iff.mpr ⟨hσ'.1, by rw [hσ'.2]; exact Submodule.zero_mem _⟩
  have hm_empty := hJm (S i₀).1 (mem_breaklineNormalSet_iff.mpr ⟨i₀, rfl⟩)
  rw [hm_empty] at hmem
  exact hmem

/-- If `J(\mathfrak{m}) = \emptyset` for every `\mathfrak{m} \in \mathcal{N}`, then `f` has no
representation with `n + 1` neurons (line 559). -/
theorem not_hasWidthRep_succ_of_singleNormalOrientations_empty
    {d₀ n : ℕ} {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ}
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}
    (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S,
      singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    ¬ HasWidthRep (n + 1) f := by
  intro hrep
  have hJ := zeroSlopeOrientations_eq_empty_of_singleNormalOrientations_empty hStd hJm
  have hMin : IsMinimalWidth (n + 1) f := by
    refine isMinimalWidth_iff.mpr ⟨hrep, fun m hm hrep' ↦ ?_⟩
    obtain ⟨W, hW⟩ := hasWidthRep_iff.mp hrep'
    have hle := width_ge_numBreaklines_of_response_eq O hStd W hW
    have hm_eq : m = n := by omega
    subst hm_eq
    exact not_hasWidthRep_n_of_zeroSlopeOrientations_empty hStd hJ hrep'
  obtain ⟨W, hW⟩ := hasWidthRep_iff.mp hrep
  have hnd := isNonDegenerate_of_isMinimalWidth hMin hW
  let E := effectiveTupleOf O W hnd
  have hE : effectiveTupleResponse E = f := by
    ext x
    rw [← response_eq_effectiveTupleResponse O W hnd x, hW]
  obtain ⟨p, _, _⟩ := caseTwo_exists_perm hStd hJ hMin E hE
  have hp1 := (mem_caseTwoIndexSet_iff.mp p.2).1
  have hm_empty := hJm (S p.1.2).1 (mem_breaklineNormalSet_iff.mpr ⟨p.1.2, rfl⟩)
  rw [hm_empty] at hp1
  exact hp1

end Papers.arxiv_2108_05643

