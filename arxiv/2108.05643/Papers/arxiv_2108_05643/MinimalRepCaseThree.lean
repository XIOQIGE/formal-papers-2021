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

public import Papers.arxiv_2108_05643.MinimalRep

/-!
# Classification of Minimal Shallow ReLU Representations: Case (iii) and `d₀ = 1`

Formalizes Theorem 3.2(iii) (``, Eq. ``) and Remark 3.3
(`d_0 = 1` dichotomy) of Section 3 of Dereich and Kassing (`arXiv:2108.05643v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2108_05643.exists_strictTotalOrder_breaklineNormalSet`: existence of a strict
  total order on the finite breakline normal set `\mathcal{N}`.
- `Papers.arxiv_2108_05643.caseThreeFirstTuple`,
  `Papers.arxiv_2108_05643.caseThreeSecondIndexSet`,
  `Papers.arxiv_2108_05643.caseThreeSecondTuple`: the two width-`(n + 2)` families of
  effective tuples in Theorem 3.2(iii).
- `Papers.arxiv_2108_05643.caseThreeFirstTuple_perm_inj`,
  `Papers.arxiv_2108_05643.caseThreeSecondTuple_perm_inj`,
  `Papers.arxiv_2108_05643.caseThreeFirstTuple_perm_ne_caseThreeSecondTuple_perm`,
  `Papers.arxiv_2108_05643.caseThree_exists_perm`,
  `Papers.arxiv_2108_05643.caseThree_classification`,
  `Papers.arxiv_2108_05643.minimalRepCaseThreeEquiv`,
  `Papers.arxiv_2108_05643.minimalRep_case_three`: injectivity, disjointness, classification,
  and full bijection of Theorem 3.2(iii).
- `Papers.arxiv_2108_05643.oneDimPosNormal`,
  `Papers.arxiv_2108_05643.unitSphere_oneDim`,
  `Papers.arxiv_2108_05643.oneDimEffectiveTupleEquiv`,
  `Papers.arxiv_2108_05643.singleNormalOrientations_oneDim`,
  `Papers.arxiv_2108_05643.minimalRepOneDimCaseTwoEquiv`,
  `Papers.arxiv_2108_05643.oneDimFixedSignOrientationEquiv`,
  `Papers.arxiv_2108_05643.minimalRep_oneDim_dichotomy`: Remark 3.3 (`d_0 = 1`).

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 3 (lines 497–503 & 559–689):
  - Theorem 3.2(iii) (lines 497–502 & 559–673, Eq. ``): `caseThreeFirstTuple`,
    `caseThreeSecondIndexSet`, `caseThreeSecondTuple`, `minimalRepCaseThreeEquiv`,
    `minimalRep_case_three`.
  - Remark 3.3 (lines 676–689): `oneDimPosNormal`, `unitSphere_oneDim`,
    `oneDimEffectiveTupleEquiv`, `singleNormalOrientations_oneDim`,
    `oneDimFixedSignOrientationEquiv`, `minimalRep_oneDim_dichotomy`.

## Formalization Notes

None.
-/

public section

open Function Module Set
open scoped InnerProductSpace

namespace Papers.arxiv_2108_05643

/-! ### `Fin` and `EffectiveTuple` private helpers -/

private lemma castAdd_ne_natAdd {n k : ℕ} (i : Fin n) (l : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd n l := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private lemma natAdd_ne_castAdd {n k : ℕ} (l : Fin k) (i : Fin n) :
    Fin.natAdd n l ≠ Fin.castAdd k i := (castAdd_ne_natAdd i l).symm

private lemma natAdd_inj {n k : ℕ} {l₁ l₂ : Fin k}
    (h : Fin.natAdd n l₁ = Fin.natAdd n l₂) : l₁ = l₂ :=
  Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; omega)

private lemma normals_eq_of_breakline_eq {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {E : EffectiveTuple O d₁} {j : Fin d₁} {B : Breakline d₀} (h : E.breakline j = B) :
    E.normals j = B.1 := by rw [EffectiveTuple.breakline_apply] at h; exact congrArg Prod.fst h

private lemma offsets_eq_of_breakline_eq {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {E : EffectiveTuple O d₁} {j : Fin d₁} {B : Breakline d₀} (h : E.breakline j = B) :
    E.offsets j = B.2 := by rw [EffectiveTuple.breakline_apply] at h; exact congrArg Prod.snd h

private lemma effectiveTuple_ext_addCases {d₀ n : ℕ} {O : OrientationCone d₀}
    {E₁ E₂ : EffectiveTuple O (n + 2)}
    (hn_c : ∀ i : Fin n, E₁.normals (Fin.castAdd 2 i) = E₂.normals (Fin.castAdd 2 i))
    (hn_0 : E₁.normals (Fin.natAdd n 0) = E₂.normals (Fin.natAdd n 0))
    (hn_1 : E₁.normals (Fin.natAdd n 1) = E₂.normals (Fin.natAdd n 1))
    (ho_c : ∀ i : Fin n, E₁.offsets (Fin.castAdd 2 i) = E₂.offsets (Fin.castAdd 2 i))
    (ho_0 : E₁.offsets (Fin.natAdd n 0) = E₂.offsets (Fin.natAdd n 0))
    (ho_1 : E₁.offsets (Fin.natAdd n 1) = E₂.offsets (Fin.natAdd n 1))
    (hk_c : ∀ i : Fin n, E₁.kinks (Fin.castAdd 2 i) = E₂.kinks (Fin.castAdd 2 i))
    (hk_0 : E₁.kinks (Fin.natAdd n 0) = E₂.kinks (Fin.natAdd n 0))
    (hk_1 : E₁.kinks (Fin.natAdd n 1) = E₂.kinks (Fin.natAdd n 1))
    (hσ_c : ∀ i : Fin n, E₁.orientations (Fin.castAdd 2 i) = E₂.orientations (Fin.castAdd 2 i))
    (hσ_0 : E₁.orientations (Fin.natAdd n 0) = E₂.orientations (Fin.natAdd n 0))
    (hσ_1 : E₁.orientations (Fin.natAdd n 1) = E₂.orientations (Fin.natAdd n 1))
    (hb : E₁.outBias = E₂.outBias) : E₁ = E₂ :=
  EffectiveTuple.ext
    (funext (Fin.addCases hn_c fun l ↦ by fin_cases l <;> assumption))
    (funext (Fin.addCases ho_c fun l ↦ by fin_cases l <;> assumption))
    (funext (Fin.addCases hk_c fun l ↦ by fin_cases l <;> assumption))
    (funext (Fin.addCases hσ_c fun l ↦ by fin_cases l <;> assumption)) hb

private lemma perm_castAdd_eq_of_natAdd_ne {d₀ n : ℕ} {O : OrientationCone d₀}
    {S : Fin n → Breakline d₀} (hInj : Function.Injective S)
    {E₁ E₂ : EffectiveTuple O (n + 2)} {π : Equiv.Perm (Fin (n + 2))}
    (hπ : E₂ = E₁.perm π) (i : Fin n)
    (h1 : ∀ j : Fin n, E₁.breakline (Fin.castAdd 2 j) = S j)
    (h2 : E₂.breakline (Fin.castAdd 2 i) = S i)
    (hu0 : E₁.breakline (Fin.natAdd n 0) ≠ S i)
    (hu1 : E₁.breakline (Fin.natAdd n 1) ≠ S i) :
    π (Fin.castAdd 2 i) = Fin.castAdd 2 i := by
  have hB := congrArg (fun E ↦ E.breakline (Fin.castAdd 2 i)) hπ
  rw [EffectiveTuple.perm_breakline, h2] at hB
  refine Fin.addCases (m := n) (n := 2) (motive := fun k ↦
      E₁.breakline k = S i → k = Fin.castAdd 2 i)
    (fun j hj ↦ congrArg (Fin.castAdd 2) (hInj ((h1 j).symm.trans hj)))
    (fun l hl ↦ False.elim (by fin_cases l <;> [exact hu0 hl; exact hu1 hl]))
    (π (Fin.castAdd 2 i)) hB.symm

private lemma kink_castAdd_add_extra {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (E : EffectiveTuple O (n + 2)) (hE : effectiveTupleResponse E = f)
    (hB : ∀ i : Fin n, E.breakline (Fin.castAdd 2 i) = S i) (j : Fin n) :
    E.kinks (Fin.castAdd 2 j) +
      (if E.breakline (Fin.natAdd n 0) = S j then E.kinks (Fin.natAdd n 0) else 0) +
      (if E.breakline (Fin.natAdd n 1) = S j then E.kinks (Fin.natAdd n 1) else 0) = Δ j := by
  have hk := sum_kinks_eq_stdBreaklineKink hStd E hE (S j)
  rw [stdBreaklineKink_apply_eq hStd.injective_breaklines Δ j, Fin.sum_univ_add,
    Fin.sum_univ_two, Finset.sum_eq_single j] at hk
  · rw [hB j, ite_eq_left rfl] at hk; linarith
  · intro i _ hij; rw [hB i, ite_eq_right (fun h ↦ hij (hStd.injective_breaklines h))]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ j))

private lemma sum_extra_kinks_eq_zero_of_notMem {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (E : EffectiveTuple O (n + 2)) (hE : effectiveTupleResponse E = f)
    (hB : ∀ i : Fin n, E.breakline (Fin.castAdd 2 i) = S i)
    {l : Fin 2} (hnot : E.breakline (Fin.natAdd n l) ∉ Set.range S) :
    (if E.breakline (Fin.natAdd n 0) = E.breakline (Fin.natAdd n l)
      then E.kinks (Fin.natAdd n 0) else 0) +
    (if E.breakline (Fin.natAdd n 1) = E.breakline (Fin.natAdd n l)
      then E.kinks (Fin.natAdd n 1) else 0) = 0 := by
  have hk := sum_kinks_eq_stdBreaklineKink hStd E hE (E.breakline (Fin.natAdd n l))
  have hall : ∀ i : Fin n, S i ≠ E.breakline (Fin.natAdd n l) := fun i h ↦ hnot ⟨i, h⟩
  rw [stdBreaklineKink_eq_zero_of_forall_ne S Δ hall, Fin.sum_univ_add, Fin.sum_univ_two] at hk
  have hsum0 : (∑ i : Fin n, if E.breakline (Fin.castAdd 2 i) = E.breakline (Fin.natAdd n l)
      then E.kinks (Fin.castAdd 2 i) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hB i, ite_eq_right (hall i)]
  rw [hsum0, zero_add] at hk; exact hk

/-! ### Strict total order on `\mathcal{N}` and slope-exclusion helpers -/

/-- Every breakline normal set `\mathcal{N} = \mathrm{range}(\mathfrak{n})` admits a strict
total order (used for the ordering `<` on `\mathcal{N}` in Theorem 3.2(iii), line 501). -/
theorem exists_strictTotalOrder_breaklineNormalSet {d₀ n : ℕ} (S : Fin n → Breakline d₀) :
    ∃ ltN : breaklineNormalSet S → breaklineNormalSet S → Prop,
      IsStrictTotalOrder (breaklineNormalSet S) ltN := by
  classical
  let mf (m : breaklineNormalSet S) : (Finset.univ.filter fun j : Fin n ↦ (S j).1 = m.1).Nonempty :=
    let ⟨j, hj⟩ := mem_breaklineNormalSet_iff.mp m.2
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let idx (m : breaklineNormalSet S) : Fin n :=
    (Finset.univ.filter fun j : Fin n ↦ (S j).1 = m.1).min' (mf m)
  have hidx_inj : Function.Injective idx := fun m₁ m₂ hEq ↦ Subtype.ext <| by
    have hspec (m : breaklineNormalSet S) : (S (idx m)).1 = m.1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (mf m))).2
    rw [← hspec m₁, hEq, hspec m₂]
  let ltN : breaklineNormalSet S → breaklineNormalSet S → Prop := fun m₁ m₂ ↦ idx m₁ < idx m₂
  have _ : Std.Trichotomous ltN := ⟨fun _ _ h1 h2 ↦
    hidx_inj (((lt_trichotomy _ _).resolve_left h1).resolve_right h2)⟩
  have _ : Std.Irrefl ltN := ⟨fun _ h ↦ lt_irrefl _ h⟩
  have _ : IsTrans (breaklineNormalSet S) ltN := ⟨fun _ _ _ ↦ lt_trans⟩
  have _ : IsStrictOrder (breaklineNormalSet S) ltN := IsStrictOrder.mk
  exact ⟨ltN, IsStrictTotalOrder.mk⟩

/-- When `J(\mathfrak{m}) = \emptyset` for all `\mathfrak{m} \in \mathcal{N}`, the flipped
slope `a_\sigma` cannot lie in `\mathbb{R}\mathfrak{m}` for any `\sigma \in \{\pm 1\}^n`. -/
theorem flippedSlope_not_mem_span_of_singleNormalOrientations_empty {d₀ n : ℕ}
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀}
    (hJm : ∀ m ∈ breaklineNormalSet S,
      singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    {σ : Fin n → ℝ} (hσ : IsOrientationVec σ) {m : InputSpace d₀}
    (hm : m ∈ breaklineNormalSet S) :
    flippedSlope (fun j ↦ (S j).1) Δ a σ ∉ Submodule.span ℝ {m} := fun hspan ↦
  Set.notMem_empty σ (hJm m hm ▸ mem_singleNormalOrientations_iff.mpr ⟨hσ, hspan⟩)

/-- When `J(\mathfrak{m}) = \emptyset` for all `\mathfrak{m} \in \mathcal{N}`, `a_\sigma \neq 0`
for every `\sigma \in \{\pm 1\}^n`. -/
theorem flippedSlope_ne_zero_of_singleNormalOrientations_empty {d₀ n : ℕ}
    {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀}
    {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S,
      singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    {σ : Fin n → ℝ} (hσ : IsOrientationVec σ) :
    flippedSlope (fun j ↦ (S j).1) Δ a σ ≠ 0 := fun h0 ↦
  flippedSlope_not_mem_span_of_singleNormalOrientations_empty hJm hσ
    (mem_breaklineNormalSet_iff.mpr ⟨⟨0, hStd.pos_width⟩, rfl⟩)
    (h0.symm ▸ Submodule.zero_mem _)

/-- When `J(\mathfrak{m}) = \emptyset` for all `\mathfrak{m} \in \mathcal{N}`, the positive
unit normal of `a_\sigma` lies outside `\mathcal{N}` (line 576). -/
theorem posNormal_flippedSlope_notMem_breaklineNormalSet {d₀ n : ℕ}
    {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀}
    {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ} (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S,
      singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    {σ : Fin n → ℝ} (hσ : IsOrientationVec σ) :
    O.posNormal (flippedSlope (fun j ↦ (S j).1) Δ a σ) ∉ breaklineNormalSet S := by
  intro hmem
  have ha0 := flippedSlope_ne_zero_of_singleNormalOrientations_empty hStd hJm hσ
  have hsmul : (O.orient (flippedSlope (fun j ↦ (S j).1) Δ a σ) *
      ‖flippedSlope (fun j ↦ (S j).1) Δ a σ‖) •
      O.posNormal (flippedSlope (fun j ↦ (S j).1) Δ a σ) ∈
      Submodule.span ℝ {O.posNormal (flippedSlope (fun j ↦ (S j).1) Δ a σ)} :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [O.smul_posNormal_eq ha0] at hsmul
  exact flippedSlope_not_mem_span_of_singleNormalOrientations_empty hJm hσ hmem hsmul

private lemma eq_posNormal_and_orient_mul_norm_of_eq_smul {d₀ : ℕ} {O : OrientationCone d₀}
    {v m : InputSpace d₀} {c : ℝ} (hm : m ∈ O.unitSphere) (hc : c ≠ 0) (hv : v = c • m) :
    c = O.orient v * ‖v‖ ∧ m = O.posNormal v := by
  have hm_pos := O.mem_posSet_of_mem_unitSphere hm
  have hnorm : ‖v‖ = |c| := by
    rw [hv, norm_smul, Real.norm_eq_abs, O.norm_eq_one_of_mem_unitSphere hm, mul_one]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hor := O.orient_of_neg_mem_posSet ((show -v = (-c) • m from by rw [hv, neg_smul]) ▸
      O.smul_mem (neg_pos.mpr hc_neg) hm_pos)
    refine ⟨by rw [hor, hnorm, abs_of_neg hc_neg]; ring, ?_⟩
    rw [O.posNormal_def, hor, hnorm, abs_of_neg hc_neg, hv, smul_smul,
      show -1 / -c * c = 1 from by field_simp [hc], one_smul]
  · have hor := O.orient_of_mem_posSet (hv ▸ O.smul_mem hc_pos hm_pos)
    refine ⟨by rw [hor, hnorm, abs_of_pos hc_pos, one_mul], ?_⟩
    rw [O.posNormal_def, hor, hnorm, abs_of_pos hc_pos, hv, smul_smul,
      show 1 / c * c = 1 from by field_simp [hc], one_smul]

/-- Unique pair of coefficients `(d₁, d₂)` expressing `w ∈ \mathrm{span}\{u, v\}` for distinct
unit vectors `u, v ∈ \mathcal{O}_+^1`. -/
theorem exists_unique_pair_coeff_of_mem_span {d₀ : ℕ} {O : OrientationCone d₀}
    {u v w : InputSpace d₀} (hu : u ∈ O.unitSphere) (hv : v ∈ O.unitSphere) (huv : u ≠ v)
    (hw : w ∈ Submodule.span ℝ {u, v}) : ∃! d : ℝ × ℝ, w = d.1 • u + d.2 • v := by
  obtain ⟨d₁, d₂, hd⟩ := Submodule.mem_span_pair.mp hw
  refine ⟨(d₁, d₂), hd.symm, fun ⟨e₁, e₂⟩ he ↦ ?_⟩
  have hlin := LinearIndependent.pair_iff.mp (O.linearIndependent_pair_of_mem_unitSphere hu hv huv)
  have hdiff : (e₁ - d₁) • u + (e₂ - d₂) • v = 0 := by
    rw [sub_smul, sub_smul]; calc e₁ • u - d₁ • u + (e₂ • v - d₂ • v)
        = (e₁ • u + e₂ • v) - (d₁ • u + d₂ • v) := by abel
      _ = 0 := by rw [← he, ← hd, sub_self]
  obtain ⟨h1, h2⟩ := hlin (e₁ - d₁) (e₂ - d₂) hdiff
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- Canonical coordinate pair `(δ₁, δ₂)` for `w` in the span of `{u, v}` (defaulting to `(0, 0)`
if `w ∉ \mathrm{span}\{u, v\}`). -/
noncomputable def pairSpanCoords {d₀ : ℕ} (u v w : InputSpace d₀) : ℝ × ℝ := by
  classical
  exact if h : ∃ d : ℝ × ℝ, w = d.1 • u + d.2 • v then Classical.choose h else (0, 0)

/-- Span reconstruction for `pairSpanCoords u v w` when `w ∈ \mathrm{span}\{u, v\}`. -/
theorem pairSpanCoords_spec {d₀ : ℕ} {u v w : InputSpace d₀}
    (hw : w ∈ Submodule.span ℝ {u, v}) :
    w = (pairSpanCoords u v w).1 • u + (pairSpanCoords u v w).2 • v := by
  classical
  have hex : ∃ d : ℝ × ℝ, w = d.1 • u + d.2 • v :=
    let ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hw; ⟨(c₁, c₂), hc.symm⟩
  simp only [pairSpanCoords]; split_ifs; exact Classical.choose_spec hex

/-- Uniqueness of `pairSpanCoords u v w` for distinct `u, v ∈ \mathcal{O}_+^1`. -/
theorem pairSpanCoords_unique {d₀ : ℕ} {O : OrientationCone d₀}
    {u v w : InputSpace d₀} (hu : u ∈ O.unitSphere) (hv : v ∈ O.unitSphere) (huv : u ≠ v)
    {d₁ d₂ : ℝ} (hw : w = d₁ • u + d₂ • v) :
    pairSpanCoords u v w = (d₁, d₂) := by
  have hspan : w ∈ Submodule.span ℝ {u, v} := Submodule.mem_span_pair.mpr ⟨d₁, d₂, hw.symm⟩
  obtain ⟨_, -, huniq⟩ := exists_unique_pair_coeff_of_mem_span hu hv huv hspan
  exact (huniq (pairSpanCoords u v w) (pairSpanCoords_spec hspan)).trans (huniq (d₁, d₂) hw).symm

section CaseThree

variable {d₀ n : ℕ} {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ}
  {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}

/-! ### Theorem 3.2(iii), First Construction: `\{\pm 1\}^n \times \mathbb{R}` -/

/-- Effective tuple with `n + 2` neurons constructed from `(\sigma, r) ∈ \{\pm 1\}^n \times`
`\mathbb{R}` (lines 561–576): first `n` neurons carry the breaklines of `f` with orientations
`\sigma`, while neurons `n` and `n + 1` share `(\mathrm{posNormal}(a_\sigma), r)` with
orientations `+1` and `-1`. -/
noncomputable def caseThreeFirstTuple (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) : EffectiveTuple O (n + 2) :=
  let σ := sr.1.1; let hσ := sr.1.2; let r := sr.2
  let aσ := flippedSlope (fun j ↦ (S j).1) Δ a σ
  let haσ := flippedSlope_ne_zero_of_singleNormalOrientations_empty hStd hJm hσ
  let dσ := O.orient aσ * ‖aσ‖
  have hdσ_ne : dσ ≠ 0 := mul_ne_zero
    (by rcases O.orient_eq_one_or_neg_one haσ with h | h <;> [rw [h]; rw [h]] <;> norm_num)
    (norm_ne_zero_iff.mpr haσ)
  let normalsVec := Fin.addCases (fun i ↦ (S i).1) (fun _ ↦ O.posNormal aσ)
  let kinksVec := Fin.addCases Δ ![dσ, -dσ]
  let orientVec := Fin.addCases σ ![1, -1]
  { normals := normalsVec
    normals_mem := Fin.addCases (m := n) (n := 2) (motive := fun k ↦ normalsVec k ∈ O.unitSphere)
      (fun i ↦ by dsimp only [normalsVec]; rw [Fin.addCases_left]; exact hStd.normals_mem i)
      (fun _ ↦ by
        dsimp only [normalsVec]; rw [Fin.addCases_right]; exact O.posNormal_mem_unitSphere haσ)
    offsets := Fin.addCases (fun i ↦ (S i).2) (fun _ ↦ r)
    kinks := kinksVec
    kinks_ne_zero := Fin.addCases (m := n) (n := 2) (motive := fun k ↦ kinksVec k ≠ 0)
      (fun i ↦ by dsimp only [kinksVec]; rw [Fin.addCases_left]; exact hStd.kinks_ne_zero i)
      (fun l ↦ by
        dsimp only [kinksVec]; rw [Fin.addCases_right]; fin_cases l <;> simpa using hdσ_ne)
    orientations := orientVec
    orientations_mem := Fin.addCases (m := n) (n := 2)
      (motive := fun k ↦ orientVec k = 1 ∨ orientVec k = -1)
      (fun i ↦ by
        dsimp only [orientVec]; rw [Fin.addCases_left]; exact (isOrientationVec_iff.mp hσ) i)
      (fun l ↦ by dsimp only [orientVec]; rw [Fin.addCases_right]; fin_cases l <;> simp)
    outBias := dσ * r + flippedBias (fun j ↦ (S j).2) Δ b σ }

section FirstTupleSimp
variable (hStd : IsStdRep O f S Δ a b)
  (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
  (sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ)

@[simp] theorem caseThreeFirstTuple_normals_castAdd (i : Fin n) :
    (caseThreeFirstTuple hStd hJm sr).normals (Fin.castAdd 2 i) = (S i).1 := by
  dsimp only [caseThreeFirstTuple]; exact Fin.addCases_left i
@[simp] theorem caseThreeFirstTuple_normals_natAdd (l : Fin 2) :
    (caseThreeFirstTuple hStd hJm sr).normals (Fin.natAdd n l) =
      O.posNormal (flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1) := by
  dsimp only [caseThreeFirstTuple]; exact Fin.addCases_right l
@[simp] theorem caseThreeFirstTuple_offsets_castAdd (i : Fin n) :
    (caseThreeFirstTuple hStd hJm sr).offsets (Fin.castAdd 2 i) = (S i).2 := by
  dsimp only [caseThreeFirstTuple]; exact Fin.addCases_left i
@[simp] theorem caseThreeFirstTuple_offsets_natAdd (l : Fin 2) :
    (caseThreeFirstTuple hStd hJm sr).offsets (Fin.natAdd n l) = sr.2 := by
  dsimp only [caseThreeFirstTuple]; exact Fin.addCases_right l
/-- Breakline of `Fin.castAdd 2 i` in `caseThreeFirstTuple`. -/
theorem caseThreeFirstTuple_breakline_castAdd (i : Fin n) :
    (caseThreeFirstTuple hStd hJm sr).breakline (Fin.castAdd 2 i) = S i := by
  rw [EffectiveTuple.breakline_apply, caseThreeFirstTuple_normals_castAdd,
    caseThreeFirstTuple_offsets_castAdd]
/-- Breakline of `Fin.natAdd n l` in `caseThreeFirstTuple`. -/
theorem caseThreeFirstTuple_breakline_natAdd (l : Fin 2) :
    (caseThreeFirstTuple hStd hJm sr).breakline (Fin.natAdd n l) =
      (O.posNormal (flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1), sr.2) := by
  rw [EffectiveTuple.breakline_apply, caseThreeFirstTuple_normals_natAdd,
    caseThreeFirstTuple_offsets_natAdd]
@[simp] theorem caseThreeFirstTuple_kinks_castAdd (i : Fin n) :
    (caseThreeFirstTuple hStd hJm sr).kinks (Fin.castAdd 2 i) = Δ i := by
  dsimp only [caseThreeFirstTuple]; exact Fin.addCases_left i
@[simp] theorem caseThreeFirstTuple_kinks_natAdd_zero :
    (caseThreeFirstTuple hStd hJm sr).kinks (Fin.natAdd n 0) =
      O.orient (flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1) *
        ‖flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1‖ := by
  dsimp only [caseThreeFirstTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeFirstTuple_kinks_natAdd_one :
    (caseThreeFirstTuple hStd hJm sr).kinks (Fin.natAdd n 1) =
      -(O.orient (flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1) *
        ‖flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1‖) := by
  dsimp only [caseThreeFirstTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeFirstTuple_orientations_castAdd (i : Fin n) :
    (caseThreeFirstTuple hStd hJm sr).orientations (Fin.castAdd 2 i) = sr.1.1 i := by
  dsimp only [caseThreeFirstTuple]; exact Fin.addCases_left i
@[simp] theorem caseThreeFirstTuple_orientations_natAdd_zero :
    (caseThreeFirstTuple hStd hJm sr).orientations (Fin.natAdd n 0) = 1 := by
  dsimp only [caseThreeFirstTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeFirstTuple_orientations_natAdd_one :
    (caseThreeFirstTuple hStd hJm sr).orientations (Fin.natAdd n 1) = -1 := by
  dsimp only [caseThreeFirstTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeFirstTuple_outBias :
    (caseThreeFirstTuple hStd hJm sr).outBias =
      O.orient (flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1) *
        ‖flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1‖ * sr.2 +
        flippedBias (fun j ↦ (S j).2) Δ b sr.1.1 := by rfl

end FirstTupleSimp

/-- The `(n + 2)`-neuron effective tuple `caseThreeFirstTuple hStd hJm sr` realizes `f`. -/
theorem effectiveTupleResponse_caseThreeFirstTuple (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) :
    effectiveTupleResponse (caseThreeFirstTuple hStd hJm sr) = f := by
  let aσ := flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1
  have haσ := flippedSlope_ne_zero_of_singleNormalOrientations_empty hStd hJm sr.1.2
  ext x
  rw [stdRep_orientation_flip hStd sr.1.2 x, effectiveTupleResponse_apply, effectiveResponse_apply,
    effectiveResponse_apply, zero_add, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [caseThreeFirstTuple_outBias, caseThreeFirstTuple_kinks_castAdd,
    caseThreeFirstTuple_kinks_natAdd_zero, caseThreeFirstTuple_kinks_natAdd_one,
    caseThreeFirstTuple_orientations_castAdd, caseThreeFirstTuple_orientations_natAdd_zero,
    caseThreeFirstTuple_orientations_natAdd_one, caseThreeFirstTuple_normals_castAdd,
    caseThreeFirstTuple_normals_natAdd, caseThreeFirstTuple_offsets_castAdd,
    caseThreeFirstTuple_offsets_natAdd]
  have hpair := relu_pos_add_neg (O.orient aσ * ‖aσ‖) (-(O.orient aσ * ‖aσ‖))
    (⟪O.posNormal aσ, x⟫_ℝ - sr.2)
  rw [show O.orient aσ * ‖aσ‖ + -(O.orient aσ * ‖aσ‖) = 0 from by ring, zero_mul, zero_sub] at hpair
  have hinner : (O.orient aσ * ‖aσ‖) * ⟪O.posNormal aσ, x⟫_ℝ = ⟪aσ, x⟫_ℝ := by
    rw [← real_inner_smul_left, O.smul_posNormal_eq haσ]
  change _ + (_ + (_ + _)) = _ + ⟪aσ, x⟫_ℝ + _; linarith [hpair, hinner]

private lemma caseThreeFirstTuple_breakline_extra_ne (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) (i : Fin n) (l : Fin 2) :
    (caseThreeFirstTuple hStd hJm sr).breakline (Fin.natAdd n l) ≠ S i := fun h ↦
  posNormal_flippedSlope_notMem_breaklineNormalSet hStd hJm sr.1.2 <| by
    rw [caseThreeFirstTuple_breakline_natAdd] at h
    have hm := congrArg Prod.fst h; dsimp only at hm; rw [hm]
    exact mem_breaklineNormalSet_iff.mpr ⟨i, rfl⟩

/-- Every breakline `S i` of `f` has multiplicity `1` in `caseThreeFirstTuple hStd hJm sr`. -/
theorem breaklineMult_caseThreeFirstTuple_std (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) (i : Fin n) :
    breaklineMult (caseThreeFirstTuple hStd hJm sr) (S i) = 1 := by
  classical
  rw [breaklineMult_eq_card_filter, Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_two]
  have hsum : (∑ j : Fin n,
      if (caseThreeFirstTuple hStd hJm sr).breakline (Fin.castAdd 2 j) = S i then 1 else 0) =
      1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      rw [caseThreeFirstTuple_breakline_castAdd,
        ite_eq_right (fun h ↦ hij (hStd.injective_breaklines h))]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  rw [hsum, ite_eq_right (caseThreeFirstTuple_breakline_extra_ne hStd hJm sr i 0),
    ite_eq_right (caseThreeFirstTuple_breakline_extra_ne hStd hJm sr i 1)]; ring

/-- The fresh breakline `(O.posNormal a_σ, r)` has multiplicity `2` in
`caseThreeFirstTuple hStd hJm sr`. -/
theorem breaklineMult_caseThreeFirstTuple_extra (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) :
    breaklineMult (caseThreeFirstTuple hStd hJm sr)
      (O.posNormal (flippedSlope (fun j ↦ (S j).1) Δ a sr.1.1), sr.2) = 2 := by
  classical
  rw [breaklineMult_eq_card_filter, Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_two,
    Finset.sum_eq_zero]
  · simp
  · intro j _
    rw [ite_eq_right (fun h ↦ caseThreeFirstTuple_breakline_extra_ne hStd hJm sr j 0
      ((caseThreeFirstTuple_breakline_natAdd hStd hJm sr 0).trans
        (h.symm.trans (caseThreeFirstTuple_breakline_castAdd hStd hJm sr j))))]

/-! ### Theorem 3.2(iii), Second Construction: `caseThreeSecondIndexSet` & `caseThreeSecondTuple` -/

/-- Second index set of Theorem 3.2(iii) (line 499):
`\bigcup_{\mathfrak{m}, \mathfrak{m}' \in \mathcal{N} : J(\mathfrak{m}, \mathfrak{m}') \neq
  \emptyset, \mathfrak{m} < \mathfrak{m}'} \{(\sigma, j_1, j_2) \in J(\mathfrak{m}, \mathfrak{m}')
  \times \mathbb{I}(\mathfrak{m}) \times \mathbb{I}(\mathfrak{m}') :
  \sigma_{j_1} = \sigma_{j_2} = 1\}`. -/
def caseThreeSecondIndexSet (S : Fin n → Breakline d₀) (Δ : Fin n → ℝ)
    (a : InputSpace d₀) (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop) :
    Set ((Fin n → ℝ) × Fin n × Fin n) :=
  ⋃ m : breaklineNormalSet S, ⋃ m' : breaklineNormalSet S,
    ⋃ (_ : (pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1).Nonempty),
    ⋃ (_ : ltN m m'),
    {p : (Fin n → ℝ) × Fin n × Fin n |
      p.1 ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1 ∧
      p.2.1 ∈ normalIndices (fun j ↦ (S j).1) m.1 ∧
      p.2.2 ∈ normalIndices (fun j ↦ (S j).1) m'.1 ∧
      p.1 p.2.1 = 1 ∧ p.1 p.2.2 = 1}

@[simp]
theorem mem_caseThreeSecondIndexSet_iff
    {ltN : breaklineNormalSet S → breaklineNormalSet S → Prop}
    {p : (Fin n → ℝ) × Fin n × Fin n} :
    p ∈ caseThreeSecondIndexSet S Δ a ltN ↔
      ltN ⟨(S p.2.1).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.1, rfl⟩⟩
          ⟨(S p.2.2).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.2, rfl⟩⟩ ∧
      p.1 ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a (S p.2.1).1 (S p.2.2).1 ∧
      p.1 p.2.1 = 1 ∧ p.1 p.2.2 = 1 := by
  simp only [caseThreeSecondIndexSet, Set.mem_iUnion, Set.mem_ofPred_eq, mem_normalIndices_iff,
    exists_prop]
  constructor
  · rintro ⟨m, m', -, hlt, hp1, hm, hm', h1, h2⟩
    have hme : (⟨(S p.2.1).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.1, rfl⟩⟩ :
        breaklineNormalSet S) = m := Subtype.ext hm
    have hm'e : (⟨(S p.2.2).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.2, rfl⟩⟩ :
        breaklineNormalSet S) = m' := Subtype.ext hm'
    rw [hme, hm'e]; exact ⟨hlt, hm.symm ▸ hm'.symm ▸ hp1, h1, h2⟩
  · rintro ⟨hlt, hp1, h1, h2⟩
    exact ⟨⟨(S p.2.1).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.1, rfl⟩⟩,
      ⟨(S p.2.2).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.2, rfl⟩⟩,
      ⟨p.1, hp1⟩, hlt, hp1, rfl, rfl, h1, h2⟩

/-- For `p ∈ caseThreeSecondIndexSet`, the breakline normals at `p.2.1` and `p.2.2` are distinct
(and hence `p.2.1 ≠ p.2.2`). -/
theorem caseThreeSecondIndexSet_normals_ne
    {ltN : breaklineNormalSet S → breaklineNormalSet S → Prop}
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] (p : caseThreeSecondIndexSet S Δ a ltN) :
    (S p.1.2.1).1 ≠ (S p.1.2.2).1 := fun hEq ↦ by
  have hlt := (mem_caseThreeSecondIndexSet_iff.mp p.2).1
  have hSub : (⟨(S p.1.2.1).1, mem_breaklineNormalSet_iff.mpr ⟨p.1.2.1, rfl⟩⟩ :
      breaklineNormalSet S) = ⟨(S p.1.2.2).1, mem_breaklineNormalSet_iff.mpr ⟨p.1.2.2, rfl⟩⟩ :=
    Subtype.ext hEq
  rw [hSub] at hlt; exact irrefl_of ltN _ hlt

/-- Non-vanishing of `(δ₁, δ₂)` and modified kinks `(Δ j₁ + δ₁, Δ j₂ + δ₂)` in
Eq. `` from `J(\mathfrak{m}) = \emptyset` for all `\mathfrak{m} \in \mathcal{N}`.
-/
theorem caseThreeSecond_coeffs_ne_zero
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    {ltN : breaklineNormalSet S → breaklineNormalSet S → Prop}
    (p : caseThreeSecondIndexSet S Δ a ltN) :
    let d := pairSpanCoords (S p.1.2.1).1 (S p.1.2.2).1
      (flippedSlope (fun j ↦ (S j).1) Δ a p.1.1)
    d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ Δ p.1.2.1 + d.1 ≠ 0 ∧ Δ p.1.2.2 + d.2 ≠ 0 := by
  let σ := p.1.1; let j₁ := p.1.2.1; let j₂ := p.1.2.2
  have hp := mem_caseThreeSecondIndexSet_iff.mp p.2
  have hp1 := mem_pairNormalOrientations_iff.mp hp.2.1
  let d := pairSpanCoords (S j₁).1 (S j₂).1 (flippedSlope (fun j ↦ (S j).1) Δ a σ)
  have hspec := pairSpanCoords_spec hp1.2
  have hm₁ : (S j₁).1 ∈ breaklineNormalSet S := mem_breaklineNormalSet_iff.mpr ⟨j₁, rfl⟩
  have hm₂ : (S j₂).1 ∈ breaklineNormalSet S := mem_breaklineNormalSet_iff.mpr ⟨j₂, rfl⟩
  have not_span (τ : Fin n → ℝ) (hτ : IsOrientationVec τ) (k : Fin n)
      (hk : (S k).1 ∈ breaklineNormalSet S) (c : ℝ)
      (hc : flippedSlope (fun j ↦ (S j).1) Δ a τ = c • (S k).1) : False :=
    flippedSlope_not_mem_span_of_singleNormalOrientations_empty hJm hτ hk
      (by rw [hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine ⟨fun h0 ↦ not_span σ hp1.1 j₂ hm₂ d.2 (by rw [hspec, h0, zero_smul, zero_add]),
    fun h0 ↦ not_span σ hp1.1 j₁ hm₁ d.1 (by rw [hspec, h0, zero_smul, add_zero]),
    fun h0 ↦ not_span (flipSignAt σ j₁) (isOrientationVec_flipSignAt hp1.1 j₁) j₂ hm₂ d.2 ?_,
    fun h0 ↦ not_span (flipSignAt σ j₂) (isOrientationVec_flipSignAt hp1.1 j₂) j₁ hm₁ d.1 ?_⟩
  · rw [flippedSlope_flipSignAt (fun j ↦ (S j).1) Δ a hp1.1 j₁, hp.2.2.1, one_mul, hspec,
      show d.1 • (S j₁).1 + d.2 • (S j₂).1 + Δ j₁ • (S j₁).1 =
        (Δ j₁ + d.1) • (S j₁).1 + d.2 • (S j₂).1 from by rw [add_smul]; abel,
      h0, zero_smul, zero_add]
  · rw [flippedSlope_flipSignAt (fun j ↦ (S j).1) Δ a hp1.1 j₂, hp.2.2.2, one_mul, hspec,
      show d.1 • (S j₁).1 + d.2 • (S j₂).1 + Δ j₂ • (S j₂).1 =
        d.1 • (S j₁).1 + (Δ j₂ + d.2) • (S j₂).1 from by rw [add_smul]; abel,
      h0, zero_smul, add_zero]

/-- Effective tuple with `n + 2` neurons constructed from `p ∈ caseThreeSecondIndexSet S Δ a ltN`
(lines 579–602, Eq. ``). -/
noncomputable def caseThreeSecondTuple (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    (p : caseThreeSecondIndexSet S Δ a ltN) : EffectiveTuple O (n + 2) :=
  let σ := p.1.1; let j₁ := p.1.2.1; let j₂ := p.1.2.2
  let d := pairSpanCoords (S j₁).1 (S j₂).1 (flippedSlope (fun j ↦ (S j).1) Δ a σ)
  have hp1 := mem_pairNormalOrientations_iff.mp (mem_caseThreeSecondIndexSet_iff.mp p.2).2.1
  have hne := caseThreeSecond_coeffs_ne_zero hJm p
  let normalsVec := Fin.addCases (fun i ↦ (S i).1) ![(S j₁).1, (S j₂).1]
  let kinksVec := Fin.addCases
    (fun i ↦ if i = j₁ then Δ j₁ + d.1 else if i = j₂ then Δ j₂ + d.2 else Δ i) ![-d.1, -d.2]
  let orientVec := Fin.addCases σ ![-1, -1]
  { normals := normalsVec
    normals_mem := Fin.addCases (m := n) (n := 2) (motive := fun k ↦ normalsVec k ∈ O.unitSphere)
      (fun i ↦ by dsimp only [normalsVec]; rw [Fin.addCases_left]; exact hStd.normals_mem i)
      (fun l ↦ by
        dsimp only [normalsVec]; rw [Fin.addCases_right]
        fin_cases l <;> [exact hStd.normals_mem j₁; exact hStd.normals_mem j₂])
    offsets := Fin.addCases (fun i ↦ (S i).2) ![(S j₁).2, (S j₂).2]
    kinks := kinksVec
    kinks_ne_zero := Fin.addCases (m := n) (n := 2) (motive := fun k ↦ kinksVec k ≠ 0)
      (fun i ↦ by
        dsimp only [kinksVec]; rw [Fin.addCases_left]
        split_ifs <;> [exact hne.2.2.1; exact hne.2.2.2; exact hStd.kinks_ne_zero i])
      (fun l ↦ by
        dsimp only [kinksVec]; rw [Fin.addCases_right]
        fin_cases l <;> [simpa using neg_ne_zero.mpr hne.1; simpa using neg_ne_zero.mpr hne.2.1])
    orientations := orientVec
    orientations_mem := Fin.addCases (m := n) (n := 2)
      (motive := fun k ↦ orientVec k = 1 ∨ orientVec k = -1)
      (fun i ↦ by
        dsimp only [orientVec]; rw [Fin.addCases_left]; exact (isOrientationVec_iff.mp hp1.1) i)
      (fun l ↦ by dsimp only [orientVec]; rw [Fin.addCases_right]; fin_cases l <;> simp)
    outBias := d.1 * (S j₁).2 + d.2 * (S j₂).2 + flippedBias (fun j ↦ (S j).2) Δ b σ }

section SecondTupleSimp
variable (hStd : IsStdRep O f S Δ a b)
  (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
  (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
  (p : caseThreeSecondIndexSet S Δ a ltN)

@[simp] theorem caseThreeSecondTuple_normals_castAdd (i : Fin n) :
    (caseThreeSecondTuple hStd hJm ltN p).normals (Fin.castAdd 2 i) = (S i).1 := by
  dsimp only [caseThreeSecondTuple]; exact Fin.addCases_left i
@[simp] theorem caseThreeSecondTuple_normals_natAdd_zero :
    (caseThreeSecondTuple hStd hJm ltN p).normals (Fin.natAdd n 0) = (S p.1.2.1).1 := by
  dsimp only [caseThreeSecondTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeSecondTuple_normals_natAdd_one :
    (caseThreeSecondTuple hStd hJm ltN p).normals (Fin.natAdd n 1) = (S p.1.2.2).1 := by
  dsimp only [caseThreeSecondTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeSecondTuple_offsets_castAdd (i : Fin n) :
    (caseThreeSecondTuple hStd hJm ltN p).offsets (Fin.castAdd 2 i) = (S i).2 := by
  dsimp only [caseThreeSecondTuple]; exact Fin.addCases_left i
@[simp] theorem caseThreeSecondTuple_offsets_natAdd_zero :
    (caseThreeSecondTuple hStd hJm ltN p).offsets (Fin.natAdd n 0) = (S p.1.2.1).2 := by
  dsimp only [caseThreeSecondTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeSecondTuple_offsets_natAdd_one :
    (caseThreeSecondTuple hStd hJm ltN p).offsets (Fin.natAdd n 1) = (S p.1.2.2).2 := by
  dsimp only [caseThreeSecondTuple]; rw [Fin.addCases_right]; rfl
/-- Breakline of `Fin.castAdd 2 i` in `caseThreeSecondTuple`. -/
theorem caseThreeSecondTuple_breakline_castAdd (i : Fin n) :
    (caseThreeSecondTuple hStd hJm ltN p).breakline (Fin.castAdd 2 i) = S i := by
  rw [EffectiveTuple.breakline_apply, caseThreeSecondTuple_normals_castAdd,
    caseThreeSecondTuple_offsets_castAdd]
/-- Breakline of `Fin.natAdd n 0` in `caseThreeSecondTuple`. -/
theorem caseThreeSecondTuple_breakline_natAdd_zero :
    (caseThreeSecondTuple hStd hJm ltN p).breakline (Fin.natAdd n 0) = S p.1.2.1 := by
  rw [EffectiveTuple.breakline_apply, caseThreeSecondTuple_normals_natAdd_zero,
    caseThreeSecondTuple_offsets_natAdd_zero]
/-- Breakline of `Fin.natAdd n 1` in `caseThreeSecondTuple`. -/
theorem caseThreeSecondTuple_breakline_natAdd_one :
    (caseThreeSecondTuple hStd hJm ltN p).breakline (Fin.natAdd n 1) = S p.1.2.2 := by
  rw [EffectiveTuple.breakline_apply, caseThreeSecondTuple_normals_natAdd_one,
    caseThreeSecondTuple_offsets_natAdd_one]
@[simp] theorem caseThreeSecondTuple_orientations_castAdd (i : Fin n) :
    (caseThreeSecondTuple hStd hJm ltN p).orientations (Fin.castAdd 2 i) = p.1.1 i := by
  dsimp only [caseThreeSecondTuple]; exact Fin.addCases_left i
@[simp] theorem caseThreeSecondTuple_orientations_natAdd_zero :
    (caseThreeSecondTuple hStd hJm ltN p).orientations (Fin.natAdd n 0) = -1 := by
  dsimp only [caseThreeSecondTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeSecondTuple_orientations_natAdd_one :
    (caseThreeSecondTuple hStd hJm ltN p).orientations (Fin.natAdd n 1) = -1 := by
  dsimp only [caseThreeSecondTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeSecondTuple_kinks_castAdd (i : Fin n) :
    (caseThreeSecondTuple hStd hJm ltN p).kinks (Fin.castAdd 2 i) =
      let d := pairSpanCoords (S p.1.2.1).1 (S p.1.2.2).1
        (flippedSlope (fun j ↦ (S j).1) Δ a p.1.1)
      if i = p.1.2.1 then Δ p.1.2.1 + d.1 else if i = p.1.2.2 then Δ p.1.2.2 + d.2 else Δ i := by
  dsimp only [caseThreeSecondTuple]; exact Fin.addCases_left i
@[simp] theorem caseThreeSecondTuple_kinks_natAdd_zero :
    (caseThreeSecondTuple hStd hJm ltN p).kinks (Fin.natAdd n 0) =
      -(pairSpanCoords (S p.1.2.1).1 (S p.1.2.2).1
        (flippedSlope (fun j ↦ (S j).1) Δ a p.1.1)).1 := by
  dsimp only [caseThreeSecondTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeSecondTuple_kinks_natAdd_one :
    (caseThreeSecondTuple hStd hJm ltN p).kinks (Fin.natAdd n 1) =
      -(pairSpanCoords (S p.1.2.1).1 (S p.1.2.2).1
        (flippedSlope (fun j ↦ (S j).1) Δ a p.1.1)).2 := by
  dsimp only [caseThreeSecondTuple]; rw [Fin.addCases_right]; rfl
@[simp] theorem caseThreeSecondTuple_outBias :
    (caseThreeSecondTuple hStd hJm ltN p).outBias =
      let d := pairSpanCoords (S p.1.2.1).1 (S p.1.2.2).1
        (flippedSlope (fun j ↦ (S j).1) Δ a p.1.1)
      d.1 * (S p.1.2.1).2 + d.2 * (S p.1.2.2).2 +
        flippedBias (fun j ↦ (S j).2) Δ b p.1.1 := by rfl

end SecondTupleSimp

private lemma sum_eq_add_pair_of_eqOn_erase {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (g₁ g₂ : Fin n → ℝ) (hrest : ∀ i : Fin n, i ≠ k₁ → i ≠ k₂ → g₁ i = g₂ i) :
    (∑ i : Fin n, g₁ i) - ∑ i : Fin n, g₂ i = (g₁ k₁ - g₂ k₁) + (g₁ k₂ - g₂ k₂) := by
  classical
  have hk2 : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
  rw [← Finset.add_sum_erase Finset.univ g₁ (Finset.mem_univ k₁),
    ← Finset.add_sum_erase (Finset.univ.erase k₁) g₁ hk2,
    ← Finset.add_sum_erase Finset.univ g₂ (Finset.mem_univ k₁),
    ← Finset.add_sum_erase (Finset.univ.erase k₁) g₂ hk2]
  have hsum : ∑ i ∈ (Finset.univ.erase k₁).erase k₂, g₁ i =
      ∑ i ∈ (Finset.univ.erase k₁).erase k₂, g₂ i := Finset.sum_congr rfl fun i hi ↦
    hrest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [hsum]; ring

private lemma two_extra_response_sub (hStd : IsStdRep O f S Δ a b)
    (E : EffectiveTuple O (n + 2)) {k₁ k₂ : Fin n} (hk_ne : k₁ ≠ k₂)
    (hBn : ∀ i : Fin n, E.normals (Fin.castAdd 2 i) = (S i).1)
    (hBo : ∀ i : Fin n, E.offsets (Fin.castAdd 2 i) = (S i).2)
    (hn0 : E.normals (Fin.natAdd n 0) = (S k₁).1) (ho0 : E.offsets (Fin.natAdd n 0) = (S k₁).2)
    (hn1 : E.normals (Fin.natAdd n 1) = (S k₂).1) (ho1 : E.offsets (Fin.natAdd n 1) = (S k₂).2)
    (hσk1 : E.orientations (Fin.castAdd 2 k₁) = 1) (hσu0 : E.orientations (Fin.natAdd n 0) = -1)
    (hσk2 : E.orientations (Fin.castAdd 2 k₂) = 1) (hσu1 : E.orientations (Fin.natAdd n 1) = -1)
    (hΔ_other : ∀ i : Fin n, i ≠ k₁ → i ≠ k₂ → E.kinks (Fin.castAdd 2 i) = Δ i)
    (hΔ_k1 : E.kinks (Fin.castAdd 2 k₁) + E.kinks (Fin.natAdd n 0) = Δ k₁)
    (hΔ_k2 : E.kinks (Fin.castAdd 2 k₂) + E.kinks (Fin.natAdd n 1) = Δ k₂) (x : InputSpace d₀) :
    effectiveTupleResponse E x - f x =
      E.outBias - (-E.kinks (Fin.natAdd n 0)) * (S k₁).2 -
        (-E.kinks (Fin.natAdd n 1)) * (S k₂).2 +
      ⟪(-E.kinks (Fin.natAdd n 0)) • (S k₁).1 + (-E.kinks (Fin.natAdd n 1)) • (S k₂).1 -
        flippedSlope (fun j ↦ (S j).1) Δ a (fun i ↦ E.orientations (Fin.castAdd 2 i)), x⟫_ℝ -
      flippedBias (fun j ↦ (S j).2) Δ b (fun i ↦ E.orientations (Fin.castAdd 2 i)) := by
  let σ : Fin n → ℝ := fun i ↦ E.orientations (Fin.castAdd 2 i)
  have hσ_vec : IsOrientationVec σ :=
    isOrientationVec_iff.mpr fun i ↦ E.orientations_mem (Fin.castAdd 2 i)
  rw [stdRep_orientation_flip hStd hσ_vec x, effectiveTupleResponse_apply, effectiveResponse_apply,
    effectiveResponse_apply, zero_add, Fin.sum_univ_add, Fin.sum_univ_two]
  let g₁ : Fin n → ℝ := fun i ↦ E.kinks (Fin.castAdd 2 i) * Real.relu (σ i *
    (⟪E.normals (Fin.castAdd 2 i), x⟫_ℝ - E.offsets (Fin.castAdd 2 i)))
  let g₂ : Fin n → ℝ := fun i ↦ Δ i * Real.relu (σ i * (⟪(S i).1, x⟫_ℝ - (S i).2))
  have hdiff := sum_eq_add_pair_of_eqOn_erase hk_ne g₁ g₂ fun i hi1 hi2 ↦ by
    simp only [g₁, g₂, hΔ_other i hi1 hi2, hBn i, hBo i]
  have hg₁1 : g₁ k₁ = E.kinks (Fin.castAdd 2 k₁) * Real.relu (1 * (⟪(S k₁).1, x⟫_ℝ - (S k₁).2)) :=
    by simp only [g₁, σ, hσk1, hBn k₁, hBo k₁]
  have hg₁2 : g₁ k₂ = E.kinks (Fin.castAdd 2 k₂) * Real.relu (1 * (⟪(S k₂).1, x⟫_ℝ - (S k₂).2)) :=
    by simp only [g₁, σ, hσk2, hBn k₂, hBo k₂]
  have hg₂1 : g₂ k₁ = Δ k₁ * Real.relu (⟪(S k₁).1, x⟫_ℝ - (S k₁).2) := by
    simp only [g₂, σ, hσk1, one_mul]
  have hg₂2 : g₂ k₂ = Δ k₂ * Real.relu (⟪(S k₂).1, x⟫_ℝ - (S k₂).2) := by
    simp only [g₂, σ, hσk2, one_mul]
  have hp1 := relu_pos_add_neg (E.kinks (Fin.castAdd 2 k₁)) (E.kinks (Fin.natAdd n 0))
    (⟪(S k₁).1, x⟫_ℝ - (S k₁).2)
  have hp2 := relu_pos_add_neg (E.kinks (Fin.castAdd 2 k₂)) (E.kinks (Fin.natAdd n 1))
    (⟪(S k₂).1, x⟫_ℝ - (S k₂).2)
  rw [hΔ_k1] at hp1; rw [hΔ_k2] at hp2
  rw [hσu0, hn0, ho0, hσu1, hn1, ho1, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  change _ + ((∑ i : Fin n, g₁ i) + (_ + _)) - ((∑ i : Fin n, g₂ i) + _ + _) = _
  linarith [hdiff, hg₁1, hg₁2, hg₂1, hg₂2, hp1, hp2]

/-- The `(n + 2)`-neuron effective tuple `caseThreeSecondTuple hStd hJm ltN p` realizes `f`. -/
theorem effectiveTupleResponse_caseThreeSecondTuple (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN]
    (p : caseThreeSecondIndexSet S Δ a ltN) :
    effectiveTupleResponse (caseThreeSecondTuple hStd hJm ltN p) = f := by
  have hp := mem_caseThreeSecondIndexSet_iff.mp p.2
  have hp1 := mem_pairNormalOrientations_iff.mp hp.2.1
  have hne_j : p.1.2.1 ≠ p.1.2.2 := fun h ↦
    caseThreeSecondIndexSet_normals_ne p (congrArg (fun j ↦ (S j).1) h)
  have hd_spec := pairSpanCoords_spec hp1.2
  ext x
  have hsub := two_extra_response_sub hStd (caseThreeSecondTuple hStd hJm ltN p) hne_j
    (caseThreeSecondTuple_normals_castAdd hStd hJm ltN p)
    (caseThreeSecondTuple_offsets_castAdd hStd hJm ltN p)
    (caseThreeSecondTuple_normals_natAdd_zero hStd hJm ltN p)
    (caseThreeSecondTuple_offsets_natAdd_zero hStd hJm ltN p)
    (caseThreeSecondTuple_normals_natAdd_one hStd hJm ltN p)
    (caseThreeSecondTuple_offsets_natAdd_one hStd hJm ltN p)
    (by simp [hp.2.2.1]) (caseThreeSecondTuple_orientations_natAdd_zero hStd hJm ltN p)
    (by simp [hp.2.2.2]) (caseThreeSecondTuple_orientations_natAdd_one hStd hJm ltN p)
    (fun i hi1 hi2 ↦ by simp [hi1, hi2]) (by simp) (by simp [hne_j.symm]) x
  have hσ_eq : (fun i ↦ (caseThreeSecondTuple hStd hJm ltN p).orientations (Fin.castAdd 2 i)) =
      p.1.1 := funext fun i ↦ caseThreeSecondTuple_orientations_castAdd hStd hJm ltN p i
  rw [hσ_eq, caseThreeSecondTuple_kinks_natAdd_zero, caseThreeSecondTuple_kinks_natAdd_one,
    caseThreeSecondTuple_outBias, neg_neg, neg_neg, ← hd_spec, sub_self, inner_zero_left] at hsub
  linarith [hsub]

/-- Multiplicity of breakline `S i` in `caseThreeSecondTuple hStd hJm ltN p` is `2` for
`i ∈ {p.1.2.1, p.1.2.2}` and `1` otherwise. -/
theorem breaklineMult_caseThreeSecondTuple_std (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN]
    (p : caseThreeSecondIndexSet S Δ a ltN) (i : Fin n) :
    breaklineMult (caseThreeSecondTuple hStd hJm ltN p) (S i) =
      if i = p.1.2.1 ∨ i = p.1.2.2 then 2 else 1 := by
  classical
  rw [breaklineMult_eq_card_filter, Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_two]
  have hsum : (∑ j : Fin n,
      if (caseThreeSecondTuple hStd hJm ltN p).breakline (Fin.castAdd 2 j) = S i then 1 else 0) =
      1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      rw [caseThreeSecondTuple_breakline_castAdd,
        ite_eq_right (fun h ↦ hij (hStd.injective_breaklines h))]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hne_j : p.1.2.1 ≠ p.1.2.2 := fun h ↦
    caseThreeSecondIndexSet_normals_ne p (congrArg (fun j ↦ (S j).1) h)
  rw [hsum, caseThreeSecondTuple_breakline_natAdd_zero, caseThreeSecondTuple_breakline_natAdd_one]
  by_cases h1 : i = p.1.2.1
  · subst h1; simp [hne_j.symm, hStd.injective_breaklines.eq_iff]
  · by_cases h2 : i = p.1.2.2
    · subst h2; simp [hne_j, hStd.injective_breaklines.eq_iff]
    · simp [eq_comm, h1, h2, hStd.injective_breaklines.eq_iff]

/-! ### Minimal width `n + 2`, disjointness, injectivity, and classification -/

/-- If `J(\mathfrak{m}) = \emptyset` for all `\mathfrak{m} \in \mathcal{N}`, then the minimal
width representing `f` is `n + 2`. -/
theorem isMinimalWidth_succ_succ_of_singleNormalOrientations_empty (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    IsMinimalWidth (n + 2) f := by
  let sr₀ : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ :=
    (⟨fun _ ↦ 1, isOrientationVec_iff.mpr fun _ ↦ Or.inl rfl⟩, 0)
  refine isMinimalWidth_iff.mpr
    ⟨hasWidthRep_of_effectiveTupleResponse (caseThreeFirstTuple hStd hJm sr₀)
      (effectiveTupleResponse_caseThreeFirstTuple hStd hJm sr₀), fun m hm hrep ↦ ?_⟩
  have hJ := zeroSlopeOrientations_eq_empty_of_singleNormalOrientations_empty hStd hJm
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨W, hW⟩ := hasWidthRep_iff.mp hrep
    have hle := width_ge_numBreaklines_of_response_eq O hStd W hW; omega
  · exact not_hasWidthRep_n_of_zeroSlopeOrientations_empty hStd hJ hrep
  · have hm_eq : m = n + 1 := by omega
    subst hm_eq; exact not_hasWidthRep_succ_of_singleNormalOrientations_empty hStd hJm hrep

/-- Disjointness of the two Case (iii) families modulo neuron permutation (line 609):
no permutation of `caseThreeFirstTuple` can equal a permutation of `caseThreeSecondTuple`. -/
theorem caseThreeFirstTuple_perm_ne_caseThreeSecondTuple_perm (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN]
    (sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ)
    (p : caseThreeSecondIndexSet S Δ a ltN) (π₁ π₂ : Equiv.Perm (Fin (n + 2))) :
    (caseThreeFirstTuple hStd hJm sr).perm π₁ ≠
      (caseThreeSecondTuple hStd hJm ltN p).perm π₂ := by
  intro hEq
  have hmult := congrArg (fun E ↦ breaklineMult E (S p.1.2.1)) hEq
  rw [breaklineMult_perm, breaklineMult_perm,
    breaklineMult_caseThreeFirstTuple_std hStd hJm sr p.1.2.1,
    breaklineMult_caseThreeSecondTuple_std hStd hJm ltN p p.1.2.1] at hmult
  simp at hmult

/-- Injectivity of the first construction `sr ↦ caseThreeFirstTuple hStd hJm sr` modulo neuron
permutation (lines 576–578). -/
theorem caseThreeFirstTuple_perm_inj (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    {sr₁ sr₂ : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ} {π : Equiv.Perm (Fin (n + 2))}
    (hπ : caseThreeFirstTuple hStd hJm sr₂ = (caseThreeFirstTuple hStd hJm sr₁).perm π) :
    sr₁ = sr₂ := by
  have hπ_cast (i : Fin n) : π (Fin.castAdd 2 i) = Fin.castAdd 2 i :=
    perm_castAdd_eq_of_natAdd_ne hStd.injective_breaklines hπ i
      (caseThreeFirstTuple_breakline_castAdd hStd hJm sr₁)
      (caseThreeFirstTuple_breakline_castAdd hStd hJm sr₂ i)
      (caseThreeFirstTuple_breakline_extra_ne hStd hJm sr₁ i 0)
      (caseThreeFirstTuple_breakline_extra_ne hStd hJm sr₁ i 1)
  have hσ_eq : sr₁.1 = sr₂.1 := Subtype.ext <| funext fun i ↦ by
    have ho := congrArg (fun E ↦ E.orientations (Fin.castAdd 2 i)) hπ
    rw [EffectiveTuple.perm_orientations, hπ_cast i,
      caseThreeFirstTuple_orientations_castAdd, caseThreeFirstTuple_orientations_castAdd] at ho
    exact ho.symm
  have hr_eq : sr₁.2 = sr₂.2 := by
    have hB : (caseThreeFirstTuple hStd hJm sr₁).breakline (Fin.natAdd n 0) =
        (caseThreeFirstTuple hStd hJm sr₂).breakline (π.symm (Fin.natAdd n 0)) := by
      have hsymm : (caseThreeFirstTuple hStd hJm sr₂).perm π.symm =
          caseThreeFirstTuple hStd hJm sr₁ := by rw [hπ, EffectiveTuple.perm_symm]
      rw [← hsymm, EffectiveTuple.perm_breakline]
    exact Fin.addCases (m := n) (n := 2) (motive := fun k ↦
      (caseThreeFirstTuple hStd hJm sr₁).breakline (Fin.natAdd n 0) =
        (caseThreeFirstTuple hStd hJm sr₂).breakline k → sr₁.2 = sr₂.2)
      (fun j hj ↦ absurd (hj.trans (caseThreeFirstTuple_breakline_castAdd hStd hJm sr₂ j))
        (caseThreeFirstTuple_breakline_extra_ne hStd hJm sr₁ j 0))
      (fun l hl ↦ by
        rw [caseThreeFirstTuple_breakline_natAdd, caseThreeFirstTuple_breakline_natAdd] at hl
        exact (Prod.ext_iff.mp hl).2)
      (π.symm (Fin.natAdd n 0)) hB
  exact Prod.ext hσ_eq hr_eq

/-- Injectivity of the second construction `p ↦ caseThreeSecondTuple hStd hJm ltN p` modulo
neuron permutation (lines 603–605). -/
theorem caseThreeSecondTuple_perm_inj (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN]
    {p₁ p₂ : caseThreeSecondIndexSet S Δ a ltN} {π : Equiv.Perm (Fin (n + 2))}
    (hπ : caseThreeSecondTuple hStd hJm ltN p₂ =
      (caseThreeSecondTuple hStd hJm ltN p₁).perm π) :
    p₁ = p₂ := by
  have hmult_mem : ∀ i : Fin n,
      (i = p₁.1.2.1 ∨ i = p₁.1.2.2) ↔ (i = p₂.1.2.1 ∨ i = p₂.1.2.2) := fun i ↦ by
    have hm := congrArg (fun E ↦ breaklineMult E (S i)) hπ
    rw [breaklineMult_perm, breaklineMult_caseThreeSecondTuple_std hStd hJm ltN p₁ i,
      breaklineMult_caseThreeSecondTuple_std hStd hJm ltN p₂ i] at hm
    by_cases hp₁ : i = p₁.1.2.1 ∨ i = p₁.1.2.2 <;>
      by_cases hp₂ : i = p₂.1.2.1 ∨ i = p₂.1.2.2 <;> simp [hp₁, hp₂] at hm ⊢
  have hne₁_j : p₁.1.2.1 ≠ p₁.1.2.2 := fun h ↦
    caseThreeSecondIndexSet_normals_ne p₁ (congrArg (fun j ↦ (S j).1) h)
  have hj_eq : p₁.1.2 = p₂.1.2 := by
    rcases (hmult_mem p₁.1.2.1).mp (Or.inl rfl) with h11 | h12 <;>
      rcases (hmult_mem p₁.1.2.2).mp (Or.inr rfl) with h21 | h22
    · exact False.elim (hne₁_j (h11.trans h21.symm))
    · exact Prod.ext h11 h22
    · have hlt₂' : ltN
          ⟨(S p₁.1.2.2).1, mem_breaklineNormalSet_iff.mpr ⟨p₁.1.2.2, rfl⟩⟩
          ⟨(S p₁.1.2.1).1, mem_breaklineNormalSet_iff.mpr ⟨p₁.1.2.1, rfl⟩⟩ := by
        simpa [h12, h21] using (mem_caseThreeSecondIndexSet_iff.mp p₂.2).1
      exact False.elim (asymm (mem_caseThreeSecondIndexSet_iff.mp p₁.2).1 hlt₂')
    · exact False.elim (hne₁_j (h12.trans h22.symm))
  have hσ_eq : p₁.1.1 = p₂.1.1 := funext fun i ↦ by
    have hp₁ := mem_caseThreeSecondIndexSet_iff.mp p₁.2
    have hp₂ := mem_caseThreeSecondIndexSet_iff.mp p₂.2
    by_cases hi1 : i = p₁.1.2.1
    · rw [hi1, hp₁.2.2.1, ← hp₂.2.2.1, ← congrArg Prod.fst hj_eq]
    · by_cases hi2 : i = p₁.1.2.2
      · rw [hi2, hp₁.2.2.2, ← hp₂.2.2.2, ← congrArg Prod.snd hj_eq]
      · have hπi : π (Fin.castAdd 2 i) = Fin.castAdd 2 i :=
          perm_castAdd_eq_of_natAdd_ne hStd.injective_breaklines hπ i
            (caseThreeSecondTuple_breakline_castAdd hStd hJm ltN p₁)
            (caseThreeSecondTuple_breakline_castAdd hStd hJm ltN p₂ i)
            (fun h ↦ hi1 (hStd.injective_breaklines
              ((caseThreeSecondTuple_breakline_natAdd_zero hStd hJm ltN p₁).symm.trans h)).symm)
            (fun h ↦ hi2 (hStd.injective_breaklines
              ((caseThreeSecondTuple_breakline_natAdd_one hStd hJm ltN p₁).symm.trans h)).symm)
        have ho := congrArg (fun E ↦ E.orientations (Fin.castAdd 2 i)) hπ
        rw [EffectiveTuple.perm_orientations, hπi, caseThreeSecondTuple_orientations_castAdd,
          caseThreeSecondTuple_orientations_castAdd] at ho; exact ho.symm
  exact Subtype.ext (Prod.ext hσ_eq hj_eq)

/-- Shared kink-conservation and affine-matching helper when the extra neurons `(n, n + 1)` lie on
`S k₁, S k₂` with orientations `-1` opposite to `+1` at `k₁, k₂`. -/
private lemma two_extra_kinks_and_affine (hStd : IsStdRep O f S Δ a b)
    (E : EffectiveTuple O (n + 2)) (hE : effectiveTupleResponse E = f)
    {k₁ k₂ : Fin n} (hk_ne : k₁ ≠ k₂)
    (hB : ∀ i : Fin n, E.breakline (Fin.castAdd 2 i) = S i)
    (hu0 : E.breakline (Fin.natAdd n 0) = S k₁) (hu1 : E.breakline (Fin.natAdd n 1) = S k₂)
    (hσk1 : E.orientations (Fin.castAdd 2 k₁) = 1) (hσu0 : E.orientations (Fin.natAdd n 0) = -1)
    (hσk2 : E.orientations (Fin.castAdd 2 k₂) = 1) (hσu1 : E.orientations (Fin.natAdd n 1) = -1) :
    (∀ i : Fin n, i ≠ k₁ → i ≠ k₂ → E.kinks (Fin.castAdd 2 i) = Δ i) ∧
    (E.kinks (Fin.castAdd 2 k₁) + E.kinks (Fin.natAdd n 0) = Δ k₁) ∧
    (E.kinks (Fin.castAdd 2 k₂) + E.kinks (Fin.natAdd n 1) = Δ k₂) ∧
    (flippedSlope (fun j ↦ (S j).1) Δ a (fun i ↦ E.orientations (Fin.castAdd 2 i)) =
      (-E.kinks (Fin.natAdd n 0)) • (S k₁).1 + (-E.kinks (Fin.natAdd n 1)) • (S k₂).1 ∧
    flippedBias (fun j ↦ (S j).2) Δ b (fun i ↦ E.orientations (Fin.castAdd 2 i)) =
      E.outBias - (-E.kinks (Fin.natAdd n 0)) * (S k₁).2 -
        (-E.kinks (Fin.natAdd n 1)) * (S k₂).2) := by
  have hΔ_other (i : Fin n) (hi1 : i ≠ k₁) (hi2 : i ≠ k₂) : E.kinks (Fin.castAdd 2 i) = Δ i := by
    have hk := kink_castAdd_add_extra hStd E hE hB i
    rw [hu0, hu1, ite_eq_right (fun h ↦ hi1 (hStd.injective_breaklines h).symm),
      ite_eq_right (fun h ↦ hi2 (hStd.injective_breaklines h).symm)] at hk; linarith
  have hΔ_k1 : E.kinks (Fin.castAdd 2 k₁) + E.kinks (Fin.natAdd n 0) = Δ k₁ := by
    have hk := kink_castAdd_add_extra hStd E hE hB k₁
    rw [hu0, hu1, ite_eq_left rfl,
      ite_eq_right (fun h ↦ hk_ne (hStd.injective_breaklines h).symm)] at hk; linarith
  have hΔ_k2 : E.kinks (Fin.castAdd 2 k₂) + E.kinks (Fin.natAdd n 1) = Δ k₂ := by
    have hk := kink_castAdd_add_extra hStd E hE hB k₂
    rw [hu0, hu1, ite_eq_right (fun h ↦ hk_ne (hStd.injective_breaklines h)),
      ite_eq_left rfl] at hk; linarith
  have haff : ∀ x : InputSpace d₀,
      ⟪flippedSlope (fun j ↦ (S j).1) Δ a (fun i ↦ E.orientations (Fin.castAdd 2 i)), x⟫_ℝ +
        flippedBias (fun j ↦ (S j).2) Δ b (fun i ↦ E.orientations (Fin.castAdd 2 i)) =
      ⟪(-E.kinks (Fin.natAdd n 0)) • (S k₁).1 + (-E.kinks (Fin.natAdd n 1)) • (S k₂).1, x⟫_ℝ +
        (E.outBias - (-E.kinks (Fin.natAdd n 0)) * (S k₁).2 -
          (-E.kinks (Fin.natAdd n 1)) * (S k₂).2) := fun x ↦ by
    have hsub := two_extra_response_sub hStd E hk_ne
      (fun i ↦ normals_eq_of_breakline_eq (hB i)) (fun i ↦ offsets_eq_of_breakline_eq (hB i))
      (normals_eq_of_breakline_eq hu0) (offsets_eq_of_breakline_eq hu0)
      (normals_eq_of_breakline_eq hu1) (offsets_eq_of_breakline_eq hu1)
      hσk1 hσu0 hσk2 hσu1 hΔ_other hΔ_k1 hΔ_k2 x
    rw [congrFun hE x, sub_self, inner_sub_left] at hsub; linarith [hsub]
  exact ⟨hΔ_other, hΔ_k1, hΔ_k2, affine_eq_iff.mp haff⟩

private lemma caseThree_first_build (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (E₂ : EffectiveTuple O (n + 2)) (hE₂_resp : effectiveTupleResponse E₂ = f)
    (hB_cast : ∀ i : Fin n, E₂.breakline (Fin.castAdd 2 i) = S i)
    (hB_extra : E₂.breakline (Fin.natAdd n 0) = E₂.breakline (Fin.natAdd n 1))
    (hB_not : E₂.breakline (Fin.natAdd n 0) ∉ Set.range S)
    (hσ_pos : E₂.orientations (Fin.natAdd n 0) = 1)
    (hσ_neg : E₂.orientations (Fin.natAdd n 1) = -1) :
    ∃ sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ,
      E₂ = caseThreeFirstTuple hStd hJm sr := by
  have hΔ_cast (i : Fin n) : E₂.kinks (Fin.castAdd 2 i) = Δ i := by
    have hk := kink_castAdd_add_extra hStd E₂ hE₂_resp hB_cast i
    have h0 : E₂.breakline (Fin.natAdd n 0) ≠ S i := fun h ↦ hB_not ⟨i, h.symm⟩
    rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 (hB_extra.trans h))] at hk; linarith
  have hk_neg : E₂.kinks (Fin.natAdd n 1) = -E₂.kinks (Fin.natAdd n 0) := by
    have hk := sum_extra_kinks_eq_zero_of_notMem hStd E₂ hE₂_resp hB_cast (l := 0) hB_not
    rw [ite_eq_left rfl, ite_eq_left hB_extra.symm] at hk; linarith
  have hBn (i) : E₂.normals (Fin.castAdd 2 i) = (S i).1 := normals_eq_of_breakline_eq (hB_cast i)
  have hBo (i) : E₂.offsets (Fin.castAdd 2 i) = (S i).2 := offsets_eq_of_breakline_eq (hB_cast i)
  have hB1n := normals_eq_of_breakline_eq (hB_extra.symm.trans (E₂.breakline_apply _))
  have hB1o := offsets_eq_of_breakline_eq (hB_extra.symm.trans (E₂.breakline_apply _))
  let σ : Fin n → ℝ := fun i ↦ E₂.orientations (Fin.castAdd 2 i)
  have hσ_vec : IsOrientationVec σ :=
    isOrientationVec_iff.mpr fun i ↦ E₂.orientations_mem (Fin.castAdd 2 i)
  let m := E₂.normals (Fin.natAdd n 0); let r := E₂.offsets (Fin.natAdd n 0)
  let c := E₂.kinks (Fin.natAdd n 0)
  have haff : ∀ x : InputSpace d₀,
      ⟪flippedSlope (fun j ↦ (S j).1) Δ a σ, x⟫_ℝ +
        flippedBias (fun j ↦ (S j).2) Δ b σ = ⟪c • m, x⟫_ℝ + (E₂.outBias - c * r) := fun x ↦ by
    have h1 := stdRep_orientation_flip hStd hσ_vec x
    rw [show f x = effectiveTupleResponse E₂ x from congrFun hE₂_resp.symm x,
      effectiveTupleResponse_apply, effectiveResponse_apply, effectiveResponse_apply,
      zero_add, Fin.sum_univ_add, Fin.sum_univ_two] at h1
    have hsum : (∑ i : Fin n, E₂.kinks (Fin.castAdd 2 i) * Real.relu
        (E₂.orientations (Fin.castAdd 2 i) *
          (⟪E₂.normals (Fin.castAdd 2 i), x⟫_ℝ - E₂.offsets (Fin.castAdd 2 i)))) =
        ∑ i : Fin n, Δ i * Real.relu (σ i * (⟪(S i).1, x⟫_ℝ - (S i).2)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hΔ_cast i, hBn i, hBo i]
    rw [hsum, hσ_pos, hσ_neg, hk_neg, hB1n, hB1o] at h1
    have hpair := relu_pos_add_neg c (-c) (⟪m, x⟫_ℝ - r)
    rw [show c + -c = 0 from by ring, zero_mul, zero_sub] at hpair
    rw [real_inner_smul_left]; linarith [h1, hpair]
  obtain ⟨ha_eq, hb_eq⟩ := affine_eq_iff.mp haff
  obtain ⟨hc_eq, hm_eq⟩ := eq_posNormal_and_orient_mul_norm_of_eq_smul
    (E₂.normals_mem (Fin.natAdd n 0)) (E₂.kinks_ne_zero (Fin.natAdd n 0)) ha_eq
  let sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ := (⟨σ, hσ_vec⟩, r)
  refine ⟨sr, effectiveTuple_ext_addCases
    (fun i ↦ (caseThreeFirstTuple_normals_castAdd hStd hJm sr i).symm ▸ hBn i)
    ((caseThreeFirstTuple_normals_natAdd hStd hJm sr 0).symm ▸ hm_eq)
    ((caseThreeFirstTuple_normals_natAdd hStd hJm sr 1).symm ▸ hB1n.trans hm_eq)
    (fun i ↦ (caseThreeFirstTuple_offsets_castAdd hStd hJm sr i).symm ▸ hBo i)
    (caseThreeFirstTuple_offsets_natAdd hStd hJm sr 0).symm
    ((caseThreeFirstTuple_offsets_natAdd hStd hJm sr 1).symm ▸ hB1o)
    (fun i ↦ (caseThreeFirstTuple_kinks_castAdd hStd hJm sr i).symm ▸ hΔ_cast i)
    ((caseThreeFirstTuple_kinks_natAdd_zero hStd hJm sr).symm ▸ hc_eq)
    (by rw [caseThreeFirstTuple_kinks_natAdd_one, hk_neg, hc_eq])
    (fun i ↦ (caseThreeFirstTuple_orientations_castAdd hStd hJm sr i).symm)
    ((caseThreeFirstTuple_orientations_natAdd_zero hStd hJm sr).symm ▸ hσ_pos)
    ((caseThreeFirstTuple_orientations_natAdd_one hStd hJm sr).symm ▸ hσ_neg)
    (by rw [caseThreeFirstTuple_outBias, ← hc_eq]; linarith [hb_eq])⟩

private lemma caseThree_second_build (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN]
    (E₂ : EffectiveTuple O (n + 2)) (hE₂_resp : effectiveTupleResponse E₂ = f)
    {j₁ j₂ : Fin n}
    (hlt : ltN ⟨(S j₁).1, mem_breaklineNormalSet_iff.mpr ⟨j₁, rfl⟩⟩
      ⟨(S j₂).1, mem_breaklineNormalSet_iff.mpr ⟨j₂, rfl⟩⟩)
    (hB_cast : ∀ i : Fin n, E₂.breakline (Fin.castAdd 2 i) = S i)
    (hB_u0 : E₂.breakline (Fin.natAdd n 0) = S j₁)
    (hB_u1 : E₂.breakline (Fin.natAdd n 1) = S j₂)
    (hσ_j1 : E₂.orientations (Fin.castAdd 2 j₁) = 1)
    (hσ_u0 : E₂.orientations (Fin.natAdd n 0) = -1)
    (hσ_j2 : E₂.orientations (Fin.castAdd 2 j₂) = 1)
    (hσ_u1 : E₂.orientations (Fin.natAdd n 1) = -1) :
    ∃ p : caseThreeSecondIndexSet S Δ a ltN,
      E₂ = caseThreeSecondTuple hStd hJm ltN p := by
  have hj_ne_n : (S j₁).1 ≠ (S j₂).1 := fun hEq ↦ by
    have hSub : (⟨(S j₁).1, mem_breaklineNormalSet_iff.mpr ⟨j₁, rfl⟩⟩ : breaklineNormalSet S) =
        ⟨(S j₂).1, mem_breaklineNormalSet_iff.mpr ⟨j₂, rfl⟩⟩ := Subtype.ext hEq
    rw [hSub] at hlt; exact irrefl_of ltN _ hlt
  have hj_ne : j₁ ≠ j₂ := fun h ↦ hj_ne_n (by rw [h])
  obtain ⟨hΔ_other, hΔ_j1, hΔ_j2, ha_eq, hb_eq⟩ := two_extra_kinks_and_affine hStd E₂ hE₂_resp
    hj_ne hB_cast hB_u0 hB_u1 hσ_j1 hσ_u0 hσ_j2 hσ_u1
  let σ : Fin n → ℝ := fun i ↦ E₂.orientations (Fin.castAdd 2 i)
  have hσ_vec : IsOrientationVec σ :=
    isOrientationVec_iff.mpr fun i ↦ E₂.orientations_mem (Fin.castAdd 2 i)
  have hp_mem : (σ, j₁, j₂) ∈ caseThreeSecondIndexSet S Δ a ltN := by
    rw [mem_caseThreeSecondIndexSet_iff]
    refine ⟨hlt, mem_pairNormalOrientations_iff.mpr ⟨hσ_vec, ?_⟩, hσ_j1, hσ_j2⟩
    rw [ha_eq, Submodule.mem_span_pair]
    exact ⟨-E₂.kinks (Fin.natAdd n 0), -E₂.kinks (Fin.natAdd n 1), rfl⟩
  let p : caseThreeSecondIndexSet S Δ a ltN := ⟨(σ, j₁, j₂), hp_mem⟩
  have hd_eq := pairSpanCoords_unique (hStd.normals_mem j₁) (hStd.normals_mem j₂) hj_ne_n ha_eq
  have hd1 := congrArg Prod.fst hd_eq; have hd2 := congrArg Prod.snd hd_eq
  refine ⟨p, effectiveTuple_ext_addCases
    (fun i ↦ (caseThreeSecondTuple_normals_castAdd hStd hJm ltN p i).symm ▸
      normals_eq_of_breakline_eq (hB_cast i))
    ((caseThreeSecondTuple_normals_natAdd_zero hStd hJm ltN p).symm ▸
      normals_eq_of_breakline_eq hB_u0)
    ((caseThreeSecondTuple_normals_natAdd_one hStd hJm ltN p).symm ▸
      normals_eq_of_breakline_eq hB_u1)
    (fun i ↦ (caseThreeSecondTuple_offsets_castAdd hStd hJm ltN p i).symm ▸
      offsets_eq_of_breakline_eq (hB_cast i))
    ((caseThreeSecondTuple_offsets_natAdd_zero hStd hJm ltN p).symm ▸
      offsets_eq_of_breakline_eq hB_u0)
    ((caseThreeSecondTuple_offsets_natAdd_one hStd hJm ltN p).symm ▸
      offsets_eq_of_breakline_eq hB_u1)
    (fun i ↦ by
      rw [caseThreeSecondTuple_kinks_castAdd]; dsimp only [p]; rw [hd1, hd2]
      split_ifs with h1 h2
      · subst h1; linarith [hΔ_j1]
      · subst h2; linarith [hΔ_j2]
      · exact hΔ_other i h1 h2)
    (by rw [caseThreeSecondTuple_kinks_natAdd_zero]; dsimp only [p]; rw [hd1, neg_neg])
    (by rw [caseThreeSecondTuple_kinks_natAdd_one]; dsimp only [p]; rw [hd2, neg_neg])
    (fun i ↦ (caseThreeSecondTuple_orientations_castAdd hStd hJm ltN p i).symm)
    ((caseThreeSecondTuple_orientations_natAdd_zero hStd hJm ltN p).symm ▸ hσ_u0)
    ((caseThreeSecondTuple_orientations_natAdd_one hStd hJm ltN p).symm ▸ hσ_u1)
    (by rw [caseThreeSecondTuple_outBias]; dsimp only [p]; rw [hd1, hd2]; linarith [hb_eq])⟩

private lemma extra_breakline_eq_of_notMem (hStd : IsStdRep O f S Δ a b)
    (E₁ : EffectiveTuple O (n + 2)) (hE₁ : effectiveTupleResponse E₁ = f)
    (hB : ∀ i : Fin n, E₁.breakline (Fin.castAdd 2 i) = S i)
    {l₀ l₁ : Fin 2} (hne : l₀ ≠ l₁) (hnot : E₁.breakline (Fin.natAdd n l₀) ∉ Set.range S) :
    E₁.breakline (Fin.natAdd n l₀) = E₁.breakline (Fin.natAdd n l₁) := by
  have hk := sum_extra_kinks_eq_zero_of_notMem hStd E₁ hE₁ hB hnot
  have htwo : ∀ l : Fin 2, l = 0 ∨ l = 1 := fun l ↦ by
    fin_cases l <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases htwo l₀ with rfl | rfl <;> rcases htwo l₁ with rfl | rfl
  · exact False.elim (hne rfl)
  · rw [ite_eq_left rfl] at hk; split_ifs at hk with hEq
    · exact hEq.symm
    · exact False.elim (E₁.kinks_ne_zero (Fin.natAdd n 0) (by linarith))
  · have h1 : (if E₁.breakline (Fin.natAdd n 1) = E₁.breakline (Fin.natAdd n 1)
        then E₁.kinks (Fin.natAdd n 1) else 0) = E₁.kinks (Fin.natAdd n 1) := ite_eq_left rfl
    rw [h1] at hk; split_ifs at hk with hEq
    · exact hEq.symm
    · exact False.elim (E₁.kinks_ne_zero (Fin.natAdd n 1) (by linarith))
  · exact False.elim (hne rfl)

private lemma swap_to_pos_orient (hMin : IsMinimalWidth (n + 2) f)
    (E : EffectiveTuple O (n + 2)) (hE : effectiveTupleResponse E = f)
    (hB : ∀ i : Fin n, E.breakline (Fin.castAdd 2 i) = S i)
    (k : Fin n) (l : Fin 2) (hu : E.breakline (Fin.natAdd n l) = S k) :
    ∃ τ : Equiv.Perm (Fin (n + 2)), effectiveTupleResponse (E.perm τ) = f ∧
      (∀ i : Fin n, (E.perm τ).breakline (Fin.castAdd 2 i) = S i) ∧
      (E.perm τ).breakline (Fin.natAdd n l) = S k ∧
      (E.perm τ).orientations (Fin.castAdd 2 k) = 1 ∧
      (E.perm τ).orientations (Fin.natAdd n l) = -1 ∧
      (∀ j : Fin (n + 2), j ≠ Fin.castAdd 2 k → j ≠ Fin.natAdd n l →
        (E.perm τ).breakline j = E.breakline j ∧
        (E.perm τ).orientations j = E.orientations j) := by
  let τ : Equiv.Perm (Fin (n + 2)) := if E.orientations (Fin.castAdd 2 k) = 1 then 1
    else Equiv.swap (Fin.castAdd 2 k) (Fin.natAdd n l)
  let E' := E.perm τ
  have hE'_resp : effectiveTupleResponse E' = f := by rw [effectiveTupleResponse_perm, hE]
  have hE'_B (i : Fin n) : E'.breakline (Fin.castAdd 2 i) = S i := by
    dsimp only [E', τ]; split_ifs
    · rw [EffectiveTuple.perm_one]; exact hB i
    · by_cases hik : i = k
      · subst hik; rw [EffectiveTuple.perm_breakline, Equiv.swap_apply_left]; exact hu
      · rw [EffectiveTuple.perm_breakline, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hik (Fin.castAdd_inj.mp h)) (castAdd_ne_natAdd i l)]; exact hB i
  have hE'_u : E'.breakline (Fin.natAdd n l) = S k := by
    dsimp only [E', τ]; split_ifs
    · rw [EffectiveTuple.perm_one]; exact hu
    · rw [EffectiveTuple.perm_breakline, Equiv.swap_apply_right]; exact hB k
  have hE'_σk : E'.orientations (Fin.castAdd 2 k) = 1 := by
    dsimp only [E', τ]; split_ifs with h1
    · rw [EffectiveTuple.perm_one]; exact h1
    · rw [EffectiveTuple.perm_orientations, Equiv.swap_apply_left]
      have hne_σ : E.orientations (Fin.castAdd 2 k) ≠ E.orientations (Fin.natAdd n l) := fun h ↦
        castAdd_ne_natAdd k l (injective_breakline_orientation_of_isMinimalWidth hMin E hE
          (Prod.ext ((hB k).trans hu.symm) h))
      exact (E.orientations_mem (Fin.natAdd n l)).resolve_right fun h0 ↦
        hne_σ (((E.orientations_mem (Fin.castAdd 2 k)).resolve_left h1).trans h0.symm)
  have hE'_σu : E'.orientations (Fin.natAdd n l) = -1 :=
    (E'.orientations_mem (Fin.natAdd n l)).resolve_left fun h0 ↦ castAdd_ne_natAdd k l
      (injective_breakline_orientation_of_isMinimalWidth hMin E' hE'_resp
        (Prod.ext ((hE'_B k).trans hE'_u.symm) (hE'_σk.trans h0.symm)))
  refine ⟨τ, hE'_resp, hE'_B, hE'_u, hE'_σk, hE'_σu, fun j hj1 hj2 ↦ ?_⟩
  dsimp only [E', τ]; split_ifs
  · rw [EffectiveTuple.perm_one]; exact ⟨rfl, rfl⟩
  · simp only [EffectiveTuple.perm_breakline, EffectiveTuple.perm_orientations,
      Equiv.swap_apply_of_ne_of_ne hj1 hj2, and_self]

/-- Every width-`(n + 2)` effective tuple realizing `f` (when `J(\mathfrak{m}) = \emptyset` for all
`\mathfrak{m} \in \mathcal{N}`) arises as a neuron permutation of either `caseThreeFirstTuple` or
`caseThreeSecondTuple` (lines 611–673). -/
theorem caseThree_exists_perm (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN]
    (hMin : IsMinimalWidth (n + 2) f)
    (E : EffectiveTuple O (n + 2)) (hE : effectiveTupleResponse E = f) :
    (∃ (sr : {σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) (π : Equiv.Perm (Fin (n + 2))),
      E = (caseThreeFirstTuple hStd hJm sr).perm π) ∨
    (∃ (p : caseThreeSecondIndexSet S Δ a ltN) (π : Equiv.Perm (Fin (n + 2))),
      E = (caseThreeSecondTuple hStd hJm ltN p).perm π) := by
  classical
  have hex (i : Fin n) : ∃ j : Fin (n + 2), E.breakline j = S i := by
    have hk := sum_kinks_eq_stdBreaklineKink hStd E hE (S i)
    rw [stdBreaklineKink_apply_eq hStd.injective_breaklines Δ i] at hk
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hk.symm ▸ hStd.kinks_ne_zero i)
    split_ifs at hj with hB
    · exact ⟨j, hB⟩
    · exact False.elim (hj rfl)
  choose g hg using hex
  have hg_inj : Function.Injective g := fun i₁ i₂ hEq ↦
    hStd.injective_breaklines ((hg i₁).symm.trans (by rw [hEq]; exact hg i₂))
  let π₀ := extendInjToPerm g hg_inj; let E₁ := E.perm π₀
  have hE₁_resp : effectiveTupleResponse E₁ = f := by rw [effectiveTupleResponse_perm, hE]
  have hE₁_B (i : Fin n) : E₁.breakline (Fin.castAdd 2 i) = S i := by
    dsimp only [E₁]
    rw [EffectiveTuple.perm_breakline, extendInjToPerm_castAdd g hg_inj i]; exact hg i
  let u₀ : Fin (n + 2) := Fin.natAdd n 0; let u₁ : Fin (n + 2) := Fin.natAdd n 1
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by have := natAdd_inj h; simp at this
  by_cases hnot : E₁.breakline u₀ ∉ Set.range S ∨ E₁.breakline u₁ ∉ Set.range S
  · left
    have hboth : E₁.breakline u₀ = E₁.breakline u₁ ∧ E₁.breakline u₀ ∉ Set.range S := by
      rcases hnot with h0 | h1
      · exact ⟨extra_breakline_eq_of_notMem hStd E₁ hE₁_resp hE₁_B Fin.zero_ne_one h0, h0⟩
      · have hEq := extra_breakline_eq_of_notMem hStd E₁ hE₁_resp hE₁_B Fin.zero_ne_one.symm h1
        exact ⟨hEq.symm, hEq ▸ h1⟩
    have hinj := injective_breakline_orientation_of_isMinimalWidth hMin E₁ hE₁_resp
    have hσ_ne : E₁.orientations u₀ ≠ E₁.orientations u₁ :=
      fun hEq ↦ hu_ne (hinj (Prod.ext hboth.1 hEq))
    by_cases hσ0 : E₁.orientations u₀ = 1
    · have hσ1 : E₁.orientations u₁ = -1 :=
        (E₁.orientations_mem u₁).resolve_left fun h ↦ hσ_ne (hσ0.trans h.symm)
      obtain ⟨sr, hsr⟩ := caseThree_first_build hStd hJm E₁ hE₁_resp hE₁_B hboth.1 hboth.2 hσ0 hσ1
      exact ⟨sr, π₀.symm, by rw [← hsr, show E₁ = E.perm π₀ from rfl, EffectiveTuple.perm_symm]⟩
    · let τ := Equiv.swap u₀ u₁; let E₂ := E₁.perm τ
      have hE₂_σ0 : E₂.orientations u₀ = 1 := by
        rw [EffectiveTuple.perm_orientations, Equiv.swap_apply_left]
        exact (E₁.orientations_mem u₁).resolve_right fun h ↦
          hσ_ne (((E₁.orientations_mem u₀).resolve_left hσ0).trans h.symm)
      have hE₂_σ1 : E₂.orientations u₁ = -1 := by
        rw [EffectiveTuple.perm_orientations, Equiv.swap_apply_right]
        exact (E₁.orientations_mem u₀).resolve_left hσ0
      have hE₂_ex : E₂.breakline u₀ = E₂.breakline u₁ := by
        dsimp only [E₂, τ]; simp only [EffectiveTuple.perm_breakline]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hboth.1.symm
      obtain ⟨sr, hsr⟩ := caseThree_first_build hStd hJm E₂
        (by rw [effectiveTupleResponse_perm, hE₁_resp])
        (fun i ↦ by rw [EffectiveTuple.perm_breakline, Equiv.swap_apply_of_ne_of_ne
          (castAdd_ne_natAdd i 0) (castAdd_ne_natAdd i 1)]; exact hE₁_B i)
        hE₂_ex
        (by rw [EffectiveTuple.perm_breakline, Equiv.swap_apply_left, ← hboth.1]; exact hboth.2)
        hE₂_σ0 hE₂_σ1
      exact ⟨sr, (π₀ * τ).symm, by
        have hEp : E₂ = E.perm (π₀ * τ) := by dsimp only [E₂, E₁]; rw [EffectiveTuple.perm_perm]
        rw [← hsr, hEp, EffectiveTuple.perm_symm]⟩
  · right
    rw [not_or, not_not, not_not] at hnot
    obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hnot
    have hk_ne : k₁ ≠ k₂ := fun hEq ↦ by
      subst hEq; have hinj := injective_breakline_orientation_of_isMinimalWidth hMin E₁ hE₁_resp
      have hB0 : E₁.breakline (Fin.castAdd 2 k₁) = E₁.breakline u₀ := (hE₁_B k₁).trans hk₁
      have hB1 : E₁.breakline (Fin.castAdd 2 k₁) = E₁.breakline u₁ := (hE₁_B k₁).trans hk₂
      rcases E₁.orientations_mem (Fin.castAdd 2 k₁) with hi | hi <;>
        rcases E₁.orientations_mem u₀ with h0 | h0 <;>
        rcases E₁.orientations_mem u₁ with h1 | h1 <;> first
        | exact castAdd_ne_natAdd k₁ 0 (hinj (Prod.ext hB0 (hi.trans h0.symm)))
        | exact castAdd_ne_natAdd k₁ 1 (hinj (Prod.ext hB1 (hi.trans h1.symm)))
        | exact hu_ne (hinj (Prod.ext (hB0.symm.trans hB1) (h0.trans h1.symm)))
    obtain ⟨τ₁, h1_resp, h1_B, h1_u0, h1_σk1, h1_σu0, h1_fix⟩ :=
      swap_to_pos_orient hMin E₁ hE₁_resp hE₁_B k₁ 0 hk₁.symm
    let E₁' := E₁.perm τ₁
    obtain ⟨τ₂, h2_resp, h2_B, h2_u1, h2_σk2, h2_σu1, h2_fix⟩ :=
      swap_to_pos_orient hMin E₁' h1_resp h1_B k₂ 1
        ((h1_fix u₁ (natAdd_ne_castAdd 1 k₁) hu_ne.symm).1.trans hk₂.symm)
    let E₂ := E₁'.perm τ₂
    have h2_u0 : E₂.breakline u₀ = S k₁ :=
      (h2_fix u₀ (natAdd_ne_castAdd 0 k₂) hu_ne).1.trans h1_u0
    have h2_σk1 : E₂.orientations (Fin.castAdd 2 k₁) = 1 := (h2_fix (Fin.castAdd 2 k₁)
      (fun h ↦ hk_ne (Fin.castAdd_inj.mp h)) (castAdd_ne_natAdd k₁ 1)).2.trans h1_σk1
    have h2_σu0 : E₂.orientations u₀ = -1 :=
      (h2_fix u₀ (natAdd_ne_castAdd 0 k₂) hu_ne).2.trans h1_σu0
    have hnorms_ne : (S k₁).1 ≠ (S k₂).1 := fun hpar ↦ by
      have ha_eq := (two_extra_kinks_and_affine hStd E₂ h2_resp hk_ne h2_B h2_u0 h2_u1
        h2_σk1 h2_σu0 h2_σk2 h2_σu1).2.2.2.1
      rw [← hpar, ← add_smul] at ha_eq
      exact flippedSlope_not_mem_span_of_singleNormalOrientations_empty hJm
        (isOrientationVec_iff.mpr fun i ↦ E₂.orientations_mem (Fin.castAdd 2 i))
        (mem_breaklineNormalSet_iff.mpr ⟨k₁, rfl⟩)
        (by rw [ha_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    let m₁ : breaklineNormalSet S := ⟨(S k₁).1, mem_breaklineNormalSet_iff.mpr ⟨k₁, rfl⟩⟩
    let m₂ : breaklineNormalSet S := ⟨(S k₂).1, mem_breaklineNormalSet_iff.mpr ⟨k₂, rfl⟩⟩
    rcases trichotomous_of ltN m₁ m₂ with hlt | heq | hgt
    · obtain ⟨p, hp⟩ := caseThree_second_build hStd hJm ltN E₂ h2_resp hlt
        h2_B h2_u0 h2_u1 h2_σk1 h2_σu0 h2_σk2 h2_σu1
      exact ⟨p, (π₀ * τ₁ * τ₂).symm, by
        have hEp : E₂ = E.perm (π₀ * τ₁ * τ₂) := by
          dsimp only [E₂, E₁', E₁]
          rw [EffectiveTuple.perm_perm, EffectiveTuple.perm_perm, mul_assoc]
        rw [← hp, hEp, EffectiveTuple.perm_symm]⟩
    · exact False.elim (hnorms_ne (congrArg Subtype.val heq))
    · let τ₃ := Equiv.swap u₀ u₁; let E₃ := E₂.perm τ₃
      have hsw (i : Fin n) : τ₃ (Fin.castAdd 2 i) = Fin.castAdd 2 i :=
        Equiv.swap_apply_of_ne_of_ne (castAdd_ne_natAdd i 0) (castAdd_ne_natAdd i 1)
      obtain ⟨p, hp⟩ := caseThree_second_build hStd hJm ltN E₃
        (by rw [effectiveTupleResponse_perm, h2_resp]) hgt
        (fun i ↦ by rw [EffectiveTuple.perm_breakline, hsw i]; exact h2_B i)
        (by rw [EffectiveTuple.perm_breakline, Equiv.swap_apply_left]; exact h2_u1)
        (by rw [EffectiveTuple.perm_breakline, Equiv.swap_apply_right]; exact h2_u0)
        (by rw [EffectiveTuple.perm_orientations, hsw k₂]; exact h2_σk2)
        (by rw [EffectiveTuple.perm_orientations, Equiv.swap_apply_left]; exact h2_σu1)
        (by rw [EffectiveTuple.perm_orientations, hsw k₁]; exact h2_σk1)
        (by rw [EffectiveTuple.perm_orientations, Equiv.swap_apply_right]; exact h2_σu0)
      exact ⟨p, (π₀ * τ₁ * τ₂ * τ₃).symm, by
        have hEp : E₃ = E.perm (π₀ * τ₁ * τ₂ * τ₃) := by
          dsimp only [E₃, E₂, E₁', E₁]
          rw [EffectiveTuple.perm_perm, EffectiveTuple.perm_perm, EffectiveTuple.perm_perm,
            mul_assoc, mul_assoc]
        rw [← hp, hEp, EffectiveTuple.perm_symm]⟩

/-- Full structural classification for Theorem 3.2(iii): every realizing width-`(n + 2)` tuple
belongs uniquely to either the first family or the second family up to a unique neuron permutation.
-/
theorem caseThree_classification (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN]
    (E : EffectiveTuple O (n + 2)) (hE : effectiveTupleResponse E = f) :
    (∃! ps : Equiv.Perm (Fin (n + 2)) × ({σ : Fin n → ℝ // IsOrientationVec σ} × ℝ),
      E = (caseThreeFirstTuple hStd hJm ps.2).perm ps.1) ∨
    (∃! pp : Equiv.Perm (Fin (n + 2)) × caseThreeSecondIndexSet S Δ a ltN,
      E = (caseThreeSecondTuple hStd hJm ltN pp.2).perm pp.1) := by
  have hMin := isMinimalWidth_succ_succ_of_singleNormalOrientations_empty hStd hJm
  rcases caseThree_exists_perm hStd hJm ltN hMin E hE with ⟨sr, π, hEq⟩ | ⟨p, π, hEq⟩
  · left; refine ⟨(π, sr), hEq, fun ⟨π', sr'⟩ hEq' ↦ ?_⟩
    obtain rfl := caseThreeFirstTuple_perm_inj hStd hJm (by
      rw [← EffectiveTuple.perm_perm, ← hEq, hEq', EffectiveTuple.perm_symm])
    exact Prod.ext (perm_injective_of_isMinimalWidth hMin (caseThreeFirstTuple hStd hJm sr)
      (effectiveTupleResponse_caseThreeFirstTuple hStd hJm sr) (hEq.symm.trans hEq')).symm rfl
  · right; refine ⟨(π, p), hEq, fun ⟨π', p'⟩ hEq' ↦ ?_⟩
    obtain rfl := caseThreeSecondTuple_perm_inj hStd hJm ltN (by
      rw [← EffectiveTuple.perm_perm, ← hEq, hEq', EffectiveTuple.perm_symm])
    exact Prod.ext (perm_injective_of_isMinimalWidth hMin (caseThreeSecondTuple hStd hJm ltN p)
      (effectiveTupleResponse_caseThreeSecondTuple hStd hJm ltN p) (hEq.symm.trans hEq')).symm rfl

/-- Explicit bijection of Theorem 3.2(iii) between `EffectiveModPerm O (n + 2) f` and
`(\{\pm 1\}^n \times \mathbb{R}) \oplus \mathrm{caseThreeSecondIndexSet}` (Eq. ``).
-/
noncomputable def minimalRepCaseThreeEquiv (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    EffectiveModPerm O (n + 2) f ≃
      ({σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) ⊕ caseThreeSecondIndexSet S Δ a ltN := by
  have hMin := isMinimalWidth_succ_succ_of_singleNormalOrientations_empty hStd hJm
  let toQ : ({σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) ⊕ caseThreeSecondIndexSet S Δ a ltN →
      EffectiveModPerm O (n + 2) f := Sum.elim
    (fun sr ↦ EffectiveModPerm.mk
      ⟨caseThreeFirstTuple hStd hJm sr, effectiveTupleResponse_caseThreeFirstTuple hStd hJm sr⟩)
    (fun p ↦ EffectiveModPerm.mk
      ⟨caseThreeSecondTuple hStd hJm ltN p,
        effectiveTupleResponse_caseThreeSecondTuple hStd hJm ltN p⟩)
  refine (Equiv.ofBijective toQ ⟨?_, ?_⟩).symm
  · rintro (sr₁ | p₁) (sr₂ | p₂) hEq <;>
      obtain ⟨π, hπ⟩ := EffectiveModPerm.mk_eq_mk_iff.mp hEq <;> dsimp only at hπ
    · exact congrArg Sum.inl (caseThreeFirstTuple_perm_inj hStd hJm hπ)
    · exact False.elim (caseThreeFirstTuple_perm_ne_caseThreeSecondTuple_perm
        hStd hJm ltN sr₁ p₂ π 1 (by rw [EffectiveTuple.perm_one, hπ]))
    · exact False.elim (caseThreeFirstTuple_perm_ne_caseThreeSecondTuple_perm
        hStd hJm ltN sr₂ p₁ 1 π (by rw [EffectiveTuple.perm_one, hπ]))
    · exact congrArg Sum.inr (caseThreeSecondTuple_perm_inj hStd hJm ltN hπ)
  · intro q; obtain ⟨x, rfl⟩ := EffectiveModPerm.exists_rep q
    rcases caseThree_exists_perm hStd hJm ltN hMin x.1 x.2 with ⟨sr, π, hπ⟩ | ⟨p, π, hπ⟩
    · exact ⟨Sum.inl sr, EffectiveModPerm.mk_eq_mk_iff.mpr ⟨π, hπ⟩⟩
    · exact ⟨Sum.inr p, EffectiveModPerm.mk_eq_mk_iff.mpr ⟨π, hπ⟩⟩

/-- Theorem 3.2(iii) (``, lines 497–502, 559–673, Eq. ``): if
`J(\mathfrak{m}) = \emptyset` for every `\mathfrak{m} \in \mathcal{N}`, then the minimal
representation of `f` uses `n + 2` neurons and `EffectiveModPerm O (n + 2) f` is in bijection
with `(\{\pm 1\}^n \times \mathbb{R}) \oplus \mathrm{caseThreeSecondIndexSet}`. -/
theorem minimalRep_case_three (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    IsMinimalWidth (n + 2) f ∧
      Nonempty (EffectiveModPerm O (n + 2) f ≃
        ({σ : Fin n → ℝ // IsOrientationVec σ} × ℝ) ⊕ caseThreeSecondIndexSet S Δ a ltN) :=
  ⟨isMinimalWidth_succ_succ_of_singleNormalOrientations_empty hStd hJm,
    ⟨minimalRepCaseThreeEquiv hStd hJm ltN⟩⟩

end CaseThree

/-! ### Remark 3.3: One-dimensional input (`d_0 = 1`) dichotomy -/

/-- Canonical unit basis vector `1 \in \mathbb{R}^1` (line 677). -/
noncomputable def oneDimPosNormal : InputSpace 1 := EuclideanSpace.single 0 1

private lemma oneDimPosNormal_ne_zero : oneDimPosNormal ≠ 0 := fun h0 ↦ by
  have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [oneDimPosNormal] at h

private lemma oneDim_vec_eq_smul (v : InputSpace 1) : v = (v.ofLp 0) • oneDimPosNormal := by
  ext i; rw [Fin.eq_zero i]; simp [oneDimPosNormal]

private lemma oneDim_mem_span_singleton {m : InputSpace 1} (hm : m ≠ 0) (v : InputSpace 1) :
    v ∈ Submodule.span ℝ {m} := by
  have hm0 : m.ofLp 0 ≠ 0 := fun h0 ↦ hm (by ext i; rw [Fin.eq_zero i, h0]; rfl)
  rw [show v = (v.ofLp 0 / m.ofLp 0) • m from by
    ext i; rw [Fin.eq_zero i]; simp [div_mul_cancel₀ _ hm0]]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m)

/-- Unique positive unit normal in any 1-dimensional orientation cone `O : OrientationCone 1`:
`O.unitSphere = {O.posNormal oneDimPosNormal}` (line 677). -/
theorem unitSphere_oneDim (O : OrientationCone 1) :
    O.unitSphere = {O.posNormal oneDimPosNormal} := by
  let m₀ := O.posNormal oneDimPosNormal
  have hm₀_mem : m₀ ∈ O.unitSphere := O.posNormal_mem_unitSphere oneDimPosNormal_ne_zero
  ext x; rw [Set.mem_singleton_iff]; refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hm₀_mem⟩
  have hsq (v : InputSpace 1) (hv : v ∈ O.unitSphere) : (v.ofLp 0) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    simp only [O.norm_eq_one_of_mem_unitSphere hv, one_pow, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq x hx).trans (hsq m₀ hm₀_mem).symm) with h | h
  · change x = m₀; rw [oneDim_vec_eq_smul x, oneDim_vec_eq_smul m₀, h]
  · exact False.elim (O.neg_not_mem (O.mem_posSet_of_mem_unitSphere hm₀_mem)
      ((show -m₀ = x from by rw [oneDim_vec_eq_smul x, oneDim_vec_eq_smul m₀, h, neg_smul]) ▸
        O.mem_posSet_of_mem_unitSphere hx))

/-- Effective-tuple parametrization for any 1-dimensional orientation cone `O : OrientationCone 1`
(line 677): `\mathcal{E}_{d_1} \simeq \mathbb{R}^{d_1} \times (\mathbb{R} \setminus \{0\})^{d_1}
\times \{\pm 1\}^{d_1} \times \mathbb{R}`. -/
noncomputable def oneDimEffectiveTupleEquiv (O : OrientationCone 1) (d₁ : ℕ) :
    EffectiveTuple O d₁ ≃
      (Fin d₁ → ℝ) × (Fin d₁ → {x : ℝ // x ≠ 0}) ×
        (Fin d₁ → {x : ℝ // x = 1 ∨ x = -1}) × ℝ where
  toFun E := (E.offsets, fun j ↦ ⟨E.kinks j, E.kinks_ne_zero j⟩,
    fun j ↦ ⟨E.orientations j, E.orientations_mem j⟩, E.outBias)
  invFun p :=
    { normals := fun _ ↦ O.posNormal oneDimPosNormal
      normals_mem := fun _ ↦ unitSphere_oneDim O ▸ Set.mem_singleton _
      offsets := p.1, kinks := fun j ↦ (p.2.1 j).1, kinks_ne_zero := fun j ↦ (p.2.1 j).2
      orientations := fun j ↦ (p.2.2.1 j).1, orientations_mem := fun j ↦ (p.2.2.1 j).2
      outBias := p.2.2.2 }
  left_inv E := EffectiveTuple.ext (funext fun j ↦
    ((Set.mem_singleton_iff.mp (unitSphere_oneDim O ▸ E.normals_mem j))).symm) rfl rfl rfl rfl
  right_inv _ := rfl

/-- When `d_0 = 1`, `J(m) = \{\pm 1\}^n` is nonempty for any nonzero normal `m` (line 678). -/
theorem singleNormalOrientations_oneDim {n : ℕ} (nVec : Fin n → InputSpace 1) (Δ : Fin n → ℝ)
    (a : InputSpace 1) {m : InputSpace 1} (hm : m ≠ 0) :
    singleNormalOrientations nVec Δ a m = {σ | IsOrientationVec σ} ∧
      (singleNormalOrientations nVec Δ a m).Nonempty := by
  have hEq : singleNormalOrientations nVec Δ a m = {σ | IsOrientationVec σ} := by
    ext σ; rw [mem_singleNormalOrientations_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, oneDim_mem_span_singleton hm _⟩⟩
  exact ⟨hEq, hEq ▸ ⟨fun _ ↦ 1, isOrientationVec_iff.mpr fun _ ↦ Or.inl rfl⟩⟩

/-- Explicit bijection between `EffectiveModPerm O (n + 1) f` and
`\{(\sigma, j) \in \{\pm 1\}^n \times \{1, \dots, n\} : \sigma_j = 1\}` when `d_0 = 1` and
`J = \emptyset` (line 686). -/
noncomputable def minimalRepOneDimCaseTwoEquiv {n : ℕ} {O : OrientationCone 1}
    {f : InputSpace 1 → ℝ} {S : Fin n → Breakline 1} {Δ : Fin n → ℝ} {a : InputSpace 1} {b : ℝ}
    (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hMin : IsMinimalWidth (n + 1) f) :
    EffectiveModPerm O (n + 1) f ≃
      {p : (Fin n → ℝ) × Fin n // IsOrientationVec p.1 ∧ p.1 p.2 = 1} := by
  let m₀ := O.posNormal oneDimPosNormal
  have hm₀_ne := O.ne_zero_of_mem_unitSphere (O.posNormal_mem_unitSphere oneDimPosNormal_ne_zero)
  have hnormal (j : Fin n) : (S j).1 = m₀ :=
    Set.mem_singleton_iff.mp (unitSphere_oneDim O ▸ hStd.normals_mem j)
  have h1D := (singleNormalOrientations_oneDim (fun j ↦ (S j).1) Δ a hm₀_ne).1
  have hset : caseTwoIndexSet S Δ a =
      {p : (Fin n → ℝ) × Fin n | IsOrientationVec p.1 ∧ p.1 p.2 = 1} := by
    ext p; rw [mem_caseTwoIndexSet_iff, hnormal p.2, h1D, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact (minimalRepCaseTwoEquiv hStd hJ hMin).trans
    { toFun := fun q ↦ ⟨q.1, (Set.ext_iff.mp hset q.1).mp q.2⟩
      invFun := fun q ↦ ⟨q.1, (Set.ext_iff.mp hset q.1).mpr q.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Explicit bijection `\{(\sigma, j) \in \{\pm 1\}^n \times \mathrm{Fin}\, n : \sigma_j = 1\}`
`\simeq \{\pm 1\}^{n - 1} \times \mathrm{Fin}\, n` via `Fin.succAbove p.2` (line 686). -/
def oneDimFixedSignOrientationEquiv {n : ℕ} (hn : 0 < n) :
    {p : (Fin n → ℝ) × Fin n // IsOrientationVec p.1 ∧ p.1 p.2 = 1} ≃
      (Fin (n - 1) → {x : ℝ // x = 1 ∨ x = -1}) × Fin n :=
  let eFin : Fin n ≃ Fin ((n - 1) + 1) := finCongr (Nat.sub_add_cancel hn).symm
  let ins (j : Fin n) (v : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
    (eFin j).insertNth (α := fun _ ↦ ℝ) (1 : ℝ) v (eFin i)
  { toFun := fun q ↦
      (fun k ↦ ⟨q.1.1 (eFin.symm ((eFin q.1.2).succAbove k)),
        (isOrientationVec_iff.mp q.2.1) _⟩, q.1.2)
    invFun := fun r ↦ ⟨(ins r.2 fun k ↦ (r.1 k).1, r.2),
      ⟨isOrientationVec_iff.mpr fun i ↦ by
        dsimp only [ins]
        by_cases hi : eFin i = eFin r.2
        · rw [hi, Fin.insertNth_apply_same]; exact Or.inl rfl
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi
          rw [← hk, Fin.insertNth_apply_succAbove]; exact (r.1 k).2,
       by dsimp only [ins]; exact Fin.insertNth_apply_same _ _ _⟩⟩
    left_inv := fun q ↦ by
      apply Subtype.ext; refine Prod.ext (funext fun i ↦ ?_) rfl; dsimp only [ins]
      by_cases hi : eFin i = eFin q.1.2
      · rw [eFin.injective hi, Fin.insertNth_apply_same, q.2.2]
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi
        rw [← hk, Fin.insertNth_apply_succAbove, hk, Equiv.symm_apply_apply]
    right_inv := fun r ↦ Prod.ext (funext fun k ↦ Subtype.ext (by
      dsimp only [ins]; rw [Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove])) rfl }

/-- Remark 3.3 (`d_0 = 1` dichotomy, lines 676–689): in dimension `1`, Case (iii) of Theorem 3.2
never occurs, so minimal representations use `n` neurons (`J \neq \emptyset`) or `n + 1` neurons
(`J = \emptyset`). -/
theorem minimalRep_oneDim_dichotomy {n : ℕ} {O : OrientationCone 1} {f : InputSpace 1 → ℝ}
    {S : Fin n → Breakline 1} {Δ : Fin n → ℝ} {a : InputSpace 1} {b : ℝ}
    (hStd : IsStdRep O f S Δ a b) :
    ((zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty ∧
      IsMinimalWidth n f ∧
      Nonempty (EffectiveModPerm O n f ≃ zeroSlopeOrientations (fun j ↦ (S j).1) Δ a)) ∨
    (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅ ∧
      IsMinimalWidth (n + 1) f ∧
      Nonempty (EffectiveModPerm O (n + 1) f ≃
        {p : (Fin n → ℝ) × Fin n // IsOrientationVec p.1 ∧ p.1 p.2 = 1}) ∧
      Nonempty ({p : (Fin n → ℝ) × Fin n // IsOrientationVec p.1 ∧ p.1 p.2 = 1} ≃
        (Fin (n - 1) → {x : ℝ // x = 1 ∨ x = -1}) × Fin n)) := by
  by_cases hJ : (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty
  · exact Or.inl ⟨hJ, minimalRep_case_one hStd hJ⟩
  · right; rw [Set.not_nonempty_iff_eq_empty] at hJ
    let m₀ := O.posNormal oneDimPosNormal
    have hm₀_ne := O.ne_zero_of_mem_unitSphere (O.posNormal_mem_unitSphere oneDimPosNormal_ne_zero)
    have hnormal0 : (S ⟨0, hStd.pos_width⟩).1 = m₀ :=
      Set.mem_singleton_iff.mp (unitSphere_oneDim O ▸ hStd.normals_mem ⟨0, hStd.pos_width⟩)
    have hJm : ∃ m ∈ breaklineNormalSet S,
        (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty :=
      ⟨m₀, mem_breaklineNormalSet_iff.mpr ⟨⟨0, hStd.pos_width⟩, hnormal0⟩,
        (singleNormalOrientations_oneDim (fun j ↦ (S j).1) Δ a hm₀_ne).2⟩
    have hMin := (minimalRep_case_two hStd hJ hJm).1
    exact ⟨hJ, hMin, ⟨minimalRepOneDimCaseTwoEquiv hStd hJ hMin⟩,
      ⟨oneDimFixedSignOrientationEquiv hStd.pos_width⟩⟩

end Papers.arxiv_2108_05643
