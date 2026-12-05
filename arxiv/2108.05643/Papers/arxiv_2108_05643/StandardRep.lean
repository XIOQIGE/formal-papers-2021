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

public import Papers.arxiv_2108_05643.BreaklineCalculus

/-!
# Standard Representation of Shallow ReLU Realization Functions

Formalizes Section 3, Lemma 3.1 (``, Eqs. `` and ``)
and the orientation sets `J`, `J(\mathfrak{n})`, `J(\mathfrak{n}, \mathfrak{n}')`, and
`\mathbb{I}(\mathfrak{n})` of Dereich and Kassing (`arXiv:2108.05643v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2108_05643.IsStdRep`, `Papers.arxiv_2108_05643.stdRep_unique`,
  `Papers.arxiv_2108_05643.exists_unique_stdRep_of_isRepresentable`: Lemma 3.1(i) existence and
  uniqueness (up to permutation) of the standard breakline representation of `f \in \mathcal{F}`.
- `Papers.arxiv_2108_05643.flippedSlope`, `Papers.arxiv_2108_05643.flippedBias`,
  `Papers.arxiv_2108_05643.stdRep_orientation_flip`: Lemma 3.1(ii), Eq. ``.
- `Papers.arxiv_2108_05643.agrees_up_to_affine_iff_effectiveKink`,
  `Papers.arxiv_2108_05643.exists_neuron_with_breakline_of_response_eq`: Lemma 3.1(iii),
  Eq. `` and neuron-breakline necessity.
- `Papers.arxiv_2108_05643.IsOrientationVec`, `Papers.arxiv_2108_05643.zeroSlopeOrientations`,
  `Papers.arxiv_2108_05643.singleNormalOrientations`,
  `Papers.arxiv_2108_05643.pairNormalOrientations`, `Papers.arxiv_2108_05643.normalIndices`,
  and sign-flip closure lemmas (lines 469–482).

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 3 (lines 382–482):
  - Lemma 3.1(i) (``, lines 388–391 & 414–442): `IsStdRep`, `stdRep_unique`,
    `exists_unique_stdRep_of_isRepresentable`.
  - Lemma 3.1(ii) (``, lines 392–400 & 445–457): `flippedSlope`, `flippedBias`,
    `stdRep_orientation_flip`.
  - Lemma 3.1(iii) (``, lines 401–410 & 459–466): `effectiveKink`,
    `agrees_up_to_affine_iff_effectiveKink`, `exists_neuron_with_breakline_of_response_eq`.
  - Orientation sets `J`, `J(\mathfrak{n})`, `J(\mathfrak{n}, \mathfrak{n}')`, and
    `\mathbb{I}(\mathfrak{n})` (lines 469–482): `zeroSlopeOrientations`,
    `singleNormalOrientations`, `pairNormalOrientations`, `normalIndices`,
    `flipSignAt_mem_singleNormalOrientations`, `exists_mem_singleNormalOrientations_eq_one`,
    `flipSignAt_mem_pairNormalOrientations_left`, `flipSignAt_mem_pairNormalOrientations_right`.

## Formalization Notes

None.
-/

public section

open Function Module Set Topology
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2108_05643

/-! ### Lemma 3.1(i): Existence and uniqueness of standard breakline representation -/

/-- Predicate expressing that `(S, Δ, a, b)` is a standard representation of `f` with `n`
breaklines relative to orientation cone `O` (Lemma 3.1(i), lines 388–391): `0 < n`, normals lie in
`O.unitSphere`, breaklines `S_1, \dots, S_n` are pairwise distinct, kinks `\Delta_j \neq 0`, and
`f(x) = \mathfrak{N}^{(\mathfrak{n}, o, \Delta)}(x) + a \cdot x + b` on `\mathbb{R}^{d_0}`. -/
structure IsStdRep {d₀ : ℕ} (O : OrientationCone d₀) (f : InputSpace d₀ → ℝ)
    {n : ℕ} (S : Fin n → Breakline d₀) (Δ : Fin n → ℝ) (a : InputSpace d₀) (b : ℝ) : Prop where
  pos_width : 0 < n
  normals_mem : ∀ j : Fin n, (S j).1 ∈ O.unitSphere
  injective_breaklines : Function.Injective S
  kinks_ne_zero : ∀ j : Fin n, Δ j ≠ 0
  eq_response : ∀ x : InputSpace d₀,
    f x = stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ x + ⟪a, x⟫_ℝ + b

/-- Every function admitting a standard representation `IsStdRep` is non-affine (since it fails to
be differentiable along `P_0`). -/
theorem not_isAffineFunc_of_isStdRep {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (h : IsStdRep O f S Δ a b) :
    ¬ IsAffineFunc f := by
  rw [isAffineFunc_iff]
  rintro ⟨a', b', haff⟩
  let i₀ : Fin n := ⟨0, h.pos_width⟩
  obtain ⟨x₀, hx₀, _⟩ := exists_mem_breaklineHyperplane_avoiding_others O
    h.normals_mem h.injective_breaklines i₀
  have hdiff_f : DifferentiableAt ℝ f x₀ := by
    have hfeq : f = fun x ↦ ⟪a', x⟫_ℝ + b' := funext haff
    rw [hfeq]
    exact ((innerSL ℝ a').differentiableAt).add (differentiableAt_const b')
  have hfeq2 : f = fun x ↦
      stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ x + ⟪a, x⟫_ℝ + b :=
    funext h.eq_response
  rw [hfeq2, differentiableAt_stdResponse_add_affine_iff O h.normals_mem
    h.injective_breaklines h.kinks_ne_zero a b x₀] at hdiff_f
  exact hdiff_f i₀ hx₀

/-- Uniqueness in Lemma 3.1(i) (lines 431–442): if `(S, Δ, a, b)` and `(S', Δ', a', b')` are two
standard representations of the same function `f` with `n` and `n'` breaklines, then there is a
bijection `π : Fin n ≃ Fin n'` with `S' ∘ π = S` and `Δ' ∘ π = Δ`, and moreover `a' = a` and
`b' = b`. -/
theorem stdRep_unique {d₀ n n' : ℕ} (O : OrientationCone d₀) {f : InputSpace d₀ → ℝ}
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}
    {S' : Fin n' → Breakline d₀} {Δ' : Fin n' → ℝ} {a' : InputSpace d₀} {b' : ℝ}
    (h : IsStdRep O f S Δ a b) (h' : IsStdRep O f S' Δ' a' b') :
    (∃ π : Fin n ≃ Fin n', (∀ i : Fin n, S' (π i) = S i ∧ Δ' (π i) = Δ i)) ∧
      a' = a ∧ b' = b := by
  have hf_eq : (fun x ↦ stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ x + ⟪a, x⟫_ℝ + b) =
      f := funext fun x ↦ (h.eq_response x).symm
  have hf'_eq : (fun x ↦ stdResponse (fun j ↦ (S' j).1) (fun j ↦ (S' j).2) Δ' x + ⟪a', x⟫_ℝ + b') =
      f := funext fun x ↦ (h'.eq_response x).symm
  have hlocus : ∀ x : InputSpace d₀,
      (∃ i : Fin n, x ∈ breaklineHyperplane (S i)) ↔
        (∃ j : Fin n', x ∈ breaklineHyperplane (S' j)) := fun x ↦ by
    have hd1 := differentiableAt_stdResponse_add_affine_iff O h.normals_mem
      h.injective_breaklines h.kinks_ne_zero a b x
    have hd2 := differentiableAt_stdResponse_add_affine_iff O h'.normals_mem
      h'.injective_breaklines h'.kinks_ne_zero a' b' x
    rw [hf_eq] at hd1
    rw [hf'_eq] at hd2
    have hnot : (¬ ∀ i : Fin n, x ∉ breaklineHyperplane (S i)) ↔
        (¬ ∀ j : Fin n', x ∉ breaklineHyperplane (S' j)) := not_congr (hd1.symm.trans hd2)
    simpa [not_forall] using hnot
  have hmatch_fwd : ∀ i : Fin n, ∃ j : Fin n', S' j = S i ∧ Δ' j = Δ i := fun i ↦ by
    classical
    -- Choose `x` on `P_i` avoiding all other breaklines from `S` and `S'`.
    let allB : Finset (Breakline d₀) :=
      (Finset.univ.image S) ∪ (Finset.univ.image S')
    have hB_norm : ∀ B ∈ allB, B.1 ∈ O.unitSphere := by
      intro B hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h1; exact h.normals_mem k
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h2; exact h'.normals_mem k
    have hi_mem : S i ∈ allB :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem S (Finset.mem_univ i))
    let eB : Fin allB.card ≃ {B // B ∈ allB} := allB.equivFin.symm
    let SB : Fin allB.card → Breakline d₀ := fun k ↦ (eB k).1
    have hSB_norm : ∀ k, (SB k).1 ∈ O.unitSphere := fun k ↦ hB_norm (eB k).1 (eB k).2
    have hSB_inj : Function.Injective SB := fun k₁ k₂ hk ↦ eB.injective (Subtype.ext hk)
    let k₀ : Fin allB.card := eB.symm ⟨S i, hi_mem⟩
    have hk₀ : SB k₀ = S i := by simp [SB, k₀]
    obtain ⟨x, hx_on, hx_off⟩ :=
      exists_mem_breaklineHyperplane_avoiding_others O hSB_norm hSB_inj k₀
    rw [hk₀] at hx_on
    have hx_ex' : ∃ j : Fin n', x ∈ breaklineHyperplane (S' j) := (hlocus x).mp ⟨i, hx_on⟩
    obtain ⟨j, hxj⟩ := hx_ex'
    have hSj_eq : S' j = S i := by
      by_contra hne
      let kj : Fin allB.card := eB.symm ⟨S' j,
        Finset.mem_union_right _ (Finset.mem_image_of_mem S' (Finset.mem_univ j))⟩
      have hkj_ne : kj ≠ k₀ := by
        intro hEq
        have : (eB kj).1 = (eB k₀).1 := congrArg (fun u ↦ (eB u).1) hEq
        simp only [kj, k₀, Equiv.apply_symm_apply] at this
        exact hne this
      have hnot := hx_off kj hkj_ne
      simp only [SB, kj, Equiv.apply_symm_apply] at hnot
      exact hnot hxj
    refine ⟨j, hSj_eq, ?_⟩
    have hx_other : ∀ i₂ : Fin n, i₂ ≠ i → x ∉ breaklineHyperplane (S i₂) := by
      intro i₂ hi₂
      have hne : S i₂ ≠ S i := fun hEq ↦ hi₂ (h.injective_breaklines hEq)
      let ki₂ : Fin allB.card := eB.symm ⟨S i₂,
        Finset.mem_union_left _ (Finset.mem_image_of_mem S (Finset.mem_univ i₂))⟩
      have hki₂_ne : ki₂ ≠ k₀ := by
        intro hEq
        have : (eB ki₂).1 = (eB k₀).1 := congrArg (fun u ↦ (eB u).1) hEq
        simp only [ki₂, k₀, Equiv.apply_symm_apply] at this
        exact hne this
      simpa [SB, ki₂] using hx_off ki₂ hki₂_ne
    have hx_other' : ∀ j₂ : Fin n', j₂ ≠ j → x ∉ breaklineHyperplane (S' j₂) := by
      intro j₂ hj₂
      have hne : S' j₂ ≠ S i := by
        rw [← hSj_eq]
        exact fun hEq ↦ hj₂ (h'.injective_breaklines hEq)
      let kj₂ : Fin allB.card := eB.symm ⟨S' j₂,
        Finset.mem_union_right _ (Finset.mem_image_of_mem S' (Finset.mem_univ j₂))⟩
      have hkj₂_ne : kj₂ ≠ k₀ := by
        intro hEq
        have : (eB kj₂).1 = (eB k₀).1 := congrArg (fun u ↦ (eB u).1) hEq
        simp only [kj₂, k₀, Equiv.apply_symm_apply] at this
        exact hne this
      simpa [SB, kj₂] using hx_off kj₂ hkj₂_ne
    have hjump1 := directional_kink_jump O (Δ := Δ) h.normals_mem a b i hx_on hx_other
    have hjump2 := directional_kink_jump O (Δ := Δ') h'.normals_mem a' b' j hxj hx_other'
    have hcurve1 : (fun t : ℝ ↦
        stdResponse (fun k ↦ (S k).1) (fun k ↦ (S k).2) Δ (x + t • (S i).1) +
          ⟪a, x + t • (S i).1⟫_ℝ + b) = fun t ↦ f (x + t • (S i).1) :=
      funext fun t ↦ (h.eq_response _).symm
    have hcurve2 : (fun t : ℝ ↦
        stdResponse (fun k ↦ (S' k).1) (fun k ↦ (S' k).2) Δ' (x + t • (S' j).1) +
          ⟪a', x + t • (S' j).1⟫_ℝ + b') = fun t ↦ f (x + t • (S i).1) := by
      ext t
      rw [hSj_eq]
      exact (h'.eq_response _).symm
    rw [hcurve1] at hjump1
    rw [hcurve2] at hjump2
    have hr_eq := hasDerivWithinAt_Ici_unique hjump2.1 hjump1.1
    have hl_eq := hasDerivWithinAt_Iic_unique hjump2.2 hjump1.2
    linarith
  have hmatch_bwd : ∀ j : Fin n', ∃ i : Fin n, S i = S' j := fun j ↦ by
    classical
    obtain ⟨x, hx_on, hx_off⟩ := exists_mem_breaklineHyperplane_avoiding_others O
      h'.normals_mem h'.injective_breaklines j
    obtain ⟨i, hxi⟩ := (hlocus x).mpr ⟨j, hx_on⟩
    obtain ⟨j₂, hSj₂, -⟩ := hmatch_fwd i
    by_cases hjj : j₂ = j
    · exact ⟨i, by rw [← hjj, hSj₂]⟩
    · exfalso
      rw [← hSj₂] at hxi
      exact hx_off j₂ hjj hxi
  choose toF htoF using hmatch_fwd
  choose invF hinvF using hmatch_bwd
  have hleft : LeftInverse invF toF := fun i ↦
    h.injective_breaklines ((hinvF (toF i)).trans (htoF i).1)
  have hright : RightInverse invF toF := fun j ↦
    h'.injective_breaklines ((htoF (invF j)).1.trans (hinvF j))
  let π : Fin n ≃ Fin n' := ⟨toF, invF, hleft, hright⟩
  have hstd_eq : ∀ x : InputSpace d₀,
      stdResponse (fun j ↦ (S' j).1) (fun j ↦ (S' j).2) Δ' x =
      stdResponse (fun i ↦ (S i).1) (fun i ↦ (S i).2) Δ x := fun x ↦ by
    simp only [stdResponse_apply]
    rw [← π.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hSπ : S' (π i) = S i := (htoF i).1
    have hΔπ : Δ' (π i) = Δ i := (htoF i).2
    rw [hSπ, hΔπ]
  have haff_eq : ∀ x : InputSpace d₀, ⟪a', x⟫_ℝ + b' = ⟪a, x⟫_ℝ + b := fun x ↦ by
    have h1 := h.eq_response x
    have h2 := h'.eq_response x
    rw [hstd_eq x] at h2
    linarith
  have hb_eq : b' = b := by
    have h0 := haff_eq 0
    simpa using h0
  have ha_eq : a' = a := by
    have hinner : ∀ x : InputSpace d₀, ⟪a' - a, x⟫_ℝ = 0 := fun x ↦ by
      have hx := haff_eq x
      rw [hb_eq] at hx
      rw [inner_sub_left]
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (a' - a)))
  exact ⟨⟨π, fun i ↦ htoF i⟩, ha_eq, hb_eq⟩

/-- Lemma 3.1(i) (``, lines 388–391): every representable function
`f \in \mathcal{F}` is either affine or admits a unique (up to permutation) standard breakline
representation `IsStdRep O f S Δ a b`. -/
theorem exists_unique_stdRep_of_isRepresentable {d₀ : ℕ} (O : OrientationCone d₀)
    {f : InputSpace d₀ → ℝ} (hf : IsRepresentable f) :
    IsAffineFunc f ∨
      ∃ (n : ℕ) (S : Fin n → Breakline d₀) (Δ : Fin n → ℝ) (a : InputSpace d₀) (b : ℝ),
        IsStdRep O f S Δ a b ∧
        ∀ (n' : ℕ) (S' : Fin n' → Breakline d₀) (Δ' : Fin n' → ℝ)
          (a' : InputSpace d₀) (b' : ℝ),
          IsStdRep O f S' Δ' a' b' →
            (∃ π : Fin n ≃ Fin n', ∀ i : Fin n, S' (π i) = S i ∧ Δ' (π i) = Δ i) ∧
              a' = a ∧ b' = b := by
  classical
  rw [isRepresentable_iff] at hf
  obtain ⟨d₁, W, rfl⟩ := hf
  obtain ⟨a, b, hdecomp⟩ := exists_affine_decomp_response O W
  let nzBreaklines : Finset (Breakline d₀) :=
    (networkBreaklines O W).filter fun S ↦ effectiveKink O W S ≠ 0
  by_cases hEmp : nzBreaklines = ∅
  · left
    rw [isAffineFunc_iff]
    refine ⟨a, b, fun x ↦ ?_⟩
    rw [hdecomp x]
    have hsum0 : (∑ S ∈ networkBreaklines O W,
        effectiveKink O W S * Real.relu (⟪S.1, x⟫_ℝ - S.2)) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hk0 : effectiveKink O W S = 0 := by
        by_contra hne
        have hmem : S ∈ nzBreaklines := Finset.mem_filter.mpr ⟨hS, hne⟩
        rw [hEmp] at hmem
        exact Finset.notMem_empty S hmem
      rw [hk0, zero_mul]
    rw [hsum0, zero_add]
  · right
    have hne : nzBreaklines.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
    let n := nzBreaklines.card
    have hn_pos : 0 < n := Finset.card_pos.mpr hne
    let e : Fin n ≃ {S // S ∈ nzBreaklines} := nzBreaklines.equivFin.symm
    let S : Fin n → Breakline d₀ := fun i ↦ (e i).1
    let Δ : Fin n → ℝ := fun i ↦ effectiveKink O W (S i)
    have hRep : IsStdRep O (response W) S Δ a b :=
      { pos_width := hn_pos
        normals_mem := fun i ↦ mem_unitSphere_of_mem_networkBreaklines O W
          (Finset.mem_filter.mp (e i).2).1
        injective_breaklines := fun i₁ i₂ hEq ↦ e.injective (Subtype.ext hEq)
        kinks_ne_zero := fun i ↦ (Finset.mem_filter.mp (e i).2).2
        eq_response := fun x ↦ by
          rw [hdecomp x, stdResponse_apply]
          congr 2
          have hfilt : (∑ B ∈ networkBreaklines O W,
              effectiveKink O W B * Real.relu (⟪B.1, x⟫_ℝ - B.2)) =
              ∑ B ∈ nzBreaklines,
                effectiveKink O W B * Real.relu (⟪B.1, x⟫_ℝ - B.2) := by
            rw [← Finset.sum_filter_add_sum_filter_not (networkBreaklines O W)
              (fun B ↦ effectiveKink O W B ≠ 0)]
            have hzero : (∑ B ∈ (networkBreaklines O W).filter
                (fun B ↦ ¬ effectiveKink O W B ≠ 0),
                effectiveKink O W B * Real.relu (⟪B.1, x⟫_ℝ - B.2)) = 0 := by
              refine Finset.sum_eq_zero fun B hB ↦ ?_
              have hk0 : effectiveKink O W B = 0 := not_not.mp (Finset.mem_filter.mp hB).2
              rw [hk0, zero_mul]
            rw [hzero, add_zero]
          rw [hfilt, ← Finset.sum_coe_sort nzBreaklines]
          exact (e.sum_comp fun u : {B // B ∈ nzBreaklines} ↦
            effectiveKink O W u.1 * Real.relu (⟪u.1.1, x⟫_ℝ - u.1.2)).symm }
    exact ⟨n, S, Δ, a, b, hRep,
      fun n' S' Δ' a' b' hRep' ↦ stdRep_unique O hRep hRep'⟩

/-! ### Lemma 3.1(ii): Orientation-flipped representations (``) -/

/-- Predicate that `\sigma : Fin n → ℝ` is a tuple of orientations in `\{\pm 1\}^n`. -/
def IsOrientationVec {n : ℕ} (σ : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, σ j = 1 ∨ σ j = -1

@[simp]
theorem isOrientationVec_iff {n : ℕ} {σ : Fin n → ℝ} :
    IsOrientationVec σ ↔ ∀ j : Fin n, σ j = 1 ∨ σ j = -1 :=
  by rfl

/-- Orientation-adjusted slope `a_\sigma = a + \sum_{j : \sigma_j = -1} \Delta_j \mathfrak{n}_j`
(line 399). -/
noncomputable def flippedSlope {d₀ n : ℕ}
    (nVec : Fin n → InputSpace d₀) (Δ : Fin n → ℝ) (a : InputSpace d₀) (σ : Fin n → ℝ) :
    InputSpace d₀ := by
  classical
  exact a + ∑ j : Fin n, if σ j = -1 then Δ j • nVec j else 0

theorem flippedSlope_def {d₀ n : ℕ}
    (nVec : Fin n → InputSpace d₀) (Δ : Fin n → ℝ) (a : InputSpace d₀) (σ : Fin n → ℝ) :
    flippedSlope nVec Δ a σ =
      a + ∑ j : Fin n, if σ j = -1 then Δ j • nVec j else 0 := by
  classical
  rfl

/-- Orientation-adjusted bias `b_\sigma = b - \sum_{j : \sigma_j = -1} \Delta_j o_j` (line 399). -/
noncomputable def flippedBias {n : ℕ}
    (o Δ : Fin n → ℝ) (b : ℝ) (σ : Fin n → ℝ) : ℝ := by
  classical
  exact b - ∑ j : Fin n, if σ j = -1 then Δ j * o j else 0

theorem flippedBias_def {n : ℕ}
    (o Δ : Fin n → ℝ) (b : ℝ) (σ : Fin n → ℝ) :
    flippedBias o Δ b σ =
      b - ∑ j : Fin n, if σ j = -1 then Δ j * o j else 0 := by
  classical
  rfl

/-- Lemma 3.1(ii), Eq. `` (lines 392–400, 445–457): for every orientation vector
`\sigma \in \{\pm 1\}^n`,
`f(x) = \mathfrak{N}^{(\mathfrak{n}, o, \Delta, \sigma)}(x) + a_\sigma \cdot x + b_\sigma`. -/
theorem stdRep_orientation_flip {d₀ n : ℕ} {O : OrientationCone d₀}
    {f : InputSpace d₀ → ℝ} {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    {a : InputSpace d₀} {b : ℝ} (hRep : IsStdRep O f S Δ a b)
    {σ : Fin n → ℝ} (hσ : IsOrientationVec σ) (x : InputSpace d₀) :
    f x = effectiveResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ σ 0 x +
      ⟪flippedSlope (fun j ↦ (S j).1) Δ a σ, x⟫_ℝ +
      flippedBias (fun j ↦ (S j).2) Δ b σ := by
  classical
  rw [hRep.eq_response x, stdResponse_apply, effectiveResponse_apply, zero_add,
    flippedSlope_def, flippedBias_def, inner_add_left, sum_inner]
  have hdiff :
      (∑ j : Fin n, Δ j * Real.relu (⟪(S j).1, x⟫_ℝ - (S j).2)) =
      (∑ j : Fin n, Δ j * Real.relu (σ j * (⟪(S j).1, x⟫_ℝ - (S j).2))) +
      (∑ j : Fin n, if σ j = -1 then ⟪Δ j • (S j).1, x⟫_ℝ else 0) -
      (∑ j : Fin n, if σ j = -1 then Δ j * (S j).2 else 0) := by
    have hterm : ∀ j : Fin n,
        Δ j * Real.relu (⟪(S j).1, x⟫_ℝ - (S j).2) =
          Δ j * Real.relu (σ j * (⟪(S j).1, x⟫_ℝ - (S j).2)) +
          (if σ j = -1 then ⟪Δ j • (S j).1, x⟫_ℝ else 0) -
          (if σ j = -1 then Δ j * (S j).2 else 0) := fun j ↦ by
      rw [relu_orient_eq (hσ j)]
      split_ifs
      · rw [real_inner_smul_left]; ring
      · ring
    calc (∑ j : Fin n, Δ j * Real.relu (⟪(S j).1, x⟫_ℝ - (S j).2))
        = ∑ j : Fin n,
            (Δ j * Real.relu (σ j * (⟪(S j).1, x⟫_ℝ - (S j).2)) +
              (if σ j = -1 then ⟪Δ j • (S j).1, x⟫_ℝ else 0) -
              (if σ j = -1 then Δ j * (S j).2 else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hinner_ite :
      (∑ j : Fin n, ⟪if σ j = -1 then Δ j • (S j).1 else 0, x⟫_ℝ) =
      ∑ j : Fin n, if σ j = -1 then ⟪Δ j • (S j).1, x⟫_ℝ else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hinner_ite, hdiff]
  ring

/-! ### Lemma 3.1(iii): Agreement up to an affine function (``) -/

/-- Target kink of a breakline `B` in a standard representation `(S, Δ)`: equals `\Delta_i` if
`B = S_i`, and `0` otherwise (lines 406–407). -/
noncomputable def stdBreaklineKink {d₀ n : ℕ}
    (S : Fin n → Breakline d₀) (Δ : Fin n → ℝ) (B : Breakline d₀) : ℝ := by
  classical
  exact ∑ i : Fin n, if S i = B then Δ i else 0

theorem stdBreaklineKink_apply_eq {d₀ n : ℕ}
    {S : Fin n → Breakline d₀} (hS : Function.Injective S) (Δ : Fin n → ℝ) (i : Fin n) :
    stdBreaklineKink S Δ (S i) = Δ i := by
  classical
  simp only [stdBreaklineKink]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : S j ≠ S i := fun h ↦ hji (hS h)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

theorem stdBreaklineKink_eq_zero_of_forall_ne {d₀ n : ℕ}
    (S : Fin n → Breakline d₀) (Δ : Fin n → ℝ) {B : Breakline d₀}
    (hB : ∀ i : Fin n, S i ≠ B) :
    stdBreaklineKink S Δ B = 0 := by
  classical
  simp only [stdBreaklineKink]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [hB i]

/-- A shallow network response `\mathfrak{N}^{\mathbb{W}}` is affine iff all its effective kinks
vanish (line 463). -/
theorem isAffineFunc_response_iff_effectiveKink_eq_zero {d₀ d₁ : ℕ}
    (O : OrientationCone d₀) (W : ParamSpace d₀ d₁) :
    IsAffineFunc (response W) ↔ ∀ B : Breakline d₀, effectiveKink O W B = 0 := by
  classical
  obtain ⟨a, b, hdecomp⟩ := exists_affine_decomp_response O W
  refine ⟨fun haff B ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hne
    have hB_mem : B ∈ networkBreaklines O W := by
      by_contra hnot
      exact hne (effectiveKink_eq_zero_of_notMem O W hnot)
    let nz : Finset (Breakline d₀) :=
      (networkBreaklines O W).filter fun S ↦ effectiveKink O W S ≠ 0
    have hB_nz : B ∈ nz := Finset.mem_filter.mpr ⟨hB_mem, hne⟩
    have hn_pos : 0 < nz.card := Finset.card_pos.mpr ⟨B, hB_nz⟩
    let e : Fin nz.card ≃ {S // S ∈ nz} := nz.equivFin.symm
    let Svec : Fin nz.card → Breakline d₀ := fun i ↦ (e i).1
    let Δvec : Fin nz.card → ℝ := fun i ↦ effectiveKink O W (Svec i)
    have hRep : IsStdRep O (response W) Svec Δvec a b :=
      { pos_width := hn_pos
        normals_mem := fun i ↦ mem_unitSphere_of_mem_networkBreaklines O W
          (Finset.mem_filter.mp (e i).2).1
        injective_breaklines := fun i₁ i₂ hEq ↦ e.injective (Subtype.ext hEq)
        kinks_ne_zero := fun i ↦ (Finset.mem_filter.mp (e i).2).2
        eq_response := fun x ↦ by
          rw [hdecomp x, stdResponse_apply]
          congr 2
          rw [← Finset.sum_filter_add_sum_filter_not (networkBreaklines O W)
            (fun S ↦ effectiveKink O W S ≠ 0)]
          have hz : (∑ S ∈ (networkBreaklines O W).filter
              (fun S ↦ ¬ effectiveKink O W S ≠ 0),
              effectiveKink O W S * Real.relu (⟪S.1, x⟫_ℝ - S.2)) = 0 := by
            refine Finset.sum_eq_zero fun S hS ↦ ?_
            rw [not_not.mp (Finset.mem_filter.mp hS).2, zero_mul]
          rw [hz, add_zero, ← Finset.sum_coe_sort nz]
          exact (e.sum_comp fun u : {S // S ∈ nz} ↦
            effectiveKink O W u.1 * Real.relu (⟪u.1.1, x⟫_ℝ - u.1.2)).symm }
    exact not_isAffineFunc_of_isStdRep hRep haff
  · rw [isAffineFunc_iff]
    refine ⟨a, b, fun x ↦ ?_⟩
    rw [hdecomp x]
    have hz : (∑ B ∈ networkBreaklines O W,
        effectiveKink O W B * Real.relu (⟪B.1, x⟫_ℝ - B.2)) = 0 := by
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      rw [hk B, zero_mul]
    rw [hz, zero_add]

/-- Lemma 3.1(iii), Eq. `` (lines 401–408, 459–466): for a function `f` with
standard breakline representation `IsStdRep O f S Δ a b` and any shallow network
`\mathbb{W} \in \mathcal{W}^{d_0, d_1, 1}`, `\mathfrak{N}^{\mathbb{W}}` agrees with `f` up to an
affine function iff `effectiveKink O W B = stdBreaklineKink S Δ B` for every breakline `B`. -/
theorem agrees_up_to_affine_iff_effectiveKink {d₀ d₁ n : ℕ}
    (O : OrientationCone d₀) {f : InputSpace d₀ → ℝ}
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}
    (hRep : IsStdRep O f S Δ a b) (W : ParamSpace d₀ d₁) :
    IsAffineFunc (fun x ↦ response W x - f x) ↔
      ∀ B : Breakline d₀, effectiveKink O W B = stdBreaklineKink S Δ B := by
  classical
  obtain ⟨aW, bW, hW_decomp⟩ := exists_affine_decomp_response O W
  let allB : Finset (Breakline d₀) :=
    networkBreaklines O W ∪ Finset.univ.image S
  have hB_norm : ∀ B ∈ allB, B.1 ∈ O.unitSphere := by
    intro B hB
    rcases Finset.mem_union.mp hB with h1 | h2
    · exact mem_unitSphere_of_mem_networkBreaklines O W h1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h2
      exact hRep.normals_mem i
  have hdiff_formula : ∀ x : InputSpace d₀,
      response W x - f x =
        (∑ B ∈ allB,
          (effectiveKink O W B - stdBreaklineKink S Δ B) *
            Real.relu (⟪B.1, x⟫_ℝ - B.2)) +
        ⟪aW - a, x⟫_ℝ + (bW - b) := fun x ↦ by
    have h1 : (∑ B ∈ networkBreaklines O W,
        effectiveKink O W B * Real.relu (⟪B.1, x⟫_ℝ - B.2)) =
        ∑ B ∈ allB, effectiveKink O W B * Real.relu (⟪B.1, x⟫_ℝ - B.2) := by
      refine Finset.sum_subset Finset.subset_union_left fun B _ hnot ↦ ?_
      rw [effectiveKink_eq_zero_of_notMem O W hnot, zero_mul]
    have h2 : stdResponse (fun i ↦ (S i).1) (fun i ↦ (S i).2) Δ x =
        ∑ B ∈ allB, stdBreaklineKink S Δ B * Real.relu (⟪B.1, x⟫_ℝ - B.2) := by
      rw [stdResponse_apply]
      have hsub : Finset.univ.image S ⊆ allB := Finset.subset_union_right
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image fun i₁ _ i₂ _ hEq ↦ hRep.injective_breaklines hEq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [stdBreaklineKink_apply_eq hRep.injective_breaklines Δ i]
      · intro B _ hnot
        have hne : ∀ i : Fin n, S i ≠ B := fun i hEq ↦
          hnot (hEq ▸ Finset.mem_image_of_mem S (Finset.mem_univ i))
        rw [stdBreaklineKink_eq_zero_of_forall_ne S Δ hne, zero_mul]
    rw [hW_decomp x, hRep.eq_response x, h1, h2, inner_sub_left]
    have hsub_sum :
        (∑ B ∈ allB, effectiveKink O W B * Real.relu (⟪B.1, x⟫_ℝ - B.2)) -
          (∑ B ∈ allB, stdBreaklineKink S Δ B * Real.relu (⟪B.1, x⟫_ℝ - B.2)) =
        ∑ B ∈ allB,
          (effectiveKink O W B - stdBreaklineKink S Δ B) * Real.relu (⟪B.1, x⟫_ℝ - B.2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      ring
    linarith [hsub_sum]
  refine ⟨fun haff B ↦ ?_, fun hk ↦ ?_⟩
  · by_cases hB_all : B ∈ allB
    · by_contra hne
      let nz : Finset (Breakline d₀) :=
        allB.filter fun C ↦ effectiveKink O W C - stdBreaklineKink S Δ C ≠ 0
      have hB_nz : B ∈ nz := Finset.mem_filter.mpr ⟨hB_all, sub_ne_zero.mpr hne⟩
      have hn_pos : 0 < nz.card := Finset.card_pos.mpr ⟨B, hB_nz⟩
      let e : Fin nz.card ≃ {C // C ∈ nz} := nz.equivFin.symm
      let Svec : Fin nz.card → Breakline d₀ := fun k ↦ (e k).1
      let Δvec : Fin nz.card → ℝ := fun k ↦
        effectiveKink O W (Svec k) - stdBreaklineKink S Δ (Svec k)
      have hDiffRep : IsStdRep O (fun x ↦ response W x - f x) Svec Δvec (aW - a) (bW - b) :=
        { pos_width := hn_pos
          normals_mem := fun k ↦ hB_norm (Svec k) (Finset.mem_filter.mp (e k).2).1
          injective_breaklines := fun k₁ k₂ hEq ↦ e.injective (Subtype.ext hEq)
          kinks_ne_zero := fun k ↦ (Finset.mem_filter.mp (e k).2).2
          eq_response := fun x ↦ by
            rw [hdiff_formula x, stdResponse_apply]
            congr 2
            rw [← Finset.sum_filter_add_sum_filter_not allB
              (fun C ↦ effectiveKink O W C - stdBreaklineKink S Δ C ≠ 0)]
            have hz : (∑ C ∈ allB.filter
                (fun C ↦ ¬ (effectiveKink O W C - stdBreaklineKink S Δ C ≠ 0)),
                (effectiveKink O W C - stdBreaklineKink S Δ C) *
                  Real.relu (⟪C.1, x⟫_ℝ - C.2)) = 0 := by
              refine Finset.sum_eq_zero fun C hC ↦ ?_
              rw [not_not.mp (Finset.mem_filter.mp hC).2, zero_mul]
            rw [hz, add_zero, ← Finset.sum_coe_sort nz]
            exact (e.sum_comp fun u : {C // C ∈ nz} ↦
              (effectiveKink O W u.1 - stdBreaklineKink S Δ u.1) *
                Real.relu (⟪u.1.1, x⟫_ℝ - u.1.2)).symm }
      exact not_isAffineFunc_of_isStdRep hDiffRep haff
    · have hnotW : B ∉ networkBreaklines O W := fun h ↦ hB_all (Finset.mem_union_left _ h)
      have hnotS : ∀ i : Fin n, S i ≠ B := fun i hEq ↦
        hB_all (Finset.mem_union_right _ (hEq ▸ Finset.mem_image_of_mem S (Finset.mem_univ i)))
      rw [effectiveKink_eq_zero_of_notMem O W hnotW,
        stdBreaklineKink_eq_zero_of_forall_ne S Δ hnotS]
  · refine isAffineFunc_iff.mpr ⟨aW - a, bW - b, fun x ↦ ?_⟩
    rw [hdiff_formula x]
    have hz : (∑ B ∈ allB,
        (effectiveKink O W B - stdBreaklineKink S Δ B) * Real.relu (⟪B.1, x⟫_ℝ - B.2)) = 0 := by
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      rw [hk B, sub_self, zero_mul]
    rw [hz, zero_add]

/-- Corollary of Lemma 3.1(iii) (lines 409–410): any shallow network `\mathbb{W}` whose response
agrees with `f` (or even agrees with `f` up to an affine function) possesses for each breakline
`S_i` of `f` at least one hidden neuron (`w_j^1 \neq 0`, `w_j^2 \neq 0`) with breakline `S_i`. -/
theorem exists_neuron_with_breakline_of_agrees_up_to_affine {d₀ d₁ n : ℕ}
    (O : OrientationCone d₀) {f : InputSpace d₀ → ℝ}
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}
    (hRep : IsStdRep O f S Δ a b) (W : ParamSpace d₀ d₁)
    (haff : IsAffineFunc (fun x ↦ response W x - f x)) (i : Fin n) :
    ∃ j : Fin d₁, W.1 j ≠ 0 ∧ W.2.2.1 j ≠ 0 ∧ neuronBreakline O W j = S i := by
  have hk := (agrees_up_to_affine_iff_effectiveKink O hRep W).mp haff (S i)
  rw [stdBreaklineKink_apply_eq hRep.injective_breaklines Δ i] at hk
  have hne : effectiveKink O W (S i) ≠ 0 := by
    rw [hk]
    exact hRep.kinks_ne_zero i
  rw [effectiveKink_def] at hne
  obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hj_ne with hcond
  · refine ⟨j, hcond.1, ?_, hcond.2⟩
    intro hw2
    simp [neuronKink_apply, hw2] at hj_ne
  · exact False.elim (hj_ne rfl)

/-- In particular, any network `\mathbb{W}` with `response W = f` possesses for each breakline
`S_i` of `f` at least one active neuron with breakline `S_i`, so `n ≤ d₁` (lines 409–410). -/
theorem exists_neuron_with_breakline_of_response_eq {d₀ d₁ n : ℕ}
    (O : OrientationCone d₀) {f : InputSpace d₀ → ℝ}
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}
    (hRep : IsStdRep O f S Δ a b) (W : ParamSpace d₀ d₁)
    (hW : response W = f) (i : Fin n) :
    ∃ j : Fin d₁, W.1 j ≠ 0 ∧ W.2.2.1 j ≠ 0 ∧ neuronBreakline O W j = S i := by
  apply exists_neuron_with_breakline_of_agrees_up_to_affine O hRep W _ i
  have hzero : (fun x ↦ response W x - f x) = fun _ ↦ 0 := by
    ext x; rw [hW, sub_self]
  rw [hzero]
  exact isAffineFunc_const 0

theorem width_ge_numBreaklines_of_response_eq {d₀ d₁ n : ℕ}
    (O : OrientationCone d₀) {f : InputSpace d₀ → ℝ}
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}
    (hRep : IsStdRep O f S Δ a b) (W : ParamSpace d₀ d₁)
    (hW : response W = f) :
    n ≤ d₁ := by
  choose jFun hjFun using exists_neuron_with_breakline_of_response_eq O hRep W hW
  have hinj : Function.Injective jFun := by
    intro i₁ i₂ hEq
    have h1 := (hjFun i₁).2.2
    have h2 := (hjFun i₂).2.2
    rw [hEq] at h1
    exact hRep.injective_breaklines (h1.symm.trans h2)
  simpa using Fintype.card_le_of_injective jFun hinj

/-! ### Orientation sets `J`, `J(\mathfrak{n})`, `J(\mathfrak{n}, \mathfrak{n}')`, and indices -/

/-- Set `J = \{\sigma \in \{\pm 1\}^n : a_\sigma = 0\}` (line 471). -/
def zeroSlopeOrientations {d₀ n : ℕ}
    (nVec : Fin n → InputSpace d₀) (Δ : Fin n → ℝ) (a : InputSpace d₀) : Set (Fin n → ℝ) :=
  {σ | IsOrientationVec σ ∧ flippedSlope nVec Δ a σ = 0}

@[simp]
theorem mem_zeroSlopeOrientations_iff {d₀ n : ℕ}
    {nVec : Fin n → InputSpace d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {σ : Fin n → ℝ} :
    σ ∈ zeroSlopeOrientations nVec Δ a ↔
      IsOrientationVec σ ∧ flippedSlope nVec Δ a σ = 0 :=
  by rfl

/-- Set `J(\mathfrak{n}) = \{\sigma \in \{\pm 1\}^n : a_\sigma \in \mathbb{R} \mathfrak{n}\}`
(line 471). -/
def singleNormalOrientations {d₀ n : ℕ}
    (nVec : Fin n → InputSpace d₀) (Δ : Fin n → ℝ) (a : InputSpace d₀)
    (m : InputSpace d₀) : Set (Fin n → ℝ) :=
  {σ | IsOrientationVec σ ∧ flippedSlope nVec Δ a σ ∈ Submodule.span ℝ {m}}

@[simp]
theorem mem_singleNormalOrientations_iff {d₀ n : ℕ}
    {nVec : Fin n → InputSpace d₀} {Δ : Fin n → ℝ} {a m : InputSpace d₀} {σ : Fin n → ℝ} :
    σ ∈ singleNormalOrientations nVec Δ a m ↔
      IsOrientationVec σ ∧ flippedSlope nVec Δ a σ ∈ Submodule.span ℝ {m} :=
  by rfl

/-- Set `J(\mathfrak{n}, \mathfrak{n}') = \{\sigma \in \{\pm 1\}^n : a_\sigma \in \mathbb{R}
\mathfrak{n} + \mathbb{R} \mathfrak{n}'\}` (line 475). -/
def pairNormalOrientations {d₀ n : ℕ}
    (nVec : Fin n → InputSpace d₀) (Δ : Fin n → ℝ) (a : InputSpace d₀)
    (m m' : InputSpace d₀) : Set (Fin n → ℝ) :=
  {σ | IsOrientationVec σ ∧ flippedSlope nVec Δ a σ ∈ Submodule.span ℝ {m, m'}}

@[simp]
theorem mem_pairNormalOrientations_iff {d₀ n : ℕ}
    {nVec : Fin n → InputSpace d₀} {Δ : Fin n → ℝ} {a m m' : InputSpace d₀} {σ : Fin n → ℝ} :
    σ ∈ pairNormalOrientations nVec Δ a m m' ↔
      IsOrientationVec σ ∧ flippedSlope nVec Δ a σ ∈ Submodule.span ℝ {m, m'} :=
  by rfl

/-- Index set `\mathbb{I}(\mathfrak{n}) = \{j \in \{1, \dots, n\} :
\mathfrak{n}_j = \mathfrak{n}\}` (line 479). -/
def normalIndices {d₀ n : ℕ}
    (nVec : Fin n → InputSpace d₀) (m : InputSpace d₀) : Set (Fin n) :=
  {j | nVec j = m}

@[simp]
theorem mem_normalIndices_iff {d₀ n : ℕ}
    {nVec : Fin n → InputSpace d₀} {m : InputSpace d₀} {j : Fin n} :
    j ∈ normalIndices nVec m ↔ nVec j = m :=
  by rfl

/-- Flipping the `j`-th sign of an orientation tuple `\sigma` (`\sigma \mapsto (\sigma_1, \dots,
-\sigma_j, \dots, \sigma_n)`). -/
def flipSignAt {n : ℕ} (σ : Fin n → ℝ) (j : Fin n) : Fin n → ℝ :=
  Function.update σ j (-σ j)

@[simp]
theorem flipSignAt_self {n : ℕ} (σ : Fin n → ℝ) (j : Fin n) :
    flipSignAt (flipSignAt σ j) j = σ := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [flipSignAt]
  · simp [flipSignAt, hkj]

theorem isOrientationVec_flipSignAt {n : ℕ} {σ : Fin n → ℝ}
    (hσ : IsOrientationVec σ) (j : Fin n) :
    IsOrientationVec (flipSignAt σ j) := by
  intro k
  by_cases hkj : k = j
  · subst hkj
    simp only [flipSignAt, Function.update_self]
    rcases hσ k with h | h <;> simp [h]
  · simp only [flipSignAt, Function.update_of_ne hkj]
    exact hσ k

/-- Effect of flipping `\sigma_j` on `flippedSlope` (`a_{\sigma'}` vs. `a_\sigma`). -/
theorem flippedSlope_flipSignAt {d₀ n : ℕ}
    (nVec : Fin n → InputSpace d₀) (Δ : Fin n → ℝ) (a : InputSpace d₀)
    {σ : Fin n → ℝ} (hσ : IsOrientationVec σ) (j : Fin n) :
    flippedSlope nVec Δ a (flipSignAt σ j) =
      flippedSlope nVec Δ a σ + (σ j * Δ j) • nVec j := by
  classical
  simp only [flippedSlope_def]
  rw [add_assoc]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun k ↦ if flipSignAt σ j k = -1 then Δ k • nVec k else 0) (Finset.mem_univ j)]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k ↦ if σ k = -1 then Δ k • nVec k else 0) (Finset.mem_univ j)]
  have hrest :
      (∑ k ∈ Finset.univ.erase j,
        if flipSignAt σ j k = -1 then Δ k • nVec k else 0) =
      ∑ k ∈ Finset.univ.erase j,
        if σ k = -1 then Δ k • nVec k else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [flipSignAt, hkj]
  rw [hrest]
  have hj_term :
      (if flipSignAt σ j j = -1 then Δ j • nVec j else 0) =
      (if σ j = -1 then Δ j • nVec j else 0) + (σ j * Δ j) • nVec j := by
    have h1 : (1 : ℝ) ≠ -1 := by norm_num
    simp only [flipSignAt, Function.update_self]
    rcases hσ j with h | h <;> simp [h, h1]
  rw [hj_term]
  abel

/-- Sign-flip closure of `J(\mathfrak{n})` (line 481): if `\sigma \in J(\mathfrak{n})` and
`j \in \mathbb{I}(\mathfrak{n})`, then flipping `\sigma_j` remains in `J(\mathfrak{n})`. -/
theorem flipSignAt_mem_singleNormalOrientations {d₀ n : ℕ}
    {nVec : Fin n → InputSpace d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀}
    {m : InputSpace d₀} {σ : Fin n → ℝ}
    (hσ : σ ∈ singleNormalOrientations nVec Δ a m)
    {j : Fin n} (hj : j ∈ normalIndices nVec m) :
    flipSignAt σ j ∈ singleNormalOrientations nVec Δ a m := by
  refine ⟨isOrientationVec_flipSignAt hσ.1 j, ?_⟩
  rw [flippedSlope_flipSignAt nVec Δ a hσ.1 j, hj]
  exact Submodule.add_mem _ hσ.2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m))

/-- Consequently, if `J(\mathfrak{n})` is nonempty and `j \in \mathbb{I}(\mathfrak{n})`, there
exists `\sigma \in J(\mathfrak{n})` with `\sigma_j = 1` (line 481). -/
theorem exists_mem_singleNormalOrientations_eq_one {d₀ n : ℕ}
    {nVec : Fin n → InputSpace d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀}
    {m : InputSpace d₀} (hne : (singleNormalOrientations nVec Δ a m).Nonempty)
    {j : Fin n} (hj : j ∈ normalIndices nVec m) :
    ∃ σ ∈ singleNormalOrientations nVec Δ a m, σ j = 1 := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  rcases hσ₀.1 j with h1 | hm1
  · exact ⟨σ₀, hσ₀, h1⟩
  · refine ⟨flipSignAt σ₀ j, flipSignAt_mem_singleNormalOrientations hσ₀ hj, ?_⟩
    simp [flipSignAt, hm1]

/-- Sign-flip closure of `J(\mathfrak{n}, \mathfrak{n}')` (lines 481–482): flipping `\sigma_j` for
`j \in \mathbb{I}(\mathfrak{n})` or `j \in \mathbb{I}(\mathfrak{n}')` preserves membership in
`J(\mathfrak{n}, \mathfrak{n}')`. -/
theorem flipSignAt_mem_pairNormalOrientations_left {d₀ n : ℕ}
    {nVec : Fin n → InputSpace d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀}
    {m m' : InputSpace d₀} {σ : Fin n → ℝ}
    (hσ : σ ∈ pairNormalOrientations nVec Δ a m m')
    {j : Fin n} (hj : j ∈ normalIndices nVec m) :
    flipSignAt σ j ∈ pairNormalOrientations nVec Δ a m m' := by
  refine ⟨isOrientationVec_flipSignAt hσ.1 j, ?_⟩
  rw [flippedSlope_flipSignAt nVec Δ a hσ.1 j, hj]
  refine Submodule.add_mem _ hσ.2 (Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span (by simp)

theorem flipSignAt_mem_pairNormalOrientations_right {d₀ n : ℕ}
    {nVec : Fin n → InputSpace d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀}
    {m m' : InputSpace d₀} {σ : Fin n → ℝ}
    (hσ : σ ∈ pairNormalOrientations nVec Δ a m m')
    {j : Fin n} (hj : j ∈ normalIndices nVec m') :
    flipSignAt σ j ∈ pairNormalOrientations nVec Δ a m m' := by
  refine ⟨isOrientationVec_flipSignAt hσ.1 j, ?_⟩
  rw [flippedSlope_flipSignAt nVec Δ a hσ.1 j, hj]
  refine Submodule.add_mem _ hσ.2 (Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span (by simp)

end Papers.arxiv_2108_05643
