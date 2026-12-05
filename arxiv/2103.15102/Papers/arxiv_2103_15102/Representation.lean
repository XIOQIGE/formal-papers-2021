module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15102.MaxitiveBounds

/-!
# Representation of Weakly Maxitive Nonlinear Expectations

This module formalizes Section 4 of Michael Kupper and José Miguel Zapata, *Weakly maxitive
set functions and their possibility distributions* (`arXiv:2103.15102v3`). It proves the truncation
continuity lemma for the maxitive integral and the representation theorem identifying weakly
maxitive, monotone, translation-equivariant functionals on $\overline{LU}^\uparrow$ with the
maxitive integral of their induced concentration on
$\overline{L}^\uparrow \cap \overline{U}^\uparrow$.

## Main declarations

- Truncation continuity (`lem:upperextension`): `tendsto_maxitiveIntegral_min_nat`,
  `tendsto_maxitiveIntegral_max_neg_nat`, `maxitiveIntegral_eq_iSup_min_nat`,
  `maxitiveIntegral_eq_iInf_max_neg_nat`.
- Induced concentration and representation (`thm:maxitiveRep`, `eq:repRiskMeasure1`):
  `inducedConcentration`, `maxitiveIntegral_representation`.
- Determination on indicator functions (`rem:events`): `eq_of_eq_negInfIndicator`.

## Source correspondence

- Paper: `arXiv:2103.15102v3`, Section 4 (`main.tex`, lines 547–652).
- Lemma 4.1 (`\label{lem:upperextension}`, lines 551–554): `tendsto_maxitiveIntegral_min_nat`,
  `tendsto_maxitiveIntegral_max_neg_nat`, `maxitiveIntegral_eq_iSup_min_nat`,
  `maxitiveIntegral_eq_iInf_max_neg_nat`.
- Theorem 4.2 (`\label{thm:maxitiveRep}`, lines 583–595): `inducedConcentration`,
  `maxitiveIntegral_representation`.
- Remark 4.3 (`\label{rem:events}`, lines 649–652): `eq_of_eq_negInfIndicator`.

## Formalization Notes

None in Section 4.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2103_15102

section TruncationContinuity

variable {E : Type*} [TopologicalSpace E] [Preorder E]

private lemma isIncLsc_min_const {f : E → EReal} (hf : IsIncLsc f) (c : ℝ) :
    IsIncLsc (fun x ↦ min (f x) (c : EReal)) := by
  rw [isIncLsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ min_le_min (hf.1 hxy) le_rfl,
    hf.2.1.inf lowerSemicontinuous_const, fun x ↦ ?_⟩
  exact ne_of_lt (lt_of_le_of_lt inf_le_right (EReal.coe_lt_top c))

private lemma isIncUsc_min_const {f : E → EReal} (hf : IsIncUsc f) (c : ℝ) :
    IsIncUsc (fun x ↦ min (f x) (c : EReal)) := by
  rw [isIncUsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ min_le_min (hf.1 hxy) le_rfl,
    hf.2.1.inf upperSemicontinuous_const, fun x ↦ ?_⟩
  exact ne_of_lt (lt_of_le_of_lt inf_le_right (EReal.coe_lt_top c))

private lemma isIncLscOrUsc_min_const {f : E → EReal} (hf : IsIncLscOrUsc f) (c : ℝ) :
    IsIncLscOrUsc (fun x ↦ min (f x) (c : EReal)) := by
  rw [isIncLscOrUsc_iff] at hf
  exact hf.elim (fun hL ↦ (isIncLsc_min_const hL c).isIncLscOrUsc)
    (fun hU ↦ (isIncUsc_min_const hU c).isIncLscOrUsc)

private lemma isIncLsc_max_const {f : E → EReal} (hf : IsIncLsc f) (c : ℝ) :
    IsIncLsc (fun x ↦ max (f x) (c : EReal)) := by
  rw [isIncLsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ max_le_max (hf.1 hxy) le_rfl,
    hf.2.1.sup lowerSemicontinuous_const, fun x ↦ ?_⟩
  exact ne_of_lt (max_lt (lt_top_iff_ne_top.mpr (hf.2.2 x)) (EReal.coe_lt_top c))

private lemma isIncUsc_max_const {f : E → EReal} (hf : IsIncUsc f) (c : ℝ) :
    IsIncUsc (fun x ↦ max (f x) (c : EReal)) := by
  rw [isIncUsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ max_le_max (hf.1 hxy) le_rfl,
    hf.2.1.sup upperSemicontinuous_const, fun x ↦ ?_⟩
  exact ne_of_lt (max_lt (lt_top_iff_ne_top.mpr (hf.2.2 x)) (EReal.coe_lt_top c))

private lemma isIncLscOrUsc_max_const {f : E → EReal} (hf : IsIncLscOrUsc f) (c : ℝ) :
    IsIncLscOrUsc (fun x ↦ max (f x) (c : EReal)) := by
  rw [isIncLscOrUsc_iff] at hf
  exact hf.elim (fun hL ↦ (isIncLsc_max_const hL c).isIncLscOrUsc)
    (fun hU ↦ (isIncUsc_max_const hU c).isIncLscOrUsc)

private lemma maxitiveIntegral_min_coe (J : Concentration E) {f : E → EReal}
    (hf : IsIncLscOrUsc f) (N : ℝ) :
    maxitiveIntegral J (fun x ↦ min (f x) (N : EReal)) =
      ⨆ (c : ℝ) (_ : c < N), (c : EReal) + extendedConcentration J {x : E | (c : EReal) < f x} := by
  rw [maxitiveIntegral_eq_iSup_extendedConcentration_gt J (isIncLscOrUsc_min_const hf N)]
  apply le_antisymm
  · refine iSup_le fun c ↦ ?_
    by_cases hcN : c < N
    · have hset : {x : E | (c : EReal) < min (f x) (N : EReal)} =
          {x : E | (c : EReal) < f x} := by
        ext x
        simp [EReal.coe_lt_coe_iff.mpr hcN]
      rw [hset]
      exact le_iSup_of_le c (le_iSup (fun _ : c < N ↦
        (c : EReal) + extendedConcentration J {x : E | (c : EReal) < f x}) hcN)
    · have hNc : (N : EReal) ≤ (c : EReal) := EReal.coe_le_coe_iff.mpr (not_lt.mp hcN)
      have hset : {x : E | (c : EReal) < min (f x) (N : EReal)} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact inf_le_right.trans hNc
      rw [hset, extendedConcentration_eq_of_mem J isOpenOrClosedUpper_empty,
        J.apply_empty, EReal.add_bot]
      exact bot_le
  · refine iSup_le fun c ↦ iSup_le fun hcN ↦ le_iSup_of_le c ?_
    have hset : {x : E | (c : EReal) < min (f x) (N : EReal)} =
        {x : E | (c : EReal) < f x} := by
      ext x
      simp [EReal.coe_lt_coe_iff.mpr hcN]
    rw [hset]

private lemma maxitiveIntegral_max_neg_coe_le (J : Concentration E) {f : E → EReal}
    (hf : IsIncLscOrUsc f) (r : ℝ) :
    maxitiveIntegral J (fun x ↦ max (f x) (r : EReal)) ≤
      (r : EReal) ⊔ maxitiveIntegral J f := by
  rw [maxitiveIntegral_eq_iSup_extendedConcentration_gt J (isIncLscOrUsc_max_const hf r)]
  refine iSup_le fun c ↦ ?_
  by_cases hcr : c < r
  · have hset : {x : E | (c : EReal) < max (f x) (r : EReal)} = Set.univ := by
      ext x
      simp [EReal.coe_lt_coe_iff.mpr hcr]
    rw [hset, extendedConcentration_eq_of_mem J isOpenOrClosedUpper_univ, J.apply_univ, add_zero]
    exact le_sup_of_le_left (EReal.coe_le_coe_iff.mpr (le_of_lt hcr))
  · have hset : {x : E | (c : EReal) < max (f x) (r : EReal)} =
        {x : E | (c : EReal) < f x} := by
      ext x
      have hrc : (r : EReal) ≤ (c : EReal) := EReal.coe_le_coe_iff.mpr (not_lt.mp hcr)
      simp only [mem_ofPred_eq, lt_sup_iff]
      exact ⟨fun h ↦ h.elim id fun hr ↦ absurd hr (not_lt.mpr hrc), Or.inl⟩
    rw [hset, maxitiveIntegral_eq_iSup_extendedConcentration_gt J hf]
    exact le_sup_of_le_right (le_iSup (fun d : ℝ ↦
      (d : EReal) + extendedConcentration J {x : E | (d : EReal) < f x}) c)

/-- Lemma 4.1 (upward truncation, sequential supremum form):
for every $f \in LU^\uparrow$,
$\phi_J(f) = \sup_{N \in \mathbb{N}} \phi_J(f \wedge N)$. -/
theorem maxitiveIntegral_eq_iSup_min_nat (J : Concentration E) {f : E → EReal}
    (hf : IsIncLscOrUsc f) :
    maxitiveIntegral J f =
      ⨆ N : ℕ, maxitiveIntegral J (fun x ↦ min (f x) ((N : ℝ) : EReal)) := by
  apply le_antisymm
  · rw [maxitiveIntegral_eq_iSup_extendedConcentration_gt J hf]
    refine iSup_le fun c ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt c
    refine le_iSup_of_le N ?_
    rw [maxitiveIntegral_min_coe J hf (N : ℝ)]
    exact le_iSup_of_le c (le_iSup (fun _ : c < (N : ℝ) ↦
      (c : EReal) + extendedConcentration J {x : E | (c : EReal) < f x}) hN)
  · refine iSup_le fun N ↦ maxitiveIntegral_mono J
      (isIncLscOrUsc_min_const hf (N : ℝ)) hf fun _ ↦ min_le_left _ _

/-- Lemma 4.1 (upward truncation, limit form):
for every $f \in LU^\uparrow$, $\lim_{N \to \infty} \phi_J(f \wedge N) = \phi_J(f)$. -/
theorem tendsto_maxitiveIntegral_min_nat (J : Concentration E) {f : E → EReal}
    (hf : IsIncLscOrUsc f) :
    Tendsto (fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ min (f x) (N : EReal)))
      atTop (𝓝 (maxitiveIntegral J f)) := by
  have hmono : Monotone (fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ min (f x) (N : EReal))) := by
    intro m n hmn
    refine maxitiveIntegral_mono J (isIncLscOrUsc_min_const hf m) (isIncLscOrUsc_min_const hf n)
      fun x ↦ min_le_min_left _ ?_
    exact_mod_cast hmn
  have heq : (fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ min (f x) (N : EReal))) =
      fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ min (f x) ((N : ℝ) : EReal)) := by
    ext N
    simp only [EReal.coe_natCast]
  rw [maxitiveIntegral_eq_iSup_min_nat J hf, ← heq]
  exact tendsto_atTop_iSup hmono

/-- Lemma 4.1 (downward truncation, limit form):
for every $f \in LU^\uparrow$, $\lim_{N \to \infty} \phi_J(f \vee (-N)) = \phi_J(f)$. -/
theorem tendsto_maxitiveIntegral_max_neg_nat (J : Concentration E) {f : E → EReal}
    (hf : IsIncLscOrUsc f) :
    Tendsto (fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal)))
      atTop (𝓝 (maxitiveIntegral J f)) := by
  have hlower : (fun _ : ℕ ↦ maxitiveIntegral J f) ≤
      fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal)) := fun N ↦
    maxitiveIntegral_mono J hf (isIncLscOrUsc_max_const hf (-(N : ℝ))) fun _ ↦ le_max_left _ _
  have hupper : (fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal))) ≤
      fun N : ℕ ↦ ((-(N : ℝ) : ℝ) : EReal) ⊔ maxitiveIntegral J f := fun N ↦
    maxitiveIntegral_max_neg_coe_le J hf (-(N : ℝ))
  have hbot : Tendsto (fun N : ℕ ↦ ((-(N : ℝ) : ℝ) : EReal)) atTop (𝓝 ⊥) := by
    refine EReal.tendsto_coe_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hsup : Tendsto (fun N : ℕ ↦ ((-(N : ℝ) : ℝ) : EReal) ⊔ maxitiveIntegral J f)
      atTop (𝓝 (maxitiveIntegral J f)) := by
    have h := hbot.max (tendsto_const_nhds (x := maxitiveIntegral J f))
    simpa [bot_sup_eq] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup hlower hupper

/-- Lemma 4.1 (downward truncation, sequential infimum form):
for every $f \in LU^\uparrow$,
$\phi_J(f) = \inf_{N \in \mathbb{N}} \phi_J(f \vee (-N))$. -/
theorem maxitiveIntegral_eq_iInf_max_neg_nat (J : Concentration E) {f : E → EReal}
    (hf : IsIncLscOrUsc f) :
    maxitiveIntegral J f =
      ⨅ N : ℕ, maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal)) := by
  have hanti : Antitone
      (fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal))) := by
    intro m n hmn
    refine maxitiveIntegral_mono J (isIncLscOrUsc_max_const hf (-(n : ℝ)))
      (isIncLscOrUsc_max_const hf (-(m : ℝ))) fun x ↦ max_le_max_left _ ?_
    exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hmn))
  exact tendsto_nhds_unique (tendsto_maxitiveIntegral_max_neg_nat J hf) (tendsto_atTop_iInf hanti)

end TruncationContinuity

section RepresentationTheorem

variable {E : Type*} [TopologicalSpace E] [Preorder E]

private lemma isIncLscBddAbove_negInfIndicator {A : Set E} (hA : IsOpenUpper A) :
    IsIncLscBddAbove (negInfIndicator A) :=
  isIncLscBddAbove_iff.mpr ⟨hA.isIncLsc_negInfIndicator, 0, fun x ↦ by
    rw [EReal.coe_zero]
    exact negInfIndicator_le_zero A x⟩

private lemma isIncUscBddAbove_negInfIndicator {A : Set E} (hA : IsClosedUpper A) :
    IsIncUscBddAbove (negInfIndicator A) :=
  isIncUscBddAbove_iff.mpr ⟨hA.isIncUsc_negInfIndicator, 0, fun x ↦ by
    rw [EReal.coe_zero]
    exact negInfIndicator_le_zero A x⟩

private lemma isIncLscOrUscBddAbove_negInfIndicator {A : Set E} (hA : IsOpenOrClosedUpper A) :
    IsIncLscOrUscBddAbove (negInfIndicator A) := by
  rw [isOpenOrClosedUpper_iff] at hA
  rw [isIncLscOrUscBddAbove_iff]
  exact hA.elim (fun hO ↦ Or.inl (isIncLscBddAbove_negInfIndicator hO))
    (fun hC ↦ Or.inr (isIncUscBddAbove_negInfIndicator hC))

omit [TopologicalSpace E] [Preorder E] in
private lemma ereal_coe_lt_add_coe_iff' (d c : ℝ) (z : EReal) :
    (d : EReal) < z + (c : EReal) ↔ ((d - c : ℝ) : EReal) < z := by
  cases z with
  | bot => simp
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]
    exact ⟨fun _ ↦ EReal.coe_lt_top _, fun _ ↦ EReal.coe_lt_top _⟩
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ sub_lt_iff_lt_add.mpr h, fun h ↦ sub_lt_iff_lt_add.mp h⟩

omit [TopologicalSpace E] [Preorder E] in
private lemma ereal_coe_le_add_coe_iff' (d c : ℝ) (z : EReal) :
    (d : EReal) ≤ z + (c : EReal) ↔ ((d - c : ℝ) : EReal) ≤ z := by
  cases z with
  | bot =>
    rw [EReal.bot_add]
    exact ⟨fun h ↦ absurd h (not_le.mpr (EReal.bot_lt_coe _)),
      fun h ↦ absurd h (not_le.mpr (EReal.bot_lt_coe _))⟩
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ sub_le_iff_le_add.mpr h, fun h ↦ sub_le_iff_le_add.mp h⟩

omit [TopologicalSpace E] [Preorder E] in
private lemma ereal_add_coe_ne_top' {z : EReal} (hz : z ≠ ⊤) (c : ℝ) :
    z + (c : EReal) ≠ ⊤ := by
  cases z with
  | top => exact absurd rfl hz
  | bot => simp
  | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_top _

private lemma isIncLsc_add_const' {f : E → EReal} (hf : IsIncLsc f) (c : ℝ) :
    IsIncLsc (fun x ↦ f x + (c : EReal)) := by
  rw [isIncLsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ add_le_add_left (hf.1 hxy) _,
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_,
    fun x ↦ ereal_add_coe_ne_top' (hf.2.2 x) c⟩
  change IsOpen {x : E | y < f x + (c : EReal)}
  cases y with
  | bot =>
    have hset : {x : E | (⊥ : EReal) < f x + (c : EReal)} = {x : E | (⊥ : EReal) < f x} := by
      ext x; cases f x <;> simp
    rw [hset]
    exact hf.2.1.isOpen_preimage ⊥
  | top =>
    have hset : {x : E | (⊤ : EReal) < f x + (c : EReal)} = ∅ := by ext x; simp
    rw [hset]
    exact isOpen_empty
  | coe d =>
    have hset : {x : E | (d : EReal) < f x + (c : EReal)} =
        {x : E | ((d - c : ℝ) : EReal) < f x} := by
      ext x; exact ereal_coe_lt_add_coe_iff' d c (f x)
    rw [hset]
    exact hf.2.1.isOpen_preimage ((d - c : ℝ) : EReal)

private lemma isIncUsc_add_const' {f : E → EReal} (hf : IsIncUsc f) (c : ℝ) :
    IsIncUsc (fun x ↦ f x + (c : EReal)) := by
  rw [isIncUsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ add_le_add_left (hf.1 hxy) _,
    upperSemicontinuous_iff_isClosed_preimage.mpr fun y ↦ ?_,
    fun x ↦ ereal_add_coe_ne_top' (hf.2.2 x) c⟩
  change IsClosed {x : E | y ≤ f x + (c : EReal)}
  cases y with
  | bot =>
    have hset : {x : E | (⊥ : EReal) ≤ f x + (c : EReal)} = Set.univ := by ext x; simp
    rw [hset]
    exact isClosed_univ
  | top =>
    have hset : {x : E | (⊤ : EReal) ≤ f x + (c : EReal)} = ∅ := by
      ext x
      have hnt := ereal_add_coe_ne_top' (hf.2.2 x) c
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hnt (top_le_iff.mp h)
    rw [hset]
    exact isClosed_empty
  | coe d =>
    have hset : {x : E | (d : EReal) ≤ f x + (c : EReal)} =
        {x : E | ((d - c : ℝ) : EReal) ≤ f x} := by
      ext x; exact ereal_coe_le_add_coe_iff' d c (f x)
    rw [hset]
    exact hf.2.1.isClosed_preimage ((d - c : ℝ) : EReal)

private lemma isIncLscBddAbove_add_const {f : E → EReal} (hf : IsIncLscBddAbove f) (c : ℝ) :
    IsIncLscBddAbove (fun x ↦ f x + (c : EReal)) := by
  rcases isIncLscBddAbove_iff.mp hf with ⟨hL, M, hM⟩
  rw [isIncLscBddAbove_iff]
  refine ⟨isIncLsc_add_const' hL c, M + c, fun x ↦ ?_⟩
  calc f x + (c : EReal) ≤ (M : EReal) + (c : EReal) := add_le_add_left (hM x) _
    _ = ((M + c : ℝ) : EReal) := (EReal.coe_add M c).symm

private lemma isIncUscBddAbove_add_const {f : E → EReal} (hf : IsIncUscBddAbove f) (c : ℝ) :
    IsIncUscBddAbove (fun x ↦ f x + (c : EReal)) := by
  rcases isIncUscBddAbove_iff.mp hf with ⟨hU, M, hM⟩
  rw [isIncUscBddAbove_iff]
  refine ⟨isIncUsc_add_const' hU c, M + c, fun x ↦ ?_⟩
  calc f x + (c : EReal) ≤ (M : EReal) + (c : EReal) := add_le_add_left (hM x) _
    _ = ((M + c : ℝ) : EReal) := (EReal.coe_add M c).symm

omit [TopologicalSpace E] [Preorder E] in
private lemma negInfIndicator_empty_add_const (c : ℝ) :
    (fun x : E ↦ negInfIndicator (∅ : Set E) x + (c : EReal)) = negInfIndicator ∅ := by
  ext x
  simp

private lemma psi_negInfIndicator_empty (ψ : (E → EReal) → EReal)
    (h0 : ψ (fun _ ↦ 0) = 0)
    (hmono : ∀ ⦃f g : E → EReal⦄, IsIncLscOrUscBddAbove f → IsIncLscOrUscBddAbove g →
      f ≤ g → ψ f ≤ ψ g)
    (htrans : ∀ ⦃f : E → EReal⦄, IsIncLscOrUscBddAbove f → ∀ c : ℝ,
      ψ (fun x ↦ f x + (c : EReal)) = ψ f + (c : EReal)) :
    ψ (negInfIndicator (∅ : Set E)) = ⊥ := by
  have hle : ψ (negInfIndicator (∅ : Set E)) ≤ 0 := by
    rw [← h0]
    exact hmono (isIncLscOrUscBddAbove_negInfIndicator isOpenOrClosedUpper_empty)
      (isIncLscOrUscBddAbove_iff.mpr (Or.inl (isIncContBdd_const 0).isIncLscBddAbove))
      (negInfIndicator_le_zero ∅)
  cases hval : ψ (negInfIndicator (∅ : Set E)) with
  | bot => rfl
  | top =>
    rw [hval] at hle
    exact absurd hle (not_le.mpr (EReal.coe_lt_top 0))
  | coe r =>
    have htr := htrans (isIncLscOrUscBddAbove_negInfIndicator isOpenOrClosedUpper_empty) (-1)
    rw [negInfIndicator_empty_add_const, hval, ← EReal.coe_add] at htr
    have hlt : (r : EReal) = ((r + (-1) : ℝ) : EReal) := htr
    rw [EReal.coe_eq_coe_iff] at hlt
    linarith

/-- The induced concentration $J^\psi_A := \psi(-\infty 1_{A^c})$ from Theorem 4.2
(`\label{thm:maxitiveRep}`, `main.tex:549`). -/
noncomputable def inducedConcentration (ψ : (E → EReal) → EReal)
    (h0 : ψ (fun _ ↦ 0) = 0)
    (hmono : ∀ ⦃f g : E → EReal⦄, IsIncLscOrUscBddAbove f → IsIncLscOrUscBddAbove g →
      f ≤ g → ψ f ≤ ψ g)
    (htrans : ∀ ⦃f : E → EReal⦄, IsIncLscOrUscBddAbove f → ∀ c : ℝ,
      ψ (fun x ↦ f x + (c : EReal)) = ψ f + (c : EReal)) : Concentration E where
  toFun A := ψ (negInfIndicator A)
  map_empty := psi_negInfIndicator_empty ψ h0 hmono htrans
  map_univ := by
    have huniv : negInfIndicator (Set.univ : Set E) = fun _ ↦ 0 := by
      ext x; simp
    rw [huniv, h0]
  le_zero A hA := by
    rw [← h0]
    exact hmono (isIncLscOrUscBddAbove_negInfIndicator hA)
      (isIncLscOrUscBddAbove_iff.mpr (Or.inl (isIncContBdd_const 0).isIncLscBddAbove))
      (negInfIndicator_le_zero A)
  mono A B hA hB hAB := by
    refine hmono (isIncLscOrUscBddAbove_negInfIndicator hA)
      (isIncLscOrUscBddAbove_negInfIndicator hB) fun x ↦ ?_
    by_cases hxA : x ∈ A
    · simp [hxA, hAB hxA]
    · simp [hxA]

@[simp]
theorem inducedConcentration_apply (ψ : (E → EReal) → EReal) (h0 : ψ (fun _ ↦ 0) = 0)
    (hmono : ∀ ⦃f g : E → EReal⦄, IsIncLscOrUscBddAbove f → IsIncLscOrUscBddAbove g →
      f ≤ g → ψ f ≤ ψ g)
    (htrans : ∀ ⦃f : E → EReal⦄, IsIncLscOrUscBddAbove f → ∀ c : ℝ,
      ψ (fun x ↦ f x + (c : EReal)) = ψ f + (c : EReal)) (A : Set E) :
    inducedConcentration ψ h0 hmono htrans A = ψ (negInfIndicator A) := by
  unfold inducedConcentration; rfl

private lemma iSup_fin_isIncLscBddAbove {n : ℕ} (hn : 0 < n) (g : Fin n → E → EReal)
    (hg : ∀ i, IsIncLscBddAbove (g i)) :
    IsIncLscBddAbove (fun x ↦ ⨆ i : Fin n, g i x) := by
  rw [isIncLscBddAbove_iff]
  have hL : ∀ i, IsIncLsc (g i) := fun i ↦ (hg i).isIncLsc
  have hmono : Monotone (fun x ↦ ⨆ i : Fin n, g i x) := fun _ _ hxy ↦
    iSup_mono fun i ↦ (isIncLsc_iff.mp (hL i)).1 hxy
  have hlsc : LowerSemicontinuous (fun x ↦ ⨆ i : Fin n, g i x) :=
    lowerSemicontinuous_iSup fun i ↦ (isIncLsc_iff.mp (hL i)).2.1
  choose M hM using fun i ↦ (isIncLscBddAbove_iff.mp (hg i)).2
  let i0 : Fin n := ⟨0, hn⟩
  rcases Finset.exists_max_image Finset.univ M ⟨i0, Finset.mem_univ i0⟩ with ⟨im, _, him⟩
  have hbdd : ∀ x, (⨆ i : Fin n, g i x) ≤ (M im : EReal) := fun x ↦
    iSup_le fun i ↦ (hM i x).trans (EReal.coe_le_coe_iff.mpr (him i (Finset.mem_univ i)))
  have hnt : ∀ x, (⨆ i : Fin n, g i x) ≠ ⊤ := fun x ↦
    ne_of_lt (lt_of_le_of_lt (hbdd x) (EReal.coe_lt_top (M im)))
  exact ⟨isIncLsc_iff.mpr ⟨hmono, hlsc, hnt⟩, M im, hbdd⟩

omit [Preorder E] in
private lemma upperSemicontinuous_fin_iSup {n : ℕ} (hn : 0 < n) (g : Fin n → E → EReal)
    (hg : ∀ i, UpperSemicontinuous (g i)) :
    UpperSemicontinuous (fun x ↦ ⨆ i : Fin n, g i x) := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hset : (fun x ↦ ⨆ i : Fin n, g i x) ⁻¹' Iio y = ⋂ i : Fin n, (g i) ⁻¹' Iio y := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_iInter]
    constructor
    · intro h i
      exact lt_of_le_of_lt (le_iSup (fun j ↦ g j x) i) h
    · intro h
      rcases Finset.exists_max_image Finset.univ (fun i : Fin n ↦ g i x) hne with
        ⟨im, _, him⟩
      have hsup : (⨆ i : Fin n, g i x) ≤ g im x := iSup_le fun i ↦ him i (Finset.mem_univ i)
      exact lt_of_le_of_lt hsup (h im)
  rw [hset]
  exact isOpen_iInter_of_finite fun i ↦ (hg i).isOpen_preimage y

private lemma iSup_fin_isIncUscBddAbove {n : ℕ} (hn : 0 < n) (g : Fin n → E → EReal)
    (hg : ∀ i, IsIncUscBddAbove (g i)) :
    IsIncUscBddAbove (fun x ↦ ⨆ i : Fin n, g i x) := by
  rw [isIncUscBddAbove_iff]
  have hU : ∀ i, IsIncUsc (g i) := fun i ↦ (hg i).isIncUsc
  have hmono : Monotone (fun x ↦ ⨆ i : Fin n, g i x) := fun _ _ hxy ↦
    iSup_mono fun i ↦ (isIncUsc_iff.mp (hU i)).1 hxy
  have husc : UpperSemicontinuous (fun x ↦ ⨆ i : Fin n, g i x) :=
    upperSemicontinuous_fin_iSup hn g fun i ↦ (isIncUsc_iff.mp (hU i)).2.1
  choose M hM using fun i ↦ (isIncUscBddAbove_iff.mp (hg i)).2
  let i0 : Fin n := ⟨0, hn⟩
  rcases Finset.exists_max_image Finset.univ M ⟨i0, Finset.mem_univ i0⟩ with ⟨im, _, him⟩
  have hbdd : ∀ x, (⨆ i : Fin n, g i x) ≤ (M im : EReal) := fun x ↦
    iSup_le fun i ↦ (hM i x).trans (EReal.coe_le_coe_iff.mpr (him i (Finset.mem_univ i)))
  have hnt : ∀ x, (⨆ i : Fin n, g i x) ≠ ⊤ := fun x ↦
    ne_of_lt (lt_of_le_of_lt (hbdd x) (EReal.coe_lt_top (M im)))
  exact ⟨isIncUsc_iff.mpr ⟨hmono, husc, hnt⟩, M im, hbdd⟩

private lemma maxitiveIntegral_fin_iSup_openUpper (J : Concentration E)
    {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) (A : Fin N → Set E)
    (hA : ∀ j, IsOpenUpper (A j)) (hmonoA : ∀ ⦃i j : Fin N⦄, i ≤ j → A j ⊆ A i) :
    maxitiveIntegral J (fun x ↦ ⨆ j : Fin N, negInfIndicator (A j) x + (a j : EReal)) =
      ⨆ j : Fin N, ((a j : EReal) + J (A j)) := by
  have hL : ∀ j, IsIncLscBddAbove (fun x ↦ negInfIndicator (A j) x + (a j : EReal)) :=
    fun j ↦ isIncLscBddAbove_add_const (isIncLscBddAbove_negInfIndicator (hA j)) (a j)
  have hsup : IsIncLsc (fun x ↦ ⨆ j : Fin N, negInfIndicator (A j) x + (a j : EReal)) :=
    (iSup_fin_isIncLscBddAbove hN _ hL).isIncLsc
  apply le_antisymm
  · rw [maxitiveIntegral_of_isIncLsc J hsup]
    refine iSup_le fun c ↦ ?_
    by_cases hc : ∀ j : Fin N, a j ≤ c
    · have hset : {x : E | (c : EReal) < ⨆ j : Fin N, negInfIndicator (A j) x + (a j : EReal)} =
          ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        refine iSup_le fun j ↦ ?_
        calc negInfIndicator (A j) x + (a j : EReal) ≤ 0 + (a j : EReal) :=
              add_le_add_left (negInfIndicator_le_zero (A j) x) _
          _ = (a j : EReal) := zero_add _
          _ ≤ (c : EReal) := EReal.coe_le_coe_iff.mpr (hc j)
      rw [hset, J.apply_empty, EReal.add_bot]
      exact bot_le
    · push Not at hc
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ c < a j)
      have hSne : S.Nonempty := by
        rcases hc with ⟨j0, hj0⟩
        exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩⟩
      let jmin := S.min' hSne
      have hjmin_mem : jmin ∈ S := Finset.min'_mem S hSne
      have hjmin_ca : c < a jmin := (Finset.mem_filter.mp hjmin_mem).2
      have hset : {x : E | (c : EReal) < ⨆ j : Fin N, negInfIndicator (A j) x + (a j : EReal)} =
          A jmin := by
        ext x
        simp only [mem_ofPred_eq]
        constructor
        · intro hx
          rcases Finset.exists_max_image Finset.univ
            (fun j : Fin N ↦ negInfIndicator (A j) x + (a j : EReal)) hne with ⟨jm, _, hjm⟩
          have hle : (⨆ j : Fin N, negInfIndicator (A j) x + (a j : EReal)) ≤
              negInfIndicator (A jm) x + (a jm : EReal) :=
            iSup_le fun j ↦ hjm j (Finset.mem_univ j)
          have hlt := lt_of_lt_of_le hx hle
          by_cases hxm : x ∈ A jm
          · rw [negInfIndicator_of_mem hxm, zero_add, EReal.coe_lt_coe_iff] at hlt
            have hjmS : jm ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ jm, hlt⟩
            exact hmonoA (Finset.min'_le S jm hjmS) hxm
          · rw [negInfIndicator_of_notMem hxm, EReal.bot_add] at hlt
            exact absurd hlt (not_lt.mpr bot_le)
        · intro hx
          have hlt : (c : EReal) < negInfIndicator (A jmin) x + (a jmin : EReal) := by
            rw [negInfIndicator_of_mem hx, zero_add, EReal.coe_lt_coe_iff]
            exact hjmin_ca
          exact lt_of_lt_of_le hlt (le_iSup (fun k : Fin N ↦
            negInfIndicator (A k) x + (a k : EReal)) jmin)
      rw [hset]
      calc (c : EReal) + J (A jmin)
          ≤ (a jmin : EReal) + J (A jmin) :=
            add_le_add_left (EReal.coe_le_coe_iff.mpr (le_of_lt hjmin_ca)) _
        _ ≤ ⨆ j : Fin N, ((a j : EReal) + J (A j)) :=
            le_iSup (fun j : Fin N ↦ (a j : EReal) + J (A j)) jmin
  · refine iSup_le fun j ↦ ?_
    have hJ : J (A j) = maxitiveIntegral J (negInfIndicator (A j)) :=
      concentration_eq_maxitiveIntegral_negInfIndicator J (hA j).isOpenOrClosedUpper
    rw [hJ, add_comm, ← maxitiveIntegral_add_const J
      (hA j).isIncLsc_negInfIndicator.isIncLscOrUsc (a j)]
    exact maxitiveIntegral_mono J
      (isIncLsc_add_const' (hA j).isIncLsc_negInfIndicator (a j)).isIncLscOrUsc
      hsup.isIncLscOrUsc fun x ↦ le_iSup (fun k : Fin N ↦
        negInfIndicator (A k) x + (a k : EReal)) j

private lemma ereal_eq_of_forall_pos_add_le {x y : EReal}
    (h1 : ∀ ε : ℝ, 0 < ε → x ≤ y + (ε : EReal))
    (h2 : ∀ ε : ℝ, 0 < ε → y ≤ x + (ε : EReal)) : x = y := by
  apply le_antisymm
  · cases y with
    | top => exact le_top
    | bot =>
      have h := h1 1 zero_lt_one
      rw [EReal.bot_add] at h
      exact h
    | coe r =>
      cases x with
      | bot => exact bot_le
      | top =>
        have h := h1 1 zero_lt_one
        rw [← EReal.coe_add, top_le_iff] at h
        exact absurd h (EReal.coe_ne_top _)
      | coe s =>
        rw [EReal.coe_le_coe_iff]
        by_contra hlt
        push Not at hlt
        have h := h1 ((s - r) / 2) (by linarith)
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
        linarith
  · cases x with
    | top => exact le_top
    | bot =>
      have h := h2 1 zero_lt_one
      rw [EReal.bot_add] at h
      exact h
    | coe r =>
      cases y with
      | bot => exact bot_le
      | top =>
        have h := h2 1 zero_lt_one
        rw [← EReal.coe_add, top_le_iff] at h
        exact absurd h (EReal.coe_ne_top _)
      | coe s =>
        rw [EReal.coe_le_coe_iff]
        by_contra hlt
        push Not at hlt
        have h := h2 ((s - r) / 2) (by linarith)
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
        linarith

omit [TopologicalSpace E] [Preorder E] in
private lemma grid_approx_bounds {a b : ℝ} (hba : 0 < b - a) {f : E → ℝ}
    (hf : ∀ x, a < f x ∧ f x < b) {N : ℕ} (hN : 0 < N) :
    let grid : Fin N → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / (N : ℝ))
    let O : Fin N → Set E := fun j ↦ {x : E | (grid j : EReal) < (f x : EReal)}
    let C : Fin N → Set E := fun j ↦ {x : E | (grid j : EReal) ≤ (f x : EReal)}
    let l : E → EReal := fun x ↦ ⨆ j : Fin N, negInfIndicator (O j) x + (grid j : EReal)
    let u : E → EReal := fun x ↦ ⨆ j : Fin N, negInfIndicator (C j) x + (grid j : EReal)
    (∀ x, (f x : EReal) + (-((b - a) / (N : ℝ) : ℝ) : EReal) ≤ l x) ∧
      l ≤ u ∧ (∀ x, u x ≤ (f x : EReal)) ∧
      (∀ x, u x ≤ l x + (((b - a) / (N : ℝ) : ℝ) : EReal)) := by
  intro grid O C l u
  let δ : ℝ := (b - a) / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := div_pos hba hNpos
  have hgrid_lt_f : ∀ x, ∃ j : Fin N, grid j < f x := fun x ↦
    ⟨⟨0, hN⟩, by simp only [grid, Nat.cast_zero, zero_mul, add_zero]; exact (hf x).1⟩
  have hf_sub_lt_l : ∀ x, (f x : EReal) + ((-δ : ℝ) : EReal) ≤ l x := by
    intro x
    let jset : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ grid j < f x)
    have hne : jset.Nonempty := by
      rcases hgrid_lt_f x with ⟨j0, hj0⟩
      exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩⟩
    let jmax := jset.max' hne
    have hjmax_lt : grid jmax < f x := (Finset.mem_filter.mp (Finset.max'_mem jset hne)).2
    have hfx_le : f x ≤ grid jmax + δ := by
      by_cases hlast : (jmax : ℕ) + 1 = N
      · have hgrid_last : grid jmax + δ = b := by
          simp only [grid, δ]
          have hj1 : ((jmax : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hlast
          calc a + ((jmax : ℕ) : ℝ) * ((b - a) / (N : ℝ)) + (b - a) / (N : ℝ)
              = a + (((jmax : ℕ) : ℝ) + 1) * ((b - a) / (N : ℝ)) := by ring
            _ = a + (N : ℝ) * ((b - a) / (N : ℝ)) := by rw [hj1]
            _ = b := by field_simp; ring
        rw [hgrid_last]
        exact le_of_lt (hf x).2
      · have hltN : (jmax : ℕ) + 1 < N := lt_of_le_of_ne (Nat.succ_le_of_lt jmax.isLt) hlast
        let jnext : Fin N := ⟨(jmax : ℕ) + 1, hltN⟩
        have hnot : ¬ grid jnext < f x := by
          intro hjn
          have hmem : jnext ∈ jset := Finset.mem_filter.mpr ⟨Finset.mem_univ jnext, hjn⟩
          have hle := Finset.le_max' jset jnext hmem
          have hlt' : (jmax : ℕ) < (jnext : ℕ) := Nat.lt_succ_self (jmax : ℕ)
          exact absurd (Fin.val_le_of_le hle) (not_le.mpr hlt')
        have hstep : grid jnext = grid jmax + δ := by
          simp only [grid, δ, jnext]
          push_cast
          ring
        linarith [not_lt.mp hnot]
    have hxO : x ∈ O jmax := by
      simp only [O, mem_ofPred_eq, EReal.coe_lt_coe_iff]
      exact hjmax_lt
    calc (f x : EReal) + ((-δ : ℝ) : EReal)
        = ((f x - δ : ℝ) : EReal) := by rw [← EReal.coe_add, sub_eq_add_neg]
      _ ≤ (grid jmax : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
      _ = negInfIndicator (O jmax) x + (grid jmax : EReal) := by
          rw [negInfIndicator_of_mem hxO, zero_add]
      _ ≤ l x := le_iSup (fun j : Fin N ↦ negInfIndicator (O j) x + (grid j : EReal)) jmax
  have hl_le_u : l ≤ u := fun x ↦ by
    refine iSup_mono fun j ↦ add_le_add_left ?_ _
    by_cases hxO : x ∈ O j
    · have hxO' : (grid j : EReal) < (f x : EReal) := hxO
      have hxC : x ∈ C j := le_of_lt hxO'
      simp [hxO, hxC]
    · simp [hxO]
  have hu_le_f : ∀ x, u x ≤ (f x : EReal) := fun x ↦ by
    refine iSup_le fun j ↦ ?_
    by_cases hxC : x ∈ C j
    · have hle : (grid j : EReal) ≤ (f x : EReal) := hxC
      rw [negInfIndicator_of_mem hxC, zero_add]
      exact hle
    · rw [negInfIndicator_of_notMem hxC, EReal.bot_add]
      exact bot_le
  have hu_le_l_add : ∀ x, u x ≤ l x + (δ : EReal) := fun x ↦ by
    calc u x ≤ (f x : EReal) := hu_le_f x
      _ = ((f x : EReal) + ((-δ : ℝ) : EReal)) + (δ : EReal) := by
          rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
      _ ≤ l x + (δ : EReal) := add_le_add_left (hf_sub_lt_l x) _
  exact ⟨hf_sub_lt_l, hl_le_u, hu_le_f, hu_le_l_add⟩

private lemma maxitiveIntegral_representation_contBdd (ψ : (E → EReal) → EReal)
    (h0 : ψ (fun _ ↦ 0) = 0)
    (hmono : ∀ ⦃f g : E → EReal⦄, IsIncLscOrUscBddAbove f → IsIncLscOrUscBddAbove g →
      f ≤ g → ψ f ≤ ψ g)
    (htrans : ∀ ⦃f : E → EReal⦄, IsIncLscOrUscBddAbove f → ∀ c : ℝ,
      ψ (fun x ↦ f x + (c : EReal)) = ψ f + (c : EReal))
    (hwm : IsWeaklyMaxitiveBddFunctional ψ)
    {f : E → ℝ} (hf : IsIncContBdd f) :
    ψ (fun x ↦ (f x : EReal)) =
      maxitiveIntegral (inducedConcentration ψ h0 hmono htrans) (fun x ↦ (f x : EReal)) := by
  let J := inducedConcentration ψ h0 hmono htrans
  rcases isIncContBdd_iff.mp hf with ⟨hf_mono, hf_cont, a0, b0, hab0⟩
  by_cases hE : IsEmpty E
  · have heq : (fun x : E ↦ (f x : EReal)) = fun _ ↦ 0 := funext hE.elim
    rw [heq, h0, ← EReal.coe_zero, maxitiveIntegral_const]
  rw [not_isEmpty_iff] at hE
  obtain ⟨x0⟩ := hE
  let a := a0 - 1
  let b := b0 + 1
  have hab : ∀ x, a < f x ∧ f x < b := fun x ↦ ⟨by linarith [(hab0 x).1], by linarith [(hab0 x).2]⟩
  have hba_pos : 0 < b - a := by linarith [(hab x0).1, (hab x0).2]
  have hfL : IsIncLscBddAbove (fun x ↦ (f x : EReal)) := hf.isIncLscBddAbove
  have hfU : IsIncUscBddAbove (fun x ↦ (f x : EReal)) := hf.isIncUscBddAbove
  have hf_ereal : IsIncLscOrUsc (fun x ↦ (f x : EReal)) := hfL.isIncLsc.isIncLscOrUsc
  have hfLU : IsIncLscOrUscBddAbove (fun x ↦ (f x : EReal)) :=
    isIncLscOrUscBddAbove_iff.mpr (Or.inl hfL)
  have hcont_ereal : IsIncLsc (fun x ↦ (f x : EReal)) := hfL.isIncLsc
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 0 < N ∧
        ψ (fun x ↦ (f x : EReal)) ≤ maxitiveIntegral J (fun x ↦ (f x : EReal)) + (ε : EReal) ∧
        maxitiveIntegral J (fun x ↦ (f x : EReal)) ≤ ψ (fun x ↦ (f x : EReal)) + (ε : EReal) := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by linarith : 0 < 3 * (b - a)))
    let N1 := N + 1
    have hN1 : 0 < N1 := Nat.succ_pos N
    let δ : ℝ := (b - a) / (N1 : ℝ)
    have h3δ : 3 * δ ≤ ε := by
      have hdiv : 1 / ((N : ℝ) + 1) < ε / (3 * (b - a)) := hN
      have h1 : (N1 : ℝ) = (N : ℝ) + 1 := by exact_mod_cast Nat.cast_succ N
      rw [← h1] at hdiv
      have hpos1 : (0 : ℝ) < N1 := Nat.cast_pos.mpr hN1
      have hlt : 3 * δ < ε := by
        calc 3 * δ = (3 * (b - a)) * (1 / (N1 : ℝ)) := by simp [δ]; ring
          _ < (3 * (b - a)) * (ε / (3 * (b - a))) := mul_lt_mul_of_pos_left hdiv (by linarith)
          _ = ε := by field_simp
      exact le_of_lt hlt
    let grid : Fin N1 → ℝ := fun j ↦ a + (j : ℝ) * δ
    let O : Fin N1 → Set E := fun j ↦ {x : E | (grid j : EReal) < (f x : EReal)}
    let C : Fin N1 → Set E := fun j ↦ {x : E | (grid j : EReal) ≤ (f x : EReal)}
    let gL : Fin N1 → E → EReal := fun j x ↦ negInfIndicator (O j) x + (grid j : EReal)
    let gU : Fin N1 → E → EReal := fun j x ↦ negInfIndicator (C j) x + (grid j : EReal)
    let l : E → EReal := fun x ↦ ⨆ j : Fin N1, gL j x
    let u : E → EReal := fun x ↦ ⨆ j : Fin N1, gU j x
    have hO : ∀ j, IsOpenUpper (O j) := fun j ↦ hcont_ereal.isOpenUpper_gt (grid j)
    have hC : ∀ j, IsClosedUpper (C j) := fun j ↦ hfU.isIncUsc.isClosedUpper_ge (grid j)
    have hmonoO : ∀ ⦃i j : Fin N1⦄, i ≤ j → O j ⊆ O i := fun i j hij x hx ↦ by
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast Fin.val_le_of_le hij
      have hδ0 : 0 ≤ δ := div_nonneg (le_of_lt hba_pos) (Nat.cast_nonneg N1)
      have hgr : (grid i : EReal) ≤ (grid j : EReal) :=
        EReal.coe_le_coe_iff.mpr (by dsimp [grid]; nlinarith)
      exact lt_of_le_of_lt hgr hx
    have hgL : ∀ j, IsIncLscBddAbove (gL j) := fun j ↦
      isIncLscBddAbove_add_const (isIncLscBddAbove_negInfIndicator (hO j)) (grid j)
    have hgU : ∀ j, IsIncUscBddAbove (gU j) := fun j ↦
      isIncUscBddAbove_add_const (isIncUscBddAbove_negInfIndicator (hC j)) (grid j)
    have hlL : IsIncLscBddAbove l := iSup_fin_isIncLscBddAbove hN1 gL hgL
    have huU : IsIncUscBddAbove u := iSup_fin_isIncUscBddAbove hN1 gU hgU
    have hlLU : IsIncLscOrUscBddAbove l := isIncLscOrUscBddAbove_iff.mpr (Or.inl hlL)
    have huLU : IsIncLscOrUscBddAbove u := isIncLscOrUscBddAbove_iff.mpr (Or.inr huU)
    obtain ⟨hf_l, hl_u, hu_f, hu_l⟩ := grid_approx_bounds hba_pos hab hN1
    have hphi_l : maxitiveIntegral J l = ⨆ j : Fin N1, ((grid j : EReal) + J (O j)) :=
      maxitiveIntegral_fin_iSup_openUpper J hN1 grid O hO hmonoO
    have hphi_l_le_psi_l : maxitiveIntegral J l ≤ ψ l := by
      rw [hphi_l]
      refine iSup_le fun j ↦ ?_
      have hJ : (grid j : EReal) + J (O j) = ψ (gL j) := by
        have htr :=
          htrans (isIncLscOrUscBddAbove_negInfIndicator (hO j).isOpenOrClosedUpper) (grid j)
        rw [add_comm]
        exact htr.symm
      rw [hJ]
      exact hmono (isIncLscOrUscBddAbove_iff.mpr (Or.inl (hgL j))) hlLU
        (fun x ↦ le_iSup (fun k : Fin N1 ↦ gL k x) j)
    have hpsi_u_le : ψ u ≤ maxitiveIntegral J l + (δ : EReal) := by
      let gL_shift : Fin N1 → E → EReal := fun j x ↦ gL j x + (δ : EReal)
      have hgL_shift : ∀ j, IsIncLscBddAbove (gL_shift j) :=
        fun j ↦ isIncLscBddAbove_add_const (hgL j) δ
      have hu_le_shift : ∀ x, u x ≤ ⨆ j : Fin N1, gL_shift j x := fun x ↦ by
        refine (hu_l x).trans ?_
        have hne : (Finset.univ : Finset (Fin N1)).Nonempty := ⟨⟨0, hN1⟩, Finset.mem_univ _⟩
        rcases Finset.exists_max_image Finset.univ (fun j : Fin N1 ↦ gL j x) hne with ⟨jm, _, hjm⟩
        have hsup : l x ≤ gL jm x := iSup_le fun j ↦ hjm j (Finset.mem_univ j)
        exact (add_le_add_left hsup _).trans (le_iSup (fun k : Fin N1 ↦ gL_shift k x) jm)
      have hwm_u :=
        (isWeaklyMaxitiveBddFunctional_iff.mp hwm) N1 u gL_shift huU hgL_shift hu_le_shift
      have hsup_eq : (⨆ j : Fin N1, ψ (gL_shift j)) = maxitiveIntegral J l + (δ : EReal) := by
        have heq_j : ∀ j : Fin N1, ψ (gL_shift j) = ((grid j : EReal) + J (O j)) + (δ : EReal) := by
          intro j
          have h1 := htrans (isIncLscOrUscBddAbove_iff.mpr (Or.inl (hgL j))) δ
          have h2 :=
            htrans (isIncLscOrUscBddAbove_negInfIndicator (hO j).isOpenOrClosedUpper) (grid j)
          have hJ_eq : J (O j) = ψ (negInfIndicator (O j)) := rfl
          calc ψ (gL_shift j) = ψ (gL j) + (δ : EReal) := h1
            _ = (ψ (negInfIndicator (O j)) + (grid j : EReal)) + (δ : EReal) := by rw [← h2]
            _ = ((grid j : EReal) + J (O j)) + (δ : EReal) := by
                rw [hJ_eq, add_comm (ψ (negInfIndicator (O j))) (grid j : EReal)]
        rw [iSup_congr heq_j, hphi_l]
        apply le_antisymm
        · exact iSup_le fun j ↦ add_le_add_left
            (le_iSup (fun k : Fin N1 ↦ (grid k : EReal) + J (O k)) j) _
        · have hne : (Finset.univ : Finset (Fin N1)).Nonempty := ⟨⟨0, hN1⟩, Finset.mem_univ _⟩
          rcases Finset.exists_max_image Finset.univ
            (fun j : Fin N1 ↦ (grid j : EReal) + J (O j)) hne with ⟨jm, _, hjm⟩
          have hsup :
              (⨆ j : Fin N1, (grid j : EReal) + J (O j)) ≤ (grid jm : EReal) + J (O jm) :=
            iSup_le fun j ↦ hjm j (Finset.mem_univ j)
          exact (add_le_add_left hsup _).trans
            (le_iSup (fun j : Fin N1 ↦ ((grid j : EReal) + J (O j)) + (δ : EReal)) jm)
      exact hwm_u.trans (le_of_eq hsup_eq)
    have hpsi_l_le_u : ψ l ≤ ψ u := hmono hlLU huLU hl_u
    have hpsi_u_le_f : ψ u ≤ ψ (fun x ↦ (f x : EReal)) := hmono huLU hfLU hu_f
    have hpsi_f_le_u : ψ (fun x ↦ (f x : EReal)) ≤ ψ u + (2 * δ : EReal) := by
      have hf_le_u_shift : (fun x ↦ (f x : EReal)) ≤ fun x ↦ u x + (2 * δ : EReal) := fun x ↦ by
        calc (f x : EReal) = ((f x : EReal) + ((-δ : ℝ) : EReal)) + (δ : EReal) := by
              rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
          _ ≤ l x + (δ : EReal) := add_le_add_left (hf_l x) _
          _ ≤ u x + (δ : EReal) := add_le_add_left (hl_u x) _
          _ ≤ u x + ((2 * δ : ℝ) : EReal) :=
              add_le_add_right
                (EReal.coe_le_coe_iff.mpr (by linarith [div_pos hba_pos (Nat.cast_pos.mpr hN1)])) _
      calc ψ (fun x ↦ (f x : EReal))
          ≤ ψ (fun x ↦ u x + ((2 * δ : ℝ) : EReal)) :=
            hmono hfLU
              (isIncLscOrUscBddAbove_iff.mpr (Or.inr (isIncUscBddAbove_add_const huU (2 * δ))))
              hf_le_u_shift
        _ = ψ u + ((2 * δ : ℝ) : EReal) := htrans huLU (2 * δ)
    have hphi_l_le_f : maxitiveIntegral J l ≤ maxitiveIntegral J (fun x ↦ (f x : EReal)) :=
      maxitiveIntegral_mono J hlL.isIncLsc.isIncLscOrUsc hf_ereal (hl_u.trans hu_f)
    have hphi_f_le_l : maxitiveIntegral J (fun x ↦ (f x : EReal)) ≤
        maxitiveIntegral J l + (δ : EReal) := by
      have hf_le_l_shift : (fun x ↦ (f x : EReal)) ≤ fun x ↦ l x + (δ : EReal) := fun x ↦ by
        calc (f x : EReal) = ((f x : EReal) + ((-δ : ℝ) : EReal)) + (δ : EReal) := by
              rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
          _ ≤ l x + (δ : EReal) := add_le_add_left (hf_l x) _
      calc maxitiveIntegral J (fun x ↦ (f x : EReal))
          ≤ maxitiveIntegral J (fun x ↦ l x + (δ : EReal)) :=
            maxitiveIntegral_mono J hf_ereal
              (isIncLsc_add_const' hlL.isIncLsc δ).isIncLscOrUsc hf_le_l_shift
        _ = maxitiveIntegral J l + (δ : EReal) :=
            maxitiveIntegral_add_const J hlL.isIncLsc.isIncLscOrUsc δ
    refine ⟨N1, hN1, ?_, ?_⟩
    · calc ψ (fun x ↦ (f x : EReal))
          ≤ ψ u + ((2 * δ : ℝ) : EReal) := hpsi_f_le_u
        _ ≤ (maxitiveIntegral J l + (δ : EReal)) + ((2 * δ : ℝ) : EReal) :=
            add_le_add_left hpsi_u_le _
        _ = maxitiveIntegral J l + ((3 * δ : ℝ) : EReal) := by
            rw [add_assoc, ← EReal.coe_add]; congr 2; ring
        _ ≤ maxitiveIntegral J (fun x ↦ (f x : EReal)) + (ε : EReal) :=
            add_le_add hphi_l_le_f (EReal.coe_le_coe_iff.mpr h3δ)
    · calc maxitiveIntegral J (fun x ↦ (f x : EReal))
          ≤ maxitiveIntegral J l + (δ : EReal) := hphi_f_le_l
        _ ≤ ψ l + (δ : EReal) := add_le_add_left hphi_l_le_psi_l _
        _ ≤ ψ u + (δ : EReal) := add_le_add_left hpsi_l_le_u _
        _ ≤ ψ (fun x ↦ (f x : EReal)) + (ε : EReal) :=
            add_le_add hpsi_u_le_f
              (EReal.coe_le_coe_iff.mpr (by linarith [div_pos hba_pos (Nat.cast_pos.mpr hN1)]))
  refine ereal_eq_of_forall_pos_add_le (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · rcases happrox ε hε with ⟨_, _, h1, _⟩; exact h1
  · rcases happrox ε hε with ⟨_, _, _, h2⟩; exact h2

private lemma isIncContBdd_toReal_max_neg {f : E → EReal}
    (hL : IsIncLscBddAbove f) (hU : IsIncUscBddAbove f) (N : ℕ) :
    IsIncContBdd (fun x ↦ (max (f x) ((-(N : ℝ) : ℝ) : EReal)).toReal) ∧
      (fun x ↦ ((max (f x) ((-(N : ℝ) : ℝ) : EReal)).toReal : EReal)) =
        fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal) := by
  let g : E → EReal := fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal)
  rcases isIncLscBddAbove_iff.mp hL with ⟨hL', M, hM⟩
  have hU' : IsIncUsc f := hU.isIncUsc
  have hgL : LowerSemicontinuous g := (isIncLsc_iff.mp hL').2.1.sup lowerSemicontinuous_const
  have hgU : UpperSemicontinuous g := (isIncUsc_iff.mp hU').2.1.sup upperSemicontinuous_const
  have hg_cont : Continuous g := continuous_iff_lower_upperSemicontinuous.mpr ⟨hgL, hgU⟩
  have hg_ne_top : ∀ x, g x ≠ ⊤ := fun x ↦
    ne_of_lt (max_lt (lt_top_iff_ne_top.mpr ((isIncLsc_iff.mp hL').2.2 x)) (EReal.coe_lt_top _))
  have hg_ne_bot : ∀ x, g x ≠ ⊥ := fun x ↦ by
    have hge : ((-(N : ℝ) : ℝ) : EReal) ≤ g x := le_max_right _ _
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hge)
  have hg_mem : ∀ x, g x ∈ ({⊥, ⊤}ᶜ : Set EReal) := fun x hx ↦ by
    rcases hx with hbot | htop
    · exact hg_ne_bot x hbot
    · exact hg_ne_top x htop
  have hcont_real : Continuous (fun x ↦ (g x).toReal) :=
    EReal.continuousOn_toReal.comp_continuous hg_cont hg_mem
  have hmono_real : Monotone (fun x ↦ (g x).toReal) := fun x y hxy ↦
    EReal.toReal_le_toReal (max_le_max ((isIncLsc_iff.mp hL').1 hxy) le_rfl)
      (hg_ne_bot x) (hg_ne_top y)
  have hcoe : (fun x ↦ ((g x).toReal : EReal)) = g := funext fun x ↦
    EReal.coe_toReal (hg_ne_top x) (hg_ne_bot x)
  have hbdd_real : ∀ x, -(N : ℝ) ≤ (g x).toReal ∧ (g x).toReal ≤ max M (-(N : ℝ)) := fun x ↦ by
    refine ⟨?_, ?_⟩
    · have h1 : ((-(N : ℝ) : ℝ) : EReal) ≤ g x := le_max_right _ _
      have h1' := EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) (hg_ne_top x)
      rwa [EReal.toReal_coe] at h1'
    · have h2 : g x ≤ ((max M (-(N : ℝ)) : ℝ) : EReal) := by
        refine max_le ?_ ?_
        · exact (hM x).trans (EReal.coe_le_coe_iff.mpr (le_max_left M (-(N : ℝ))))
        · exact EReal.coe_le_coe_iff.mpr (le_max_right M (-(N : ℝ)))
      have h2' := EReal.toReal_le_toReal h2 (hg_ne_bot x) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at h2'
  refine ⟨isIncContBdd_iff.mpr
    ⟨hmono_real, hcont_real, -(N : ℝ), max M (-(N : ℝ)), hbdd_real⟩, hcoe⟩

/-- Theorem 4.2:
if $\psi : \overline{LU}^\uparrow \to [-\infty, \infty)$ is monotone, translation-equivariant,
satisfies $\psi(0) = 0$, and is weakly maxitive on $\overline{LU}^\uparrow$, then for all
$f \in \overline{L}^\uparrow \cap \overline{U}^\uparrow$,
$\psi(f) = \phi_{J^\psi}(f)$. -/
theorem maxitiveIntegral_representation (ψ : (E → EReal) → EReal)
    (h0 : ψ (fun _ ↦ 0) = 0)
    (hmono : ∀ ⦃f g : E → EReal⦄, IsIncLscOrUscBddAbove f → IsIncLscOrUscBddAbove g →
      f ≤ g → ψ f ≤ ψ g)
    (htrans : ∀ ⦃f : E → EReal⦄, IsIncLscOrUscBddAbove f → ∀ c : ℝ,
      ψ (fun x ↦ f x + (c : EReal)) = ψ f + (c : EReal))
    (hwm : IsWeaklyMaxitiveBddFunctional ψ)
    {f : E → EReal} (hfL : IsIncLscBddAbove f) (hfU : IsIncUscBddAbove f) :
    ψ f = maxitiveIntegral (inducedConcentration ψ h0 hmono htrans) f := by
  let J := inducedConcentration ψ h0 hmono htrans
  have hlower : (fun _ : ℕ ↦ ψ f) ≤
      fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal)) := by
    intro N
    obtain ⟨hcb, hcoe⟩ := isIncContBdd_toReal_max_neg hfL hfU N
    have hrep := maxitiveIntegral_representation_contBdd ψ h0 hmono htrans hwm hcb
    change ψ (fun x ↦ ((max (f x) ((-(N : ℝ) : ℝ) : EReal)).toReal : EReal)) =
      maxitiveIntegral J (fun x ↦ ((max (f x) ((-(N : ℝ) : ℝ) : EReal)).toReal : EReal)) at hrep
    rw [hcoe] at hrep
    change ψ f ≤ maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal))
    rw [← hrep]
    exact hmono (isIncLscOrUscBddAbove_iff.mpr (Or.inl hfL))
      (isIncLscOrUscBddAbove_iff.mpr (Or.inl (hcb.isIncLscBddAbove |> fun h ↦ by rwa [hcoe] at h)))
      fun _ ↦ le_max_left _ _
  have hupper : (fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal))) ≤
      fun N : ℕ ↦ ψ f ⊔ ((-(N : ℝ) : ℝ) : EReal) := by
    intro N
    obtain ⟨hcb, hcoe⟩ := isIncContBdd_toReal_max_neg hfL hfU N
    have hrep := maxitiveIntegral_representation_contBdd ψ h0 hmono htrans hwm hcb
    change ψ (fun x ↦ ((max (f x) ((-(N : ℝ) : ℝ) : EReal)).toReal : EReal)) =
      maxitiveIntegral J (fun x ↦ ((max (f x) ((-(N : ℝ) : ℝ) : EReal)).toReal : EReal)) at hrep
    rw [hcoe] at hrep
    change maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal)) ≤
      ψ f ⊔ ((-(N : ℝ) : ℝ) : EReal)
    rw [← hrep]
    have hg0 : IsIncUscBddAbove (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal)) := by
      have hU := hcb.isIncUscBddAbove
      rwa [hcoe] at hU
    let g : Fin 2 → E → EReal := ![f, fun _ ↦ ((-(N : ℝ) : ℝ) : EReal)]
    have hg : ∀ i : Fin 2, IsIncLscBddAbove (g i) := fun i ↦ by
      fin_cases i
      · exact hfL
      · exact (isIncContBdd_const (-(N : ℝ))).isIncLscBddAbove
    have hle : ∀ x, max (f x) ((-(N : ℝ) : ℝ) : EReal) ≤ ⨆ i : Fin 2, g i x := fun x ↦
      max_le (le_iSup (fun i ↦ g i x) 0) (le_iSup (fun i ↦ g i x) 1)
    have hwm' := (isWeaklyMaxitiveBddFunctional_iff.mp hwm) 2 _ g hg0 hg hle
    have hconst : ψ (fun _ : E ↦ ((-(N : ℝ) : ℝ) : EReal)) = ((-(N : ℝ) : ℝ) : EReal) := by
      have htr := htrans
        (isIncLscOrUscBddAbove_iff.mpr (Or.inl (isIncContBdd_const 0).isIncLscBddAbove))
        (-(N : ℝ))
      have heq : (fun _ : E ↦ ((0 : ℝ) : EReal) + ((-(N : ℝ) : ℝ) : EReal)) =
          fun _ : E ↦ ((-(N : ℝ) : ℝ) : EReal) := by
        ext x; simp
      rw [heq] at htr
      rw [htr, EReal.coe_zero, h0, zero_add]
    have hsup : (⨆ i : Fin 2, ψ (g i)) ≤ ψ f ⊔ ((-(N : ℝ) : ℝ) : EReal) := by
      refine iSup_le fun i ↦ ?_
      fin_cases i
      · exact le_sup_left
      · change ψ (fun _ ↦ ((-(N : ℝ) : ℝ) : EReal)) ≤ _
        rw [hconst]
        exact le_sup_right
    exact hwm'.trans hsup
  have hbot : Tendsto (fun N : ℕ ↦ ((-(N : ℝ) : ℝ) : EReal)) atTop (𝓝 ⊥) := by
    refine EReal.tendsto_coe_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hsup : Tendsto (fun N : ℕ ↦ ψ f ⊔ ((-(N : ℝ) : ℝ) : EReal)) atTop (𝓝 (ψ f)) := by
    have h := (tendsto_const_nhds (x := ψ f)).max hbot
    simpa [sup_bot_eq] using h
  have htend_psi : Tendsto
      (fun N : ℕ ↦ maxitiveIntegral J (fun x ↦ max (f x) ((-(N : ℝ) : ℝ) : EReal)))
      atTop (𝓝 (ψ f)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup hlower hupper
  exact tendsto_nhds_unique htend_psi
    (tendsto_maxitiveIntegral_max_neg_nat J hfL.isIncLsc.isIncLscOrUsc)

/-- Remark 4.3 (`\label{rem:events}`, `main.tex:649-652`):
a weakly maxitive nonlinear expectation satisfying (i)--(iii) of Theorem 4.2 is uniquely
determined on $\overline{L}^\uparrow \cap \overline{U}^\uparrow$ by its values on the indicators
$-\infty 1_{A^c}$ for $A \in \mathcal{OC}^\uparrow$. -/
theorem eq_of_eq_negInfIndicator (ψ₁ ψ₂ : (E → EReal) → EReal)
    (h0₁ : ψ₁ (fun _ ↦ 0) = 0)
    (hmono₁ : ∀ ⦃f g : E → EReal⦄, IsIncLscOrUscBddAbove f → IsIncLscOrUscBddAbove g →
      f ≤ g → ψ₁ f ≤ ψ₁ g)
    (htrans₁ : ∀ ⦃f : E → EReal⦄, IsIncLscOrUscBddAbove f → ∀ c : ℝ,
      ψ₁ (fun x ↦ f x + (c : EReal)) = ψ₁ f + (c : EReal))
    (hwm₁ : IsWeaklyMaxitiveBddFunctional ψ₁)
    (h0₂ : ψ₂ (fun _ ↦ 0) = 0)
    (hmono₂ : ∀ ⦃f g : E → EReal⦄, IsIncLscOrUscBddAbove f → IsIncLscOrUscBddAbove g →
      f ≤ g → ψ₂ f ≤ ψ₂ g)
    (htrans₂ : ∀ ⦃f : E → EReal⦄, IsIncLscOrUscBddAbove f → ∀ c : ℝ,
      ψ₂ (fun x ↦ f x + (c : EReal)) = ψ₂ f + (c : EReal))
    (hwm₂ : IsWeaklyMaxitiveBddFunctional ψ₂)
    (heq : ∀ ⦃A : Set E⦄, IsOpenOrClosedUpper A →
      ψ₁ (negInfIndicator A) = ψ₂ (negInfIndicator A))
    {f : E → EReal} (hfL : IsIncLscBddAbove f) (hfU : IsIncUscBddAbove f) :
    ψ₁ f = ψ₂ f := by
  rw [maxitiveIntegral_representation ψ₁ h0₁ hmono₁ htrans₁ hwm₁ hfL hfU,
    maxitiveIntegral_representation ψ₂ h0₂ hmono₂ htrans₂ hwm₂ hfL hfU,
    maxitiveIntegral_of_isIncLsc _ hfL.isIncLsc,
    maxitiveIntegral_of_isIncLsc _ hfL.isIncLsc]
  refine iSup_congr fun c ↦ ?_
  have hO : IsOpenOrClosedUpper {x : E | (c : EReal) < f x} :=
    (hfL.isIncLsc.isOpenUpper_gt c).isOpenOrClosedUpper
  rw [inducedConcentration_apply, inducedConcentration_apply, heq hO]

end RepresentationTheorem

end Papers.arxiv_2103_15102
