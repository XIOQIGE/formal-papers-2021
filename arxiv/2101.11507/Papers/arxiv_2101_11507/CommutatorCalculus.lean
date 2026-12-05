module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahi, Meisam Soleimani
   Malekan, "Compact groups with a set of positive Haar measure satisfying a nilpotent law",
   arXiv:2101.11507v1, https://arxiv.org/abs/2101.11507, DOI:
   https://doi.org/10.1017/S0305004121000542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.MultiTranslate

/-!
# Twelve-Translate Triple-Commutator Calculus and Two-Step Nilpotent Subgroup Generation

This module develops the group-theoretic commutator centralizer calculus, the twelve-translate
triple-commutator cancellation identity, and the two-step nilpotent subgroup generation principle
underlying Alireza Abdollahi and Meisam Soleimani Malekan, *Compact groups with a set of positive
Haar measure satisfying a nilpotent law* (`arXiv:2101.11507v1`,
`main.tex`). All results are proved under standard Lean axioms.

Working over `Group.invComm` (`[a, b] = a⁻¹ * b⁻¹ * a * b`) and `Group.leftIteratedInvComm` from
`PaperLib.MeasureTheory.Group.MultiTranslate`, we establish:
1. Centralizer and shift-cancellation lemmas for `Group.invComm`, including right-shift
   cancellation (`[u, x] = 1 → [u, x * h] = 1 → [u, h] = 1`), conjugation invariance
   (`[u, g] = 1 → g⁻¹ * u * g = u`), left/right factor cancellation in `[a * b, g] = 1`, and exact
   inverse commutator expansions `[a⁻¹, b] = a * [a, b]⁻¹ * a⁻¹` and
   `[a, b⁻¹] = b * [a, b]⁻¹ * b⁻¹`.
2. The twelve-translate cancellation theorem: if `(x₁, x₂, x₃)` and eleven specific right shifts of
   its coordinates by `(g₁, g₂, g₃)` have trivial left-normed triple commutator `[[·, ·], ·] = 1` in
   an arbitrary group `G`, then `[[g₁, g₂], g₃] = 1`.
3. Generation of a two-step nilpotent subgroup from triple-commutator vanishing on a generating set:
   if `[[g₁, g₂], g₃] = 1` for all `g₁, g₂, g₃ ∈ U`, then every commutator `[a, b]` with
   `a, b ∈ Subgroup.closure U` centralizes `Subgroup.closure U`, whence `Subgroup.closure U` is
   nilpotent of nilpotency class at most `2`.
4. Concrete finite matrix-group witnesses over `ZMod 2`: a non-abelian witness in
   `(Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ` with `[x₁, x₂] ≠ 1` and `[g₁, g₂] ≠ 1` satisfying all twelve
   triple-commutator hypotheses, and a sharpness witness in `(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ`
   satisfying eleven of the twelve hypotheses while `[[g₁, g₂], g₃] ≠ 1`.

## Main declarations

- `Papers.«arxiv-2101.11507».invComm_eq_one_of_mul_right`,
  `Papers.«arxiv-2101.11507».conj_eq_self_of_invComm_eq_one`,
  `Papers.«arxiv-2101.11507».invComm_left_eq_one_of_mul_left`,
  `Papers.«arxiv-2101.11507».invComm_right_eq_one_of_mul_left`,
  `Papers.«arxiv-2101.11507».invComm_inv_left`, `Papers.«arxiv-2101.11507».invComm_inv_right`:
  commutator shift-cancellation, conjugation invariance, centralizer factor-cancellation, and
  inverse expansions for `Group.invComm`.
- `Papers.«arxiv-2101.11507».invComm_invComm_eq_one_of_twelve_translates`,
  `Papers.«arxiv-2101.11507».leftIteratedInvComm_two_eq_one_of_twelve_translates`: twelve-translate
  cancellation for left-normed triple commutators on `G` and on `Fin 3 → G`.
- `Papers.«arxiv-2101.11507».invComm_mem_centralizer_closure_of_forall_invComm_eq_one` and
`Papers.«arxiv-2101.11507».isNilpotent_and_nilpotencyClass_le_two_closure_of_forall_invComm_eq_one`
  establish centralizer membership of commutators and two-step nilpotency
  (`Group.nilpotencyClass ≤ 2`) of `Subgroup.closure U` when triple commutators vanish on `U`.
- `Papers.«arxiv-2101.11507».exists_noncommuting_twelve_translates_gl3_zmod2`,
  `Papers.«arxiv-2101.11507».exists_eleven_of_twelve_translates_ne_one_gl2_zmod2`: non-abelian
  non-vacuity witness in `(Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ` and eleven-of-twelve sharpness
  counterexample in `(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ`.

## Source correspondence

- `main.tex` (`arXiv:2101.11507v1`), Section 2 (`lines 81–113`,
  Lemma 2.1):
  - Commutator calculus steps in equations `(I)`, `(II)`, `(III)` (`lines 94–112`):
    `Papers.«arxiv-2101.11507».invComm_eq_one_of_mul_right`,
    `Papers.«arxiv-2101.11507».conj_eq_self_of_invComm_eq_one`,
    `Papers.«arxiv-2101.11507».invComm_left_eq_one_of_mul_left`,
    `Papers.«arxiv-2101.11507».invComm_right_eq_one_of_mul_left`,
    `Papers.«arxiv-2101.11507».invComm_inv_left`,
    `Papers.«arxiv-2101.11507».invComm_inv_right`.
  - Preliminary twelve-translate lemma (Lemma 2.1, `lines 83–113`):
    `Papers.«arxiv-2101.11507».invComm_invComm_eq_one_of_twelve_translates`,
    `Papers.«arxiv-2101.11507».leftIteratedInvComm_two_eq_one_of_twelve_translates`.
  - Non-vacuity and sharpness for Lemma 2.1 (and the unlabelled remark on `lines 114–117`,
    which refers to Lemma 2.1 via the typo `Lemma \ref{class2}`):
    `Papers.«arxiv-2101.11507».exists_noncommuting_twelve_translates_gl3_zmod2`,
    `Papers.«arxiv-2101.11507».exists_eleven_of_twelve_translates_ne_one_gl2_zmod2`.
- `main.tex` (`arXiv:2101.11507v1`), Section 3 (`line 157`, inside
  Theorem 3.2):
  - Deduction that `H := ⟨U⟩` is `2`-step nilpotent once `[g₁, g₂, g₃] = 1` holds for all ordered
    triples `g₁, g₂, g₃ ∈ U` (via triple induction over `Subgroup.closure U`):
    `Papers.«arxiv-2101.11507».invComm_mem_centralizer_closure_of_forall_invComm_eq_one` and
`Papers.«arxiv-2101.11507».isNilpotent_and_nilpotencyClass_le_two_closure_of_forall_invComm_eq_one`
    give centralizer membership and `Group.nilpotencyClass ≤ 2`.
-/

public section

namespace Papers.arxiv_2101_11507

open Group Subgroup

section CommutatorCentralizerCalculus

variable {G : Type*} [Group G]

/-- Right-shift cancellation in the second argument of `Group.invComm`: if `[u, x] = 1` and
`[u, x * h] = 1`, then `[u, h] = 1`. -/
theorem invComm_eq_one_of_mul_right {u x h : G}
    (hux : invComm u x = 1) (huxh : invComm u (x * h) = 1) :
    invComm u h = 1 := by
  rw [invComm_mul_right, hux, mul_one, inv_mul_cancel, mul_one] at huxh
  exact huxh

/-- Conjugation invariance from vanishing `Group.invComm`: if `[u, g] = 1`, then
`g⁻¹ * u * g = u`. -/
theorem conj_eq_self_of_invComm_eq_one {u g : G} (hug : invComm u g = 1) :
    g⁻¹ * u * g = u := by
  have hcomm : u * g = g * u := invComm_eq_one_iff.mp hug
  calc
    g⁻¹ * u * g = g⁻¹ * (u * g) := by group
    _ = g⁻¹ * (g * u) := by rw [hcomm]
    _ = u := by group

/-- Left-factor cancellation in the first argument of `Group.invComm`: if `[a * b, g] = 1` and
`[b, g] = 1`, then `[a, g] = 1`. -/
theorem invComm_left_eq_one_of_mul_left {a b g : G}
    (hab : invComm (a * b) g = 1) (hb : invComm b g = 1) :
    invComm a g = 1 := by
  rw [invComm_mul_left, hb, mul_one] at hab
  calc
    invComm a g = b * (b⁻¹ * invComm a g * b) * b⁻¹ := by group
    _ = b * 1 * b⁻¹ := by rw [hab]
    _ = 1 := by group

/-- Right-factor cancellation in the first argument of `Group.invComm`: if `[a * b, g] = 1` and
`[a, g] = 1`, then `[b, g] = 1`. -/
theorem invComm_right_eq_one_of_mul_left {a b g : G}
    (hab : invComm (a * b) g = 1) (ha : invComm a g = 1) :
    invComm b g = 1 := by
  rw [invComm_mul_left, ha, mul_one, inv_mul_cancel, one_mul] at hab
  exact hab

/-- Left-inverse expansion `[a⁻¹, b] = a * [a, b]⁻¹ * a⁻¹` for `Group.invComm`. -/
theorem invComm_inv_left (a b : G) :
    invComm a⁻¹ b = a * (invComm a b)⁻¹ * a⁻¹ := by
  simp only [invComm_def]
  group

/-- Right-inverse expansion `[a, b⁻¹] = b * [a, b]⁻¹ * b⁻¹` for `Group.invComm`. -/
theorem invComm_inv_right (a b : G) :
    invComm a b⁻¹ = b * (invComm a b)⁻¹ * b⁻¹ := by
  simp only [invComm_def]
  group

/-- **Twelve-translate triple-commutator cancellation**: if `x₁, x₂, x₃, g₁, g₂, g₃` in a group `G`
satisfy the twelve left-normed triple-commutator identities `[[x₁, x₂], x₃] = 1`,
`[[x₁ * g₁, x₂ * g₂], x₃ * g₃] = 1`, `[[x₁ * g₁, x₂ * g₂], x₃] = 1`,
`[[x₁ * g₁, x₂], x₃ * g₂] = 1`, `[[x₁ * g₁, x₂], x₃] = 1`, `[[x₁ * g₁, x₂], x₃ * g₃] = 1`,
`[[x₁, x₂], x₃ * g₁] = 1`, `[[x₁, x₂ * g₂], x₃ * g₁] = 1`, `[[x₁, x₂ * g₂], x₃] = 1`,
`[[x₁, x₂], x₃ * g₂] = 1`, `[[x₁, x₂ * g₂], x₃ * g₃] = 1`, and `[[x₁, x₂], x₃ * g₃] = 1`, then
`[[g₁, g₂], g₃] = 1`. -/
theorem invComm_invComm_eq_one_of_twelve_translates
    {x₁ x₂ x₃ g₁ g₂ g₃ : G}
    (h1 : invComm (invComm x₁ x₂) x₃ = 1)
    (h2 : invComm (invComm (x₁ * g₁) (x₂ * g₂)) (x₃ * g₃) = 1)
    (h3 : invComm (invComm (x₁ * g₁) (x₂ * g₂)) x₃ = 1)
    (h4 : invComm (invComm (x₁ * g₁) x₂) (x₃ * g₂) = 1)
    (h5 : invComm (invComm (x₁ * g₁) x₂) x₃ = 1)
    (h6 : invComm (invComm (x₁ * g₁) x₂) (x₃ * g₃) = 1)
    (h7 : invComm (invComm x₁ x₂) (x₃ * g₁) = 1)
    (h8 : invComm (invComm x₁ (x₂ * g₂)) (x₃ * g₁) = 1)
    (h9 : invComm (invComm x₁ (x₂ * g₂)) x₃ = 1)
    (h10 : invComm (invComm x₁ x₂) (x₃ * g₂) = 1)
    (h11 : invComm (invComm x₁ (x₂ * g₂)) (x₃ * g₃) = 1)
    (h12 : invComm (invComm x₁ x₂) (x₃ * g₃) = 1) :
    invComm (invComm g₁ g₂) g₃ = 1 := by
  -- Equation (I): deduce `[[x₁ * g₁, g₂], g₃] = 1` from `h2`, `h3`, `h4`, `h5`, `h6`.
  have hI_1 : invComm (invComm (x₁ * g₁) (x₂ * g₂)) g₃ = 1 :=
    invComm_eq_one_of_mul_right h3 h2
  have hI_conj : g₂⁻¹ * invComm (x₁ * g₁) x₂ * g₂ = invComm (x₁ * g₁) x₂ :=
    conj_eq_self_of_invComm_eq_one (invComm_eq_one_of_mul_right h5 h4)
  rw [invComm_mul_right (x₁ * g₁) x₂ g₂, hI_conj] at hI_1
  have hI_3 : invComm (invComm (x₁ * g₁) x₂) g₃ = 1 :=
    invComm_eq_one_of_mul_right h5 h6
  have hI : invComm (invComm (x₁ * g₁) g₂) g₃ = 1 :=
    invComm_left_eq_one_of_mul_left hI_1 hI_3
  -- Shared conjugation identity `g₂⁻¹ * [x₁, x₂] * g₂ = [x₁, x₂]` from `h1`, `h10`.
  have hx12_conj : g₂⁻¹ * invComm x₁ x₂ * g₂ = invComm x₁ x₂ :=
    conj_eq_self_of_invComm_eq_one (invComm_eq_one_of_mul_right h1 h10)
  -- Equation (II): deduce `[[x₁, g₂], g₁] = 1` from `h1`, `h7`, `h8`, `h9`, `h10`.
  have hII_1 : invComm (invComm x₁ (x₂ * g₂)) g₁ = 1 :=
    invComm_eq_one_of_mul_right h9 h8
  rw [invComm_mul_right x₁ x₂ g₂, hx12_conj] at hII_1
  have hII_3 : invComm (invComm x₁ x₂) g₁ = 1 :=
    invComm_eq_one_of_mul_right h1 h7
  have hII : invComm (invComm x₁ g₂) g₁ = 1 :=
    invComm_left_eq_one_of_mul_left hII_1 hII_3
  -- Equation (III): deduce `[[x₁, g₂], g₃] = 1` from `h1`, `h9`, `h10`, `h11`, `h12`.
  have hIII_1 : invComm (invComm x₁ (x₂ * g₂)) g₃ = 1 :=
    invComm_eq_one_of_mul_right h9 h11
  rw [invComm_mul_right x₁ x₂ g₂, hx12_conj] at hIII_1
  have hIII_3 : invComm (invComm x₁ x₂) g₃ = 1 :=
    invComm_eq_one_of_mul_right h1 h12
  have hIII : invComm (invComm x₁ g₂) g₃ = 1 :=
    invComm_left_eq_one_of_mul_left hIII_1 hIII_3
  -- Combine (I), (II), and (III).
  rw [invComm_mul_left x₁ g₁ g₂, conj_eq_self_of_invComm_eq_one hII] at hI
  exact invComm_right_eq_one_of_mul_left hI hIII

/-- Tuple form of twelve-translate triple-commutator cancellation in terms of
`Group.leftIteratedInvComm 2` on `Fin 3 → G`. -/
theorem leftIteratedInvComm_two_eq_one_of_twelve_translates
    {x g : Fin 3 → G}
    (h1 : leftIteratedInvComm 2 x = 1)
    (h2 : leftIteratedInvComm 2 ![x 0 * g 0, x 1 * g 1, x 2 * g 2] = 1)
    (h3 : leftIteratedInvComm 2 ![x 0 * g 0, x 1 * g 1, x 2] = 1)
    (h4 : leftIteratedInvComm 2 ![x 0 * g 0, x 1, x 2 * g 1] = 1)
    (h5 : leftIteratedInvComm 2 ![x 0 * g 0, x 1, x 2] = 1)
    (h6 : leftIteratedInvComm 2 ![x 0 * g 0, x 1, x 2 * g 2] = 1)
    (h7 : leftIteratedInvComm 2 ![x 0, x 1, x 2 * g 0] = 1)
    (h8 : leftIteratedInvComm 2 ![x 0, x 1 * g 1, x 2 * g 0] = 1)
    (h9 : leftIteratedInvComm 2 ![x 0, x 1 * g 1, x 2] = 1)
    (h10 : leftIteratedInvComm 2 ![x 0, x 1, x 2 * g 1] = 1)
    (h11 : leftIteratedInvComm 2 ![x 0, x 1 * g 1, x 2 * g 2] = 1)
    (h12 : leftIteratedInvComm 2 ![x 0, x 1, x 2 * g 2] = 1) :
    leftIteratedInvComm 2 g = 1 := by
  rw [leftIteratedInvComm_two] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  exact invComm_invComm_eq_one_of_twelve_translates h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

end CommutatorCentralizerCalculus

section NilpotencyClassTwoClosure

variable {G : Type*} [Group G]

private lemma conj_eq_self_of_mem_centralizer {S : Set G} {u g : G}
    (hu : u ∈ centralizer S) (hg : g ∈ S) :
    g⁻¹ * u * g = u := by
  have hcomm : g * u = u * g := mem_centralizer_iff.mp hu g hg
  calc
    g⁻¹ * u * g = g⁻¹ * (u * g) := by group
    _ = g⁻¹ * (g * u) := by rw [← hcomm]
    _ = u := by group

/-- If `[[g₁, g₂], g₃] = 1` for all `g₁, g₂, g₃ ∈ U`, then for all `a, b ∈ Subgroup.closure U`,
the commutator `Group.invComm a b` belongs to
`Subgroup.centralizer (Subgroup.closure U : Set G)`. -/
theorem invComm_mem_centralizer_closure_of_forall_invComm_eq_one
    {U : Set G}
    (hU : ∀ g₁ ∈ U, ∀ g₂ ∈ U, ∀ g₃ ∈ U, Group.invComm (Group.invComm g₁ g₂) g₃ = 1)
    {a b : G} (ha : a ∈ closure U) (hb : b ∈ closure U) :
    Group.invComm a b ∈ centralizer (closure U : Set G) := by
  set H := closure U
  set Z := centralizer (H : Set G)
  have step1 : ∀ {g₁ g₂ : G}, g₁ ∈ U → g₂ ∈ U → Group.invComm g₁ g₂ ∈ Z := by
    intro g₁ g₂ hg₁ hg₂
    rw [mem_centralizer_iff]
    intro c hc
    have hcomm : Commute (Group.invComm g₁ g₂) c := by
      induction hc using closure_induction with
      | mem x hx => exact Group.invComm_eq_one_iff.mp (hU g₁ hg₁ g₂ hg₂ x hx)
      | one => exact Commute.one_right _
      | mul x y _ _ ihx ihy => exact Commute.mul_right ihx ihy
      | inv x _ ihx => exact Commute.inv_right ihx
    exact hcomm.eq.symm
  have step2 : ∀ {g₁ : G}, g₁ ∈ U → ∀ {y : G}, y ∈ H → Group.invComm g₁ y ∈ Z := by
    intro g₁ hg₁ y hy
    induction hy using closure_induction with
    | mem x hx => exact step1 hg₁ hx
    | one =>
      rw [Group.invComm_one_right]
      exact Z.one_mem
    | mul x y hx hy ihx ihy =>
      rw [Group.invComm_mul_right, conj_eq_self_of_mem_centralizer ihx hy]
      exact Z.mul_mem ihy ihx
    | inv x hx ihx =>
      rw [invComm_inv_right]
      have hinvZ : (Group.invComm g₁ x)⁻¹ ∈ Z := Z.inv_mem ihx
      have hconj := conj_eq_self_of_mem_centralizer hinvZ (H.inv_mem hx)
      rw [inv_inv] at hconj
      rw [hconj]
      exact hinvZ
  induction ha using closure_induction with
  | mem x hx => exact step2 hx hb
  | one =>
    rw [Group.invComm_one_left]
    exact Z.one_mem
  | mul x y hx hy ihx ihy =>
    rw [Group.invComm_mul_left, conj_eq_self_of_mem_centralizer ihx hy]
    exact Z.mul_mem ihx ihy
  | inv x hx ihx =>
    rw [invComm_inv_left]
    have hinvZ : (Group.invComm x b)⁻¹ ∈ Z := Z.inv_mem ihx
    have hconj := conj_eq_self_of_mem_centralizer hinvZ (H.inv_mem hx)
    rw [inv_inv] at hconj
    rw [hconj]
    exact hinvZ

/-- **Two-step nilpotency of `Subgroup.closure U` from generator triple commutators**: if
`[[g₁, g₂], g₃] = 1` holds for all `g₁, g₂, g₃ ∈ U` in a group `G`, then `Subgroup.closure U` is
nilpotent of nilpotency class at most `2`. -/
theorem isNilpotent_and_nilpotencyClass_le_two_closure_of_forall_invComm_eq_one
    {U : Set G}
    (hU : ∀ g₁ ∈ U, ∀ g₂ ∈ U, ∀ g₃ ∈ U, Group.invComm (Group.invComm g₁ g₂) g₃ = 1) :
    Group.IsNilpotent (Subgroup.closure U) ∧ Group.nilpotencyClass (Subgroup.closure U) ≤ 2 := by
  rw [Group.isNilpotent_and_nilpotencyClass_le_iff_forall_leftIteratedInvComm_eq_one
    (Subgroup.closure U) 2]
  intro x
  apply Subgroup.subtype_injective
  rw [(Subgroup.closure U).subtype.map_leftIteratedInvComm 2 x, map_one,
    Group.leftIteratedInvComm_two]
  change Group.invComm (Group.invComm (x 0 : G) (x 1 : G)) (x 2 : G) = 1
  have hmem := invComm_mem_centralizer_closure_of_forall_invComm_eq_one hU (x 0).2 (x 1).2
  have hcomm : (x 2 : G) * Group.invComm (x 0 : G) (x 1 : G) =
      Group.invComm (x 0 : G) (x 1 : G) * (x 2 : G) :=
    mem_centralizer_iff.mp hmem (x 2 : G) (x 2).2
  exact Group.invComm_eq_one_iff.mpr hcomm.symm

end NilpotencyClassTwoClosure

section Witnesses

private def gl3F2Transvection01 : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private def gl3F2Transvection12 : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 2 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 2 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private def gl2F2Upper : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private def gl2F2Lower : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- **Non-abelian witness for twelve-translate triple-commutator cancellation**: in the non-solvable
group `(Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ`, there exist elements `x₁, x₂, x₃, g₁, g₂, g₃` with
non-commuting pairs `[x₁, x₂] ≠ 1` and `[g₁, g₂] ≠ 1` satisfying all twelve triple-commutator
hypotheses of `Papers.«arxiv-2101.11507».invComm_invComm_eq_one_of_twelve_translates` and
`[[g₁, g₂], g₃] = 1`. -/
theorem exists_noncommuting_twelve_translates_gl3_zmod2 :
    ∃ x₁ x₂ x₃ g₁ g₂ g₃ : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ,
      invComm x₁ x₂ ≠ 1 ∧
      invComm g₁ g₂ ≠ 1 ∧
      invComm (invComm x₁ x₂) x₃ = 1 ∧
      invComm (invComm (x₁ * g₁) (x₂ * g₂)) (x₃ * g₃) = 1 ∧
      invComm (invComm (x₁ * g₁) (x₂ * g₂)) x₃ = 1 ∧
      invComm (invComm (x₁ * g₁) x₂) (x₃ * g₂) = 1 ∧
      invComm (invComm (x₁ * g₁) x₂) x₃ = 1 ∧
      invComm (invComm (x₁ * g₁) x₂) (x₃ * g₃) = 1 ∧
      invComm (invComm x₁ x₂) (x₃ * g₁) = 1 ∧
      invComm (invComm x₁ (x₂ * g₂)) (x₃ * g₁) = 1 ∧
      invComm (invComm x₁ (x₂ * g₂)) x₃ = 1 ∧
      invComm (invComm x₁ x₂) (x₃ * g₂) = 1 ∧
      invComm (invComm x₁ (x₂ * g₂)) (x₃ * g₃) = 1 ∧
      invComm (invComm x₁ x₂) (x₃ * g₃) = 1 ∧
      invComm (invComm g₁ g₂) g₃ = 1 := by
  let e01 := gl3F2Transvection01
  let e12 := gl3F2Transvection12
  refine ⟨e01, e12, e01, e12, e01, e01 * e12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h
    have h02 : (invComm e01 e12).val 0 2 = (1 : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ).val 0 2 :=
      congrArg (fun u ↦ u.val 0 2) h
    simp only [invComm_def] at h02
    revert h02
    decide
  · intro h
    have h02 : (invComm e12 e01).val 0 2 = (1 : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ).val 0 2 :=
      congrArg (fun u ↦ u.val 0 2) h
    simp only [invComm_def] at h02
    revert h02
    decide
  all_goals
    simp only [invComm_def]
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- **Sharpness of twelve-translate triple-commutator cancellation**: in
`(Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ`, eleven of the twelve triple-commutator hypotheses of
`Papers.«arxiv-2101.11507».invComm_invComm_eq_one_of_twelve_translates` can hold simultaneously
(failing only `[[x₁, x₂ * g₂], x₃] = 1`) while `[[g₁, g₂], g₃] ≠ 1`. -/
theorem exists_eleven_of_twelve_translates_ne_one_gl2_zmod2 :
    ∃ x₁ x₂ x₃ g₁ g₂ g₃ : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ,
      invComm (invComm x₁ x₂) x₃ = 1 ∧
      invComm (invComm (x₁ * g₁) (x₂ * g₂)) (x₃ * g₃) = 1 ∧
      invComm (invComm (x₁ * g₁) (x₂ * g₂)) x₃ = 1 ∧
      invComm (invComm (x₁ * g₁) x₂) (x₃ * g₂) = 1 ∧
      invComm (invComm (x₁ * g₁) x₂) x₃ = 1 ∧
      invComm (invComm (x₁ * g₁) x₂) (x₃ * g₃) = 1 ∧
      invComm (invComm x₁ x₂) (x₃ * g₁) = 1 ∧
      invComm (invComm x₁ (x₂ * g₂)) (x₃ * g₁) = 1 ∧
      invComm (invComm x₁ x₂) (x₃ * g₂) = 1 ∧
      invComm (invComm x₁ (x₂ * g₂)) (x₃ * g₃) = 1 ∧
      invComm (invComm x₁ x₂) (x₃ * g₃) = 1 ∧
      invComm (invComm g₁ g₂) g₃ ≠ 1 := by
  let u := gl2F2Upper
  let l := gl2F2Lower
  refine ⟨u, 1, u, u, l, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · intro h
    have h01 : (invComm (invComm u l) u).val 0 1 =
        (1 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).val 0 1 :=
      congrArg (fun m ↦ m.val 0 1) h
    simp only [invComm_def] at h01
    revert h01
    decide
  all_goals
    simp only [invComm_def]
    ext i j
    fin_cases i <;> fin_cases j <;> decide

end Witnesses

end Papers.arxiv_2101_11507
