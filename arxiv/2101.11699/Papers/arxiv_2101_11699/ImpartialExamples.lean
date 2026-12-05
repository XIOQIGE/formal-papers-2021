module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Richard J. Nowakowski,
   Carlos P. Santos, "Impartial games with entailing moves", arXiv:2101.11699 (v1),
   https://arxiv.org/abs/2101.11699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11699.ImpartialTheory

/-!
# Section 3 Observations and Examples

Formalization of the concrete observations and illustrative examples in Section 3 ("Affine
impartial theory") of Urban Larsson, Richard J. Nowakowski, and Carlos P. Santos, *Impartial games
with entailing moves*, arXiv:2101.11699 (v1), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.11699».AffineForm.obsDoubleBoxForm`, `starMoonForm`, and
  `not_gameEquiv_obsDoubleBoxForm_starMoonForm`: Observation in Section 3 showing that
  $\{\{\infty\mid 0\}, 0 \mid \{0\mid\overline{\infty}\}, 0\}$ and
  $\{\{\infty\mid *\}, * \mid \{*\mid\overline{\infty}\}, *\}$ agree modulo $=_{\mathbb{Im}^\infty}$
  yet are separated in $\mathbb{Np}^\infty$ by $X = \{0 \mid -1\}$.
- `Papers.«arxiv-2101.11699».AffineForm.isLoony_obsDoubleBoxForm`, `twoMoonForm`,
  `isLoony_twoMoonForm`, and `not_gameEquiv_obsDoubleBoxForm_twoMoonForm`: looniness of
  $\{\{\infty\mid 0\}, 0 \mid \{0\mid\overline{\infty}\}, 0\}$ and
  $\{\{\infty\mid 2\}, 0 \mid \{-2\mid\overline{\infty}\}, 0\}$, which coincide modulo
  $=_{\mathbb{Im}^\infty}$ yet are separated in $\mathbb{Np}^\infty$ by $-1$.
- `Papers.«arxiv-2101.11699».AffineForm.obsDoubleBoxForm_immediate`,
  `obsDoubleBoxForm_protected`, `moonForm_immediate`, `moonForm_protected`: immediate and
  protected nimber sets for $\moon = \{\infty \mid \overline{\infty}\}$ and
  $\{\{\infty\mid 0\}, 0 \mid \{0\mid\overline{\infty}\}, 0\}$.
- `Papers.«arxiv-2101.11699».AffineForm.protExampleForm`, `manoeuvrableExampleForm`, and
  `nonLoonyMoonExampleForm`: exact immediate/protected nimber sets, manoeuvrability witness, and
  impartial-loony form failing `IsLoony` on $X = \{0 \mid -1\}$.

## Source correspondence

- Section 3 (`sec:SG`), Observations and Examples at lines 500–502, 533, 548–549, 556, 568,
  572–574, 588–590, and 650–652 of `arXiv:2101.11699v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11699

namespace AffineForm

/-! ### Helper criterion for Nimstring-style check options $\{\infty \mid y\}$ -/

/-- Outcome criterion for a single-option Left-check $\{\infty \mid y\}$ added to a nimber $*k$
when $y \in \mathbb{Im}^\infty$: $(\{\infty \mid y\} + *k) \in \mathscr{L}$ if and only if
$(y + *k) \neq \mathscr{P}$. -/
theorem mkPair_posInf_add_nimber_outcome_left_iff {y : AffineForm} (hy : y.IsAffineImpartial)
    (k : ℕ) : (mkPair posInf y + nimber k).outcome = .left ↔
      (y + nimber k).outcome ≠ .previous := by
  have hL : (mkPair posInf y).IsFiniteForm := isFiniteForm_mkPair posInf y
  have hN : (nimber k).IsFiniteForm := isFiniteForm_nimber k
  have hlf : (mkPair posInf y + nimber k).leftWinsFirst = true :=
    (leftWinsFirst_eq_true_iff_of_isFiniteForm (hL.add hN)).mpr ⟨posInf + nimber k, by
      rw [leftOptions_add_of_isFiniteForm hL hN, leftOptions_mkPair]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)),
      by rw [posInf_add ((isFiniteForm_def _).mp hN).2]; simp⟩
  have hls_iff : (mkPair posInf y + nimber k).leftWinsSecond = true ↔
      (y + nimber k).leftWinsFirst = true := by
    rw [leftWinsSecond_eq_true_iff_of_isFiniteForm (hL.add hN)]
    constructor
    · intro hall
      exact hall (y + nimber k) (by
        rw [rightOptions_add_of_isFiniteForm hL hN, rightOptions_mkPair]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)))
    · intro hyf w hw
      rw [rightOptions_add_of_isFiniteForm hL hN, rightOptions_mkPair] at hw
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨_, rfl, rfl⟩ | ⟨kR, hkR, rfl⟩
      · exact hyf
      · rcases eq_or_ne k 0 with rfl | hne
        · rw [nimber_zero, rightOptions_zeroForm, Finset.mem_singleton] at hkR; subst hkR
          rw [add_posInf ((isFiniteForm_def _).mp hL).2]; simp
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          rw [rightOptions_nimber_succ, Finset.mem_image] at hkR
          obtain ⟨i, _, rfl⟩ := hkR
          refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
            (hL.add (isFiniteForm_nimber i))).mpr ⟨posInf + nimber i, ?_, ?_⟩
          · rw [leftOptions_add_of_isFiniteForm hL (isFiniteForm_nimber i), leftOptions_mkPair]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
          · rw [posInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber i)).2]; simp
  have hsym := (hy.isSymmetric.add (isSymmetric_nimber k)).outcome_next_or_previous
  rw [outcome_eq_iff, Outcome.leftWinsFirst_left, Outcome.leftWinsSecond_left, hls_iff]
  rcases hsym with hnext | hprev
  · have hwf : (y + nimber k).leftWinsFirst = true := by
      rw [outcome_eq_iff] at hnext; exact hnext.1
    simp [hlf, hnext, hwf]
  · have hwf : (y + nimber k).leftWinsFirst = false := by
      rw [outcome_eq_iff] at hprev; exact hprev.1
    simp [hlf, hprev, hwf]

/-! ### Observation 1 & 2: double-box moon vs star-check moon -/

/-- The quiet double-box moon literal form
$\{\{\infty \mid 0\}, 0 \mid \{0 \mid \overline{\infty}\}, 0\}$. -/
def obsDoubleBoxForm : AffineForm :=
  mk {mkPair posInf zeroForm, zeroForm} {mkPair zeroForm negInf, zeroForm}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

/-- The quiet moon literal form
$\{\{\infty \mid *\}, * \mid \{* \mid \overline{\infty}\}, *\}$. -/
def starMoonForm : AffineForm :=
  mk {mkPair posInf starForm, starForm} {mkPair starForm negInf, starForm}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

/-- The distinguishing Conway form $X = \{0 \mid -1\}$. -/
def distinguishingZeroNegOne : AffineForm :=
  mkPair zeroForm negOneForm

private lemma mkPair_ne_posInf' (a b : AffineForm) : mkPair a b ≠ posInf :=
  ((isFiniteForm_def (mkPair a b)).mp (isFiniteForm_mkPair a b)).1

private lemma isAffineImpartial_mk_check_quiet {a b : AffineForm}
    (ha : a.IsAffineImpartial) (hb : b.IsAffineImpartial) :
    (mk {mkPair posInf a, b} {mkPair a negInf, b}
      (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)).IsAffineImpartial := by
  have hsym : (mk {mkPair posInf a, b} {mkPair a negInf, b}
      (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)).IsSymmetric := by
    refine ⟨isFiniteForm_mk _ _ _ _, ?_⟩
    rw [leftOptions_mk, rightOptions_mk]
    simp [Finset.image_insert, Finset.image_singleton, conj_mkPair, conj_posInf,
      ha.isSymmetric.conj_eq, hb.isSymmetric.conj_eq]
  refine ⟨hsym, fun F hF hFq => ?_⟩
  rw [follower_mk_iff] at hF
  rcases hF with rfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
  · exact hsym
  · rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [mkPair_def, follower_mk_iff] at hFy
      rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
      · exact absurd (by simp [isLeftCheck_def]) hFq.1.2
      · rw [Finset.mem_singleton] at hu; subst hu
        rw [follower_posInf_iff] at hFu; exact absurd hFu hFq.1.1
      · rw [Finset.mem_singleton] at hu; subst hu; exact ha.2 F hFu hFq
    · exact hb.2 F hFy hFq
  · rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [mkPair_def, follower_mk_iff] at hFy
      rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
      · exact absurd (by simp [isRightCheck_def]) hFq.2.2
      · rw [Finset.mem_singleton] at hu; subst hu; exact ha.2 F hFu hFq
      · rw [Finset.mem_singleton] at hu; subst hu
        rw [follower_negInf_iff] at hFu; exact absurd hFu hFq.2.1
    · exact hb.2 F hFy hFq

theorem obsDoubleBoxForm_isAffineImpartial : obsDoubleBoxForm.IsAffineImpartial :=
  isAffineImpartial_mk_check_quiet isAffineImpartial_zeroForm isAffineImpartial_zeroForm

theorem starMoonForm_isAffineImpartial : starMoonForm.IsAffineImpartial := by
  simp only [starMoonForm, starForm_eq_nimber_one]
  exact isAffineImpartial_mk_check_quiet (isAffineImpartial_nimber 1) (isAffineImpartial_nimber 1)

private lemma mk_check_nimber_impartialEquiv_moon (m : ℕ) :
    ImpartialEquiv
      (mk {mkPair posInf (nimber m), nimber m} {mkPair (nimber m) negInf, nimber m}
        (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _))
      moonForm := by
  set G := mk {mkPair posInf (nimber m), nimber m} {mkPair (nimber m) negInf, nimber m}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
  have hG : G.IsAffineImpartial :=
    isAffineImpartial_mk_check_quiet (isAffineImpartial_nimber m) (isAffineImpartial_nimber m)
  refine (mexRule_moon hG ?_).1
  have hnlc : ¬ G.IsLeftCheck := by
    simp only [isLeftCheck_def, G, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(mkPair_ne_posInf' _ _).symm,
      ((isFiniteForm_def _).mp (isFiniteForm_nimber m)).1.symm⟩
  ext k
  simp only [Set.mem_univ, iff_true, nimberExclIndices_def, Set.mem_union, Finset.mem_coe,
    mem_immediateNimberIndices, mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
  rcases eq_or_ne k m with rfl | hne
  · left
    exact ⟨nimber k, by simp [G], isAffineImpartial_nimber k, outcome_nimber_add_nimber k⟩
  · right
    refine ⟨mkPair posInf (nimber m), by simp [G], by simp [isLeftCheck_def], ?_⟩
    rw [mkPair_posInf_add_nimber_outcome_left_iff (isAffineImpartial_nimber m) k,
      outcome_nimber_add_nimber_of_ne (Ne.symm hne)]
    decide

theorem obsDoubleBoxForm_impartialEquiv_moon : ImpartialEquiv obsDoubleBoxForm moonForm := by
  simpa [obsDoubleBoxForm, nimber_zero] using mk_check_nimber_impartialEquiv_moon 0

theorem starMoonForm_impartialEquiv_moon : ImpartialEquiv starMoonForm moonForm := by
  simp only [starMoonForm, starForm_eq_nimber_one]
  exact mk_check_nimber_impartialEquiv_moon 1

theorem obsDoubleBoxForm_impartialEquiv_starMoonForm :
    ImpartialEquiv obsDoubleBoxForm starMoonForm :=
  obsDoubleBoxForm_impartialEquiv_moon.trans starMoonForm_impartialEquiv_moon.symm

/-- Observation (Section 3, line 533): `obsDoubleBoxForm` is loony in $\mathbb{Np}^\infty$. -/
theorem isLoony_obsDoubleBoxForm : obsDoubleBoxForm.IsLoony := by
  intro X hXq hXo
  have hq := (isQuiet_def X).mp hXq
  have hXfin : X.IsFiniteForm := (isFiniteForm_def X).mpr ⟨hq.1.1, hq.2.1⟩
  have hGfin : obsDoubleBoxForm.IsFiniteForm := isFiniteForm_mk _ _ _ _
  rcases hXo with hnext | hprev
  · have hXf : X.leftWinsFirst = true := by rw [outcome_eq_iff] at hnext; exact hnext.1
    have hXs : X.leftWinsSecond = false := by rw [outcome_eq_iff] at hnext; exact hnext.2
    have hlf : (obsDoubleBoxForm + X).leftWinsFirst = true := by
      refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hGfin.add hXfin)).mpr
        ⟨mkPair posInf zeroForm + X, ?_, ?_⟩
      · rw [leftOptions_add_of_isFiniteForm hGfin hXfin]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [obsDoubleBoxForm]))
      · refine (leftWinsSecond_eq_true_iff_of_isFiniteForm
          ((isFiniteForm_mkPair _ _).add hXfin)).mpr fun w hw => ?_
        rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hXfin,
          rightOptions_mkPair] at hw
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
        rcases hw with ⟨_, rfl, rfl⟩ | ⟨xR, hxR, rfl⟩
        · simp [hXf]
        · have hxR_neg : xR ≠ negInf := fun h => hq.2.2 ((isRightCheck_def X).mpr (h ▸ hxR))
          by_cases hxR_pos : xR = posInf
          · subst hxR_pos
            rw [add_posInf ((isFiniteForm_def _).mp (isFiniteForm_mkPair posInf zeroForm)).2]; simp
          · have hxR_fin : xR.IsFiniteForm := (isFiniteForm_def xR).mpr ⟨hxR_pos, hxR_neg⟩
            refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
              ((isFiniteForm_mkPair _ _).add hxR_fin)).mpr ⟨posInf + xR, ?_, ?_⟩
            · rw [leftOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hxR_fin,
                leftOptions_mkPair]
              exact Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
            · rw [posInf_add hxR_neg]; simp
    have hls : (obsDoubleBoxForm + X).leftWinsSecond = false := by
      refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hGfin.add hXfin)).mpr
        ⟨mkPair zeroForm negInf + X, ?_, ?_⟩
      · rw [rightOptions_add_of_isFiniteForm hGfin hXfin]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [obsDoubleBoxForm]))
      · refine (leftWinsFirst_eq_false_iff_of_isFiniteForm
          ((isFiniteForm_mkPair _ _).add hXfin)).mpr fun w hw => ?_
        rw [leftOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hXfin,
          leftOptions_mkPair] at hw
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
        rcases hw with ⟨_, rfl, rfl⟩ | ⟨xL, hxL, rfl⟩
        · simp [hXs]
        · have hxL_pos : xL ≠ posInf := fun h => hq.1.2 ((isLeftCheck_def X).mpr (h ▸ hxL))
          by_cases hxL_neg : xL = negInf
          · subst hxL_neg
            rw [add_negInf ((isFiniteForm_def _).mp (isFiniteForm_mkPair zeroForm negInf)).1]; simp
          · have hxL_fin : xL.IsFiniteForm := (isFiniteForm_def xL).mpr ⟨hxL_pos, hxL_neg⟩
            refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
              ((isFiniteForm_mkPair _ _).add hxL_fin)).mpr ⟨negInf + xL, ?_, ?_⟩
            · rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hxL_fin,
                rightOptions_mkPair]
              exact Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
            · rw [negInf_add hxL_pos]; simp
    rw [outcome_eq_iff]; simp [hlf, hls]
  · have hXf : X.leftWinsFirst = false := by rw [outcome_eq_iff] at hprev; exact hprev.1
    have hXs : X.leftWinsSecond = true := by rw [outcome_eq_iff] at hprev; exact hprev.2
    have hlf : (obsDoubleBoxForm + X).leftWinsFirst = true := by
      refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hGfin.add hXfin)).mpr
        ⟨zeroForm + X, ?_, ?_⟩
      · rw [leftOptions_add_of_isFiniteForm hGfin hXfin]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [obsDoubleBoxForm]))
      · simp [hXs]
    have hls : (obsDoubleBoxForm + X).leftWinsSecond = false := by
      refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hGfin.add hXfin)).mpr
        ⟨zeroForm + X, ?_, ?_⟩
      · rw [rightOptions_add_of_isFiniteForm hGfin hXfin]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [obsDoubleBoxForm]))
      · simp [hXf]
    rw [outcome_eq_iff]; simp [hlf, hls]

private lemma isFiniteForm_distinguishingZeroNegOne : distinguishingZeroNegOne.IsFiniteForm :=
  isFiniteForm_mkPair _ _

/-- Observation (Section 3, line 501): Left wins `(obsDoubleBoxForm + {0 | -1})` playing first. -/
theorem leftWinsFirst_obsDoubleBoxForm_add_zeroNegOne :
    (obsDoubleBoxForm + distinguishingZeroNegOne).leftWinsFirst = true := by
  have hG : obsDoubleBoxForm.IsFiniteForm := isFiniteForm_mk _ _ _ _
  have hX := isFiniteForm_distinguishingZeroNegOne
  refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hG.add hX)).mpr
    ⟨mkPair posInf zeroForm + distinguishingZeroNegOne, ?_, ?_⟩
  · rw [leftOptions_add_of_isFiniteForm hG hX]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [obsDoubleBoxForm]))
  · refine (leftWinsSecond_eq_true_iff_of_isFiniteForm
      ((isFiniteForm_mkPair _ _).add hX)).mpr fun w hw => ?_
    rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hX, rightOptions_mkPair,
      distinguishingZeroNegOne, rightOptions_mkPair] at hw
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
    rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · rw [leftWinsFirst_zeroForm_add]
      refine (leftWinsFirst_eq_true_iff_of_isFiniteForm hX).mpr ⟨zeroForm, ?_, by simp⟩
      rw [distinguishingZeroNegOne, leftOptions_mkPair]; exact Finset.mem_singleton_self _
    · refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
        ((isFiniteForm_mkPair _ _).add isFiniteForm_negOneForm)).mpr
        ⟨posInf + negOneForm, ?_, ?_⟩
      · rw [leftOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) isFiniteForm_negOneForm,
          leftOptions_mkPair]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
      · rw [posInf_add ((isFiniteForm_def _).mp isFiniteForm_negOneForm).2]; simp

private lemma star_add_negOne_leftWinsFirst :
    (starForm + negOneForm).leftWinsFirst = false := by
  refine (leftWinsFirst_eq_false_iff_of_isFiniteForm
    (isFiniteForm_starForm.add isFiniteForm_negOneForm)).mpr fun w hw => ?_
  rw [leftOptions_add_of_isFiniteForm isFiniteForm_starForm isFiniteForm_negOneForm,
    leftOptions_starForm, leftOptions_negOneForm] at hw
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
  rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · simp
  · rw [add_negInf ((isFiniteForm_def _).mp isFiniteForm_starForm).1]; simp

private lemma star_add_zeroNegOne_leftWinsFirst :
    (starForm + distinguishingZeroNegOne).leftWinsFirst = false := by
  have hX := isFiniteForm_distinguishingZeroNegOne
  refine (leftWinsFirst_eq_false_iff_of_isFiniteForm
    (isFiniteForm_starForm.add hX)).mpr fun w hw => ?_
  rw [leftOptions_add_of_isFiniteForm isFiniteForm_starForm hX, leftOptions_starForm,
    distinguishingZeroNegOne, leftOptions_mkPair] at hw
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
  rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · rw [leftWinsSecond_zeroForm_add]
    refine (leftWinsSecond_eq_false_iff_of_isFiniteForm hX).mpr ⟨negOneForm, ?_, ?_⟩
    · rw [distinguishingZeroNegOne, rightOptions_mkPair]; exact Finset.mem_singleton_self _
    · simp
  · simp only [leftWinsSecond_add_zeroForm, leftWinsSecond_starForm]

/-- Observation (Section 3, line 501): Left loses `(starMoonForm + {0 | -1})` playing first. -/
theorem leftWinsFirst_starMoonForm_add_zeroNegOne :
    (starMoonForm + distinguishingZeroNegOne).leftWinsFirst = false := by
  have hG : starMoonForm.IsFiniteForm := isFiniteForm_mk _ _ _ _
  have hX := isFiniteForm_distinguishingZeroNegOne
  refine (leftWinsFirst_eq_false_iff_of_isFiniteForm (hG.add hX)).mpr fun w hw => ?_
  rw [leftOptions_add_of_isFiniteForm hG hX, starMoonForm, leftOptions_mk,
    distinguishingZeroNegOne, leftOptions_mkPair] at hw
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with ⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
      ((isFiniteForm_mkPair _ _).add hX)).mpr ⟨starForm + distinguishingZeroNegOne, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hX, rightOptions_mkPair]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
    · exact star_add_zeroNegOne_leftWinsFirst
  · refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
      (isFiniteForm_starForm.add hX)).mpr ⟨starForm + negOneForm, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm isFiniteForm_starForm hX,
        distinguishingZeroNegOne, rightOptions_mkPair]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
    · exact star_add_negOne_leftWinsFirst
  · refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
      (hG.add isFiniteForm_zeroForm)).mpr ⟨mkPair starForm negInf + zeroForm, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm hG isFiniteForm_zeroForm, starMoonForm, rightOptions_mk]
      exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
    · rw [leftWinsFirst_add_zeroForm]
      refine (leftWinsFirst_eq_false_iff_of_isFiniteForm (isFiniteForm_mkPair _ _)).mpr
        fun z hz => ?_
      rw [leftOptions_mkPair, Finset.mem_singleton] at hz; subst hz
      exact leftWinsSecond_starForm

theorem not_gameEquiv_obsDoubleBoxForm_starMoonForm :
    ¬ GameEquiv obsDoubleBoxForm starMoonForm := by
  intro heq
  have hout := gameEquiv_iff_forall_outcome_eq.mp heq distinguishingZeroNegOne
    isFiniteForm_distinguishingZeroNegOne
  have h1 := congrArg Outcome.leftWinsFirst hout
  rw [outcome_leftWinsFirst, outcome_leftWinsFirst,
    leftWinsFirst_obsDoubleBoxForm_add_zeroNegOne,
    leftWinsFirst_starMoonForm_add_zeroNegOne] at h1
  cases h1

/-! ### Observation 3 (line 548): double-box moon vs `{ {∞ | 2}, 0 | {-2 | -∞}, 0 }` -/

/-- The loony literal form $\{\{\infty \mid 2\}, 0 \mid \{-2 \mid \overline{\infty}\}, 0\}$. -/
def twoMoonForm : AffineForm :=
  mk {mkPair posInf (natForm 2), zeroForm} {mkPair (conj (natForm 2)) negInf, zeroForm}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

private theorem isConwayForm_natForm (n : ℕ) : (natForm n).IsConwayForm := by
  induction n with
  | zero => rw [natForm_zero]; exact isConwayForm_zeroForm
  | succ m ih =>
    rw [isConwayForm_def]
    refine ⟨isFiniteForm_natForm (m + 1), fun F hF => ?_⟩
    rw [natForm_succ, follower_mkPair_iff, follower_posInf_iff] at hF
    rcases hF with rfl | hFm | rfl
    · simp only [isCheck_def, isLeftCheck_def, isRightCheck_def,
        leftOptions_mkPair, rightOptions_mkPair, Finset.mem_singleton]
      rintro (h | h)
      · exact ((isFiniteForm_def _).mp (isFiniteForm_natForm m)).1 h.symm
      · exact posInf_ne_negInf h.symm
    · exact ((isConwayForm_def _).mp ih).2 F hFm
    · exact not_isCheck_posInf

private theorem outcome_natForm_succ (n : ℕ) : (natForm (n + 1)).outcome = .left := by
  have hfin := isFiniteForm_natForm (n + 1)
  have hlf : (natForm (n + 1)).leftWinsFirst = true := by
    induction n with
    | zero =>
      refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (isFiniteForm_natForm 1)).mpr
        ⟨zeroForm, by rw [natForm_succ, natForm_zero, leftOptions_mkPair]; simp, by simp⟩
    | succ m _ =>
      refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (isFiniteForm_natForm (m + 2))).mpr
        ⟨natForm (m + 1), by rw [natForm_succ, leftOptions_mkPair]; simp, ?_⟩
      refine (leftWinsSecond_eq_true_iff_of_isFiniteForm (isFiniteForm_natForm (m + 1))).mpr
        fun y hy => ?_
      rw [natForm_succ, rightOptions_mkPair, Finset.mem_singleton] at hy; subst hy; simp
  have hls : (natForm (n + 1)).leftWinsSecond = true :=
    (leftWinsSecond_eq_true_iff_of_isFiniteForm hfin).mpr fun y hy => by
      rw [natForm_succ, rightOptions_mkPair, Finset.mem_singleton] at hy; subst hy; simp
  rw [outcome_eq_iff, Outcome.leftWinsFirst_left, Outcome.leftWinsSecond_left]
  exact ⟨hlf, hls⟩

private lemma natForm_one_eq_oneForm : natForm 1 = oneForm := by
  rw [natForm_succ, natForm_zero, oneForm_def]

/-- Observation (Section 3, line 548): `twoMoonForm` is loony in $\mathbb{Np}^\infty$. -/
theorem isLoony_twoMoonForm : twoMoonForm.IsLoony := by
  intro X hXq hXo
  have hq := (isQuiet_def X).mp hXq
  have hXfin : X.IsFiniteForm := (isFiniteForm_def X).mpr ⟨hq.1.1, hq.2.1⟩
  have hGfin : twoMoonForm.IsFiniteForm := isFiniteForm_mk _ _ _ _
  have h2ge : GameGE (natForm 2) zeroForm :=
    gameGE_zeroForm_iff.mpr (.inl (outcome_natForm_succ 1))
  have hneg2le : GameGE zeroForm (conj (natForm 2)) := by
    rw [← gameGE_conj_iff, conj_zeroForm, conj_conj]; exact h2ge
  rcases hXo with hnext | hprev
  · have hXf : X.leftWinsFirst = true := by rw [outcome_eq_iff] at hnext; exact hnext.1
    have hXs : X.leftWinsSecond = false := by rw [outcome_eq_iff] at hnext; exact hnext.2
    have h2X : (natForm 2 + X).leftWinsFirst = true := by
      have hle := h2ge X hXfin
      rw [outcome_zeroForm_add, outcome_le_outcome_iff] at hle
      exact hle.1 hXf
    have hneg2X : (conj (natForm 2) + X).leftWinsSecond = false := by
      have hle := hneg2le X hXfin
      rw [outcome_zeroForm_add, outcome_le_outcome_iff] at hle
      by_contra htr
      have htrue : (conj (natForm 2) + X).leftWinsSecond = true := by
        cases h : (conj (natForm 2) + X).leftWinsSecond <;> simp_all
      have := hle.2 htrue
      rw [this] at hXs; cases hXs
    have hlf : (twoMoonForm + X).leftWinsFirst = true := by
      refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hGfin.add hXfin)).mpr
        ⟨mkPair posInf (natForm 2) + X, ?_, ?_⟩
      · rw [leftOptions_add_of_isFiniteForm hGfin hXfin]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [twoMoonForm]))
      · refine (leftWinsSecond_eq_true_iff_of_isFiniteForm
          ((isFiniteForm_mkPair _ _).add hXfin)).mpr fun w hw => ?_
        rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hXfin,
          rightOptions_mkPair] at hw
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
        rcases hw with ⟨_, rfl, rfl⟩ | ⟨xR, hxR, rfl⟩
        · exact h2X
        · have hxR_neg : xR ≠ negInf := fun h => hq.2.2 ((isRightCheck_def X).mpr (h ▸ hxR))
          by_cases hxR_pos : xR = posInf
          · subst hxR_pos
            rw [add_posInf ((isFiniteForm_def _).mp (isFiniteForm_mkPair _ _)).2]; simp
          · have hxR_fin : xR.IsFiniteForm := (isFiniteForm_def xR).mpr ⟨hxR_pos, hxR_neg⟩
            refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
              ((isFiniteForm_mkPair _ _).add hxR_fin)).mpr ⟨posInf + xR, ?_, ?_⟩
            · rw [leftOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hxR_fin,
                leftOptions_mkPair]
              exact Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
            · rw [posInf_add hxR_neg]; simp
    have hls : (twoMoonForm + X).leftWinsSecond = false := by
      refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hGfin.add hXfin)).mpr
        ⟨mkPair (conj (natForm 2)) negInf + X, ?_, ?_⟩
      · rw [rightOptions_add_of_isFiniteForm hGfin hXfin]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [twoMoonForm]))
      · refine (leftWinsFirst_eq_false_iff_of_isFiniteForm
          ((isFiniteForm_mkPair _ _).add hXfin)).mpr fun w hw => ?_
        rw [leftOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hXfin,
          leftOptions_mkPair] at hw
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
        rcases hw with ⟨_, rfl, rfl⟩ | ⟨xL, hxL, rfl⟩
        · exact hneg2X
        · have hxL_pos : xL ≠ posInf := fun h => hq.1.2 ((isLeftCheck_def X).mpr (h ▸ hxL))
          by_cases hxL_neg : xL = negInf
          · subst hxL_neg
            rw [add_negInf ((isFiniteForm_def _).mp (isFiniteForm_mkPair _ _)).1]; simp
          · have hxL_fin : xL.IsFiniteForm := (isFiniteForm_def xL).mpr ⟨hxL_pos, hxL_neg⟩
            refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
              ((isFiniteForm_mkPair _ _).add hxL_fin)).mpr ⟨negInf + xL, ?_, ?_⟩
            · rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hxL_fin,
                rightOptions_mkPair]
              exact Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
            · rw [negInf_add hxL_pos]; simp
    rw [outcome_eq_iff]; simp [hlf, hls]
  · have hXf : X.leftWinsFirst = false := by rw [outcome_eq_iff] at hprev; exact hprev.1
    have hXs : X.leftWinsSecond = true := by rw [outcome_eq_iff] at hprev; exact hprev.2
    have hlf : (twoMoonForm + X).leftWinsFirst = true := by
      refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hGfin.add hXfin)).mpr
        ⟨zeroForm + X, ?_, ?_⟩
      · rw [leftOptions_add_of_isFiniteForm hGfin hXfin]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [twoMoonForm]))
      · simp [hXs]
    have hls : (twoMoonForm + X).leftWinsSecond = false := by
      refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hGfin.add hXfin)).mpr
        ⟨zeroForm + X, ?_, ?_⟩
      · rw [rightOptions_add_of_isFiniteForm hGfin hXfin]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [twoMoonForm]))
      · simp [hXf]
    rw [outcome_eq_iff]; simp [hlf, hls]

theorem obsDoubleBoxForm_impartialEquiv_twoMoonForm :
    ImpartialEquiv obsDoubleBoxForm twoMoonForm :=
  loony_impartialEquiv isLoony_obsDoubleBoxForm isLoony_twoMoonForm

/-- Observation (Section 3, line 548): Left loses `(obsDoubleBoxForm - 1)` playing first. -/
theorem leftWinsFirst_obsDoubleBoxForm_add_negOneForm :
    (obsDoubleBoxForm + negOneForm).leftWinsFirst = false := by
  have hG : obsDoubleBoxForm.IsFiniteForm := isFiniteForm_mk _ _ _ _
  have hlo : obsDoubleBoxForm.leftOptions = {mkPair posInf zeroForm, zeroForm} := by
    rw [obsDoubleBoxForm, leftOptions_mk]
  refine (leftWinsFirst_eq_false_iff_of_isFiniteForm (hG.add isFiniteForm_negOneForm)).mpr
    fun w hw => ?_
  rw [leftOptions_add_of_isFiniteForm hG isFiniteForm_negOneForm, hlo, leftOptions_negOneForm]
    at hw
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with ⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
      ((isFiniteForm_mkPair _ _).add isFiniteForm_negOneForm)).mpr
      ⟨zeroForm + negOneForm, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) isFiniteForm_negOneForm,
        rightOptions_mkPair]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
    · simp
  · simp
  · rw [add_negInf ((isFiniteForm_def _).mp hG).1]; simp

/-- Observation (Section 3, line 548): Left wins `(twoMoonForm - 1)` playing first. -/
theorem leftWinsFirst_twoMoonForm_add_negOneForm :
    (twoMoonForm + negOneForm).leftWinsFirst = true := by
  have hG : twoMoonForm.IsFiniteForm := isFiniteForm_mk _ _ _ _
  refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hG.add isFiniteForm_negOneForm)).mpr
    ⟨mkPair posInf (natForm 2) + negOneForm, ?_, ?_⟩
  · rw [leftOptions_add_of_isFiniteForm hG isFiniteForm_negOneForm]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [twoMoonForm]))
  · refine (leftWinsSecond_eq_true_iff_of_isFiniteForm
      ((isFiniteForm_mkPair _ _).add isFiniteForm_negOneForm)).mpr fun w hw => ?_
    rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) isFiniteForm_negOneForm,
      rightOptions_mkPair, rightOptions_negOneForm] at hw
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
    rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · have h1 : GameEquiv (oneForm + conj oneForm) zeroForm :=
        (natForm_one_eq_oneForm ▸ isConwayForm_natForm 1).add_conj_gameEquiv_zero
      have h1' : GameEquiv (oneForm + negOneForm) zeroForm := by rwa [conj_oneForm] at h1
      have h2gt1 : (natForm 2 + conj oneForm).outcome = .left := by
        have hgf : (natForm 2 + conj oneForm).IsFiniteForm :=
          (isFiniteForm_natForm 2).add (isFiniteForm_conj.mpr isFiniteForm_oneForm)
        have hlf : (natForm 2 + conj oneForm).leftWinsFirst = true := by
          refine (leftWinsFirst_eq_true_iff_of_isFiniteForm hgf).mpr
            ⟨oneForm + conj oneForm, ?_, ?_⟩
          · rw [leftOptions_add_of_isFiniteForm (isFiniteForm_natForm 2)
              (isFiniteForm_conj.mpr isFiniteForm_oneForm), natForm_succ, leftOptions_mkPair,
              natForm_one_eq_oneForm]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
          · have hp := gameEquiv_zeroForm_iff.mp h1
            rw [outcome_eq_iff] at hp; exact hp.2
        have hls : (natForm 2 + conj oneForm).leftWinsSecond = true := by
          refine (leftWinsSecond_eq_true_iff_of_isFiniteForm hgf).mpr fun z hz => ?_
          rw [rightOptions_add_of_isFiniteForm (isFiniteForm_natForm 2)
            (isFiniteForm_conj.mpr isFiniteForm_oneForm), natForm_succ,
            rightOptions_mkPair, rightOptions_conj, leftOptions_oneForm] at hz
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, exists_eq_left]
            at hz
          rcases hz with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
          · rw [posInf_add ((isFiniteForm_def _).mp
              (isFiniteForm_conj.mpr isFiniteForm_oneForm)).2]; simp
          · rw [conj_zeroForm, leftWinsFirst_add_zeroForm, ← natForm_succ 1]
            have ho := outcome_natForm_succ 1
            rw [outcome_eq_iff] at ho; exact ho.1
        rw [outcome_eq_iff, Outcome.leftWinsFirst_left, Outcome.leftWinsSecond_left]
        exact ⟨hlf, hls⟩
      have hstep : GameGE (natForm 2) oneForm :=
        (natForm_one_eq_oneForm ▸ (isConwayForm_natForm 1).isConwayGame).gameGE_iff_outcome_add_conj
          |>.mpr (.inl h2gt1)
      have hge0 : GameGE (natForm 2 + negOneForm) zeroForm :=
        (hstep.add_right isFiniteForm_negOneForm).trans h1'.1
      rcases gameGE_zeroForm_iff.mp hge0 with h | h <;> rw [outcome_eq_iff] at h
      · exact h.1
      · exfalso
        have hp := gameEquiv_zeroForm_iff.mp h1'
        rw [outcome_eq_iff] at hp
        have ho2 : (natForm 2 + negOneForm).leftWinsFirst = true := by
          refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
            ((isFiniteForm_natForm 2).add isFiniteForm_negOneForm)).mpr
            ⟨oneForm + negOneForm, ?_, hp.2⟩
          rw [leftOptions_add_of_isFiniteForm (isFiniteForm_natForm 2) isFiniteForm_negOneForm,
            natForm_succ, leftOptions_mkPair, natForm_one_eq_oneForm]
          exact Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
        rw [ho2] at h; cases h.1
    · rw [leftWinsFirst_add_zeroForm]
      refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (isFiniteForm_mkPair _ _)).mpr
        ⟨posInf, by simp, by simp⟩

theorem not_gameEquiv_obsDoubleBoxForm_twoMoonForm :
    ¬ GameEquiv obsDoubleBoxForm twoMoonForm := by
  intro heq
  have hout := gameEquiv_iff_forall_outcome_eq.mp heq negOneForm isFiniteForm_negOneForm
  have h1 := congrArg Outcome.leftWinsFirst hout
  rw [outcome_leftWinsFirst, outcome_leftWinsFirst,
    leftWinsFirst_obsDoubleBoxForm_add_negOneForm,
    leftWinsFirst_twoMoonForm_add_negOneForm] at h1
  cases h1

/-! ### Immediate & protected nimber sets for $\moon$ and `obsDoubleBoxForm` (lines 556, 568) -/

theorem moonForm_immediate : moonForm.immediateNimberIndices = ∅ := by
  ext k
  simp only [mem_immediateNimberIndices, leftOptions_moonForm, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  rintro ⟨x, rfl, hximp, _⟩
  exact ((isFiniteForm_def posInf).mp hximp.isFiniteForm).1 rfl

theorem moonForm_protected : moonForm.protectedNimberIndices = Set.univ := by
  ext k; simp [mem_protectedNimberIndices_of_isLeftCheck (show moonForm.IsLeftCheck by
    simp [isLeftCheck_def])]

theorem obsDoubleBoxForm_immediate : obsDoubleBoxForm.immediateNimberIndices = {0} := by
  ext k; simp only [mem_immediateNimberIndices, obsDoubleBoxForm, leftOptions_mk,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl, hximp, hxp⟩
    · exfalso
      have hsym := hximp.isSymmetric.rightOptions_eq
      have hmem : conj posInf ∈ (mkPair posInf zeroForm).rightOptions := by
        rw [hsym]; exact Finset.mem_image_of_mem _ (by simp)
      rw [conj_posInf, rightOptions_mkPair, Finset.mem_singleton] at hmem
      exact ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).2 hmem.symm
    · rw [← nimber_zero] at hxp
      by_contra hne
      rw [outcome_nimber_add_nimber_of_ne (Ne.symm hne)] at hxp; cases hxp
  · rintro rfl
    exact ⟨zeroForm, .inr rfl, isAffineImpartial_zeroForm,
      by rw [← nimber_zero]; exact outcome_nimber_add_nimber 0⟩

theorem obsDoubleBoxForm_protected : obsDoubleBoxForm.protectedNimberIndices = {k : ℕ | k ≠ 0} := by
  have hnlc : ¬ obsDoubleBoxForm.IsLeftCheck := by
    simp only [isLeftCheck_def, obsDoubleBoxForm, leftOptions_mk, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨(mkPair_ne_posInf' _ _).symm,
      ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).1.symm⟩
  ext k
  rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨gL, hgL, hgLc, hleft⟩
    rw [obsDoubleBoxForm, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hgL
    rcases hgL with rfl | rfl
    · rw [mkPair_posInf_add_nimber_outcome_left_iff isAffineImpartial_zeroForm k] at hleft
      rintro rfl
      exact hleft
        (by rw [nimber_zero]; exact (outcome_add_zeroForm zeroForm).trans outcome_zeroForm)
    · exact absurd hgLc (by simp [isLeftCheck_def])
  · intro hne
    refine ⟨mkPair posInf zeroForm, by simp [obsDoubleBoxForm], by simp [isLeftCheck_def], ?_⟩
    rw [mkPair_posInf_add_nimber_outcome_left_iff isAffineImpartial_zeroForm k,
      ← nimber_zero, outcome_nimber_add_nimber_of_ne (Ne.symm hne)]
    decide

/-! ### Examples 4 & 5: Protected nimbers and manoeuvrable forms (lines 572–590) -/

private def protCL : AffineForm :=
  mk {posInf} {mkPair starForm negInf, zeroForm}
    (Finset.singleton_nonempty _) (Finset.insert_nonempty _ _)

private def protCR : AffineForm :=
  mk {zeroForm, mkPair posInf starForm} {negInf}
    (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)

/-- Section 3 example (line 573): $G$ with Left options $0$, $*2$, and
$\{\infty \mid \{* \mid \overline{\infty}\}, 0\}$, so $S_G = \{0, *2\}$ and $P_G = \{*\}$. -/
def protExampleForm : AffineForm :=
  mk {zeroForm, nimber 2, protCL} {zeroForm, nimber 2, protCR}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

theorem protExampleForm_isAffineImpartial : protExampleForm.IsAffineImpartial := by
  have hc_conj : conj protCL = protCR := by
    rw [protCL, protCR, conj_mk, mk_eq_mk]
    refine ⟨?_, by simp⟩
    rw [Finset.image_insert, Finset.image_singleton, conj_mkPair, conj_starForm, conj_negInf,
      conj_zeroForm, Finset.pair_comm]
  have hsym : protExampleForm.IsSymmetric := by
    refine ⟨isFiniteForm_mk _ _ _ _, ?_⟩
    rw [protExampleForm, leftOptions_mk, rightOptions_mk]
    simp [Finset.image_insert, Finset.image_singleton, conj_zeroForm, conj_nimber, hc_conj]
  refine ⟨hsym, fun F hF hFq => ?_⟩
  rw [protExampleForm, follower_mk_iff] at hF
  rcases hF with rfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
  · exact hsym
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact isAffineImpartial_zeroForm.2 F hFy hFq
    · exact (isAffineImpartial_nimber 2).2 F hFy hFq
    · rw [protCL, follower_mk_iff] at hFy
      rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
      · exact absurd (by simp [isLeftCheck_def]) hFq.1.2
      · rw [Finset.mem_singleton] at hu; subst hu
        rw [follower_posInf_iff] at hFu; exact absurd hFu hFq.1.1
      · rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · rw [mkPair_def, follower_mk_iff] at hFu
          rcases hFu with rfl | ⟨v, hv, hFv⟩ | ⟨v, hv, hFv⟩
          · exact absurd (by simp [isRightCheck_def]) hFq.2.2
          · rw [Finset.mem_singleton] at hv; subst hv
            rw [starForm_eq_nimber_one] at hFv; exact (isAffineImpartial_nimber 1).2 F hFv hFq
          · rw [Finset.mem_singleton] at hv; subst hv
            rw [follower_negInf_iff] at hFv; exact absurd hFv hFq.2.1
        · exact isAffineImpartial_zeroForm.2 F hFu hFq
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact isAffineImpartial_zeroForm.2 F hFy hFq
    · exact (isAffineImpartial_nimber 2).2 F hFy hFq
    · rw [protCR, follower_mk_iff] at hFy
      rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
      · exact absurd (by simp [isRightCheck_def]) hFq.2.2
      · rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact isAffineImpartial_zeroForm.2 F hFu hFq
        · rw [mkPair_def, follower_mk_iff] at hFu
          rcases hFu with rfl | ⟨v, hv, hFv⟩ | ⟨v, hv, hFv⟩
          · exact absurd (by simp [isLeftCheck_def]) hFq.1.2
          · rw [Finset.mem_singleton] at hv; subst hv
            rw [follower_posInf_iff] at hFv; exact absurd hFv hFq.1.1
          · rw [Finset.mem_singleton] at hv; subst hv
            rw [starForm_eq_nimber_one] at hFv; exact (isAffineImpartial_nimber 1).2 F hFv hFq
      · rw [Finset.mem_singleton] at hu; subst hu
        rw [follower_negInf_iff] at hFu; exact absurd hFu hFq.2.1

theorem protExampleForm_immediate : protExampleForm.immediateNimberIndices = {0, 2} := by
  ext k; simp only [mem_immediateNimberIndices, protExampleForm, leftOptions_mk,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl | rfl, hximp, hxp⟩
    · rw [← nimber_zero] at hxp
      by_contra hne
      have h0k : 0 ≠ k := fun h => hne (.inl h.symm)
      rw [outcome_nimber_add_nimber_of_ne h0k] at hxp; cases hxp
    · by_contra hne
      have h2k : 2 ≠ k := fun h => hne (.inr h.symm)
      rw [outcome_nimber_add_nimber_of_ne h2k] at hxp; cases hxp
    · exfalso
      have hsym_eq := hximp.isSymmetric.rightOptions_eq
      have hmem : conj posInf ∈ protCL.rightOptions := by
        rw [hsym_eq]; exact Finset.mem_image_of_mem _ (by simp [protCL])
      rw [conj_posInf, protCL, rightOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact ((isFiniteForm_def (mkPair starForm negInf)).mp
          (isFiniteForm_mkPair _ _)).2 h.symm
      · exact ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).2 h.symm
  · rintro (rfl | rfl)
    · exact ⟨zeroForm, .inl rfl, isAffineImpartial_zeroForm,
        by rw [← nimber_zero]; exact outcome_nimber_add_nimber 0⟩
    · exact ⟨nimber 2, .inr (.inl rfl), isAffineImpartial_nimber 2, outcome_nimber_add_nimber 2⟩

theorem protExampleForm_protected : protExampleForm.protectedNimberIndices = {1} := by
  have hnlc : ¬ protExampleForm.IsLeftCheck := by
    simp only [isLeftCheck_def, protExampleForm, leftOptions_mk, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨((isFiniteForm_def _).mp isFiniteForm_zeroForm).1.symm,
      ((isFiniteForm_def _).mp (isFiniteForm_nimber 2)).1.symm,
      (mk_ne_posInf _ _ _ _).symm⟩
  ext k
  rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨gL, hgL, hgLc, hleft⟩
    rw [protExampleForm, leftOptions_mk, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hgL
    rcases hgL with rfl | rfl | rfl
    · exact absurd hgLc (by simp [isLeftCheck_def])
    · exfalso
      rw [isLeftCheck_def, leftOptions_nimber_succ, Finset.mem_image] at hgLc
      obtain ⟨j, _, hj⟩ := hgLc
      exact ((isFiniteForm_def (nimber j)).mp (isFiniteForm_nimber j)).1 hj
    · have hcL_fin : protCL.IsFiniteForm := isFiniteForm_mk _ _ _ _
      have hN := isFiniteForm_nimber k
      have hls : (protCL + nimber k).leftWinsSecond = true := by
        rw [outcome_eq_iff] at hleft; exact hleft.2
      have h0 := (leftWinsSecond_eq_true_iff_of_isFiniteForm (hcL_fin.add hN)).mp hls
        (zeroForm + nimber k) (by
          rw [rightOptions_add_of_isFiniteForm hcL_fin hN]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [protCL])))
      rw [leftWinsFirst_zeroForm_add] at h0
      have hk_ne0 : k ≠ 0 := by rintro rfl; simp [nimber_zero] at h0
      have hsn := (leftWinsSecond_eq_true_iff_of_isFiniteForm (hcL_fin.add hN)).mp hls
        (mkPair starForm negInf + nimber k) (by
          rw [rightOptions_add_of_isFiniteForm hcL_fin hN]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [protCL])))
      by_contra hk1
      have hsn_f : (mkPair starForm negInf + nimber k).leftWinsFirst = false := by
        refine (leftWinsFirst_eq_false_iff_of_isFiniteForm
          ((isFiniteForm_mkPair _ _).add hN)).mpr fun w hw => ?_
        rw [leftOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hN,
          leftOptions_mkPair] at hw
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
        rcases hw with ⟨_, rfl, rfl⟩ | ⟨kL, hkL, rfl⟩
        · rw [starForm_eq_nimber_one]
          have ho := outcome_nimber_add_nimber_of_ne (Ne.symm hk1)
          rw [outcome_eq_iff] at ho; exact ho.2
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
          rw [leftOptions_nimber_succ, Finset.mem_image] at hkL
          obtain ⟨i, _, rfl⟩ := hkL
          refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
            ((isFiniteForm_mkPair _ _).add (isFiniteForm_nimber i))).mpr
            ⟨negInf + nimber i, ?_, ?_⟩
          · rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) (isFiniteForm_nimber i),
              rightOptions_mkPair]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
          · rw [negInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber i)).1]; simp
      rw [hsn_f] at hsn; cases hsn
  · rintro rfl
    refine ⟨protCL, by simp [protExampleForm], by simp [isLeftCheck_def, protCL], ?_⟩
    have hcL_fin : protCL.IsFiniteForm := isFiniteForm_mk _ _ _ _
    have h1 := isFiniteForm_nimber 1
    have hlf : (protCL + nimber 1).leftWinsFirst = true :=
      (leftWinsFirst_eq_true_iff_of_isFiniteForm (hcL_fin.add h1)).mpr ⟨posInf + nimber 1, by
        rw [leftOptions_add_of_isFiniteForm hcL_fin h1]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [protCL])),
        by rw [posInf_add ((isFiniteForm_def _).mp h1).2]; simp⟩
    have hls : (protCL + nimber 1).leftWinsSecond = true := by
      refine (leftWinsSecond_eq_true_iff_of_isFiniteForm (hcL_fin.add h1)).mpr fun w hw => ?_
      rw [rightOptions_add_of_isFiniteForm hcL_fin h1] at hw
      simp only [Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨cR, hcR, rfl⟩ | ⟨kR, hkR, rfl⟩
      · rw [protCL, rightOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hcR
        rcases hcR with rfl | rfl
        · refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
            ((isFiniteForm_mkPair _ _).add h1)).mpr ⟨starForm + nimber 1, ?_, ?_⟩
          · rw [leftOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) h1, leftOptions_mkPair]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
          · rw [starForm_eq_nimber_one]
            have ho := outcome_nimber_add_nimber 1
            rw [outcome_eq_iff] at ho; exact ho.2
        · rw [leftWinsFirst_zeroForm_add]
          have ho := outcome_nimber_add_nimber_of_ne (show (1 : ℕ) ≠ 0 by omega)
          rw [nimber_zero, outcome_add_zeroForm, outcome_eq_iff] at ho; exact ho.1
      · rw [rightOptions_nimber_succ, Finset.mem_image] at hkR
        obtain ⟨i, hi, rfl⟩ := hkR
        have hi0 : i = 0 := by have := Finset.mem_range.mp hi; omega
        subst hi0
        refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
          (hcL_fin.add (isFiniteForm_nimber 0))).mpr ⟨posInf + nimber 0, ?_, ?_⟩
        · rw [leftOptions_add_of_isFiniteForm hcL_fin (isFiniteForm_nimber 0)]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [protCL]))
        · rw [posInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber 0)).2]; simp
    rw [outcome_eq_iff, Outcome.leftWinsFirst_left, Outcome.leftWinsSecond_left]
    exact ⟨hlf, hls⟩

private def manYL : AffineForm :=
  mk {zeroForm, nimber 4} {negInf} (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)

private def manYR : AffineForm :=
  mk {posInf} {zeroForm, nimber 4} (Finset.singleton_nonempty _) (Finset.insert_nonempty _ _)

private def manCL : AffineForm :=
  mk {posInf} {manYL, zeroForm} (Finset.singleton_nonempty _) (Finset.insert_nonempty _ _)

private def manCR : AffineForm :=
  mk {zeroForm, manYR} {negInf} (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)

/-- Section 3 example (line 589): manoeuvrable form
$G = \{*2, \{\infty \mid \{0, *4 \mid \overline{\infty}\}, 0\} \mid
*2, \{0, \{\infty \mid 0, *4\} \mid \overline{\infty}\}\}$. -/
def manoeuvrableExampleForm : AffineForm :=
  mk {nimber 2, manCL} {nimber 2, manCR}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

theorem manoeuvrableExampleForm_isManoeuvrable : manoeuvrableExampleForm.IsManoeuvrable := by
  have hy_conj : conj manYL = manYR := by
    rw [manYL, manYR, conj_mk, mk_eq_mk]
    exact ⟨by simp, by simp [Finset.image_insert, Finset.image_singleton]⟩
  have hc_conj : conj manCL = manCR := by
    rw [manCL, manCR, conj_mk, mk_eq_mk]
    refine ⟨?_, by simp⟩
    rw [Finset.image_insert, Finset.image_singleton, hy_conj, conj_zeroForm, Finset.pair_comm]
  have hsym : manoeuvrableExampleForm.IsSymmetric := by
    refine ⟨isFiniteForm_mk _ _ _ _, ?_⟩
    rw [manoeuvrableExampleForm, leftOptions_mk, rightOptions_mk]
    simp [Finset.image_insert, Finset.image_singleton, conj_nimber, hc_conj]
  have himp : manoeuvrableExampleForm.IsAffineImpartial := by
    refine ⟨hsym, fun F hF hFq => ?_⟩
    rw [manoeuvrableExampleForm, follower_mk_iff] at hF
    rcases hF with rfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
    · exact hsym
    · rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (isAffineImpartial_nimber 2).2 F hFy hFq
      · rw [manCL, follower_mk_iff] at hFy
        rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
        · exact absurd (by simp [isLeftCheck_def]) hFq.1.2
        · rw [Finset.mem_singleton] at hu; subst hu
          rw [follower_posInf_iff] at hFu; exact absurd hFu hFq.1.1
        · rw [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · rw [manYL, follower_mk_iff] at hFu
            rcases hFu with rfl | ⟨v, hv, hFv⟩ | ⟨v, hv, hFv⟩
            · exact absurd (by simp [isRightCheck_def]) hFq.2.2
            · rw [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact isAffineImpartial_zeroForm.2 F hFv hFq
              · exact (isAffineImpartial_nimber 4).2 F hFv hFq
            · rw [Finset.mem_singleton] at hv; subst hv
              rw [follower_negInf_iff] at hFv; exact absurd hFv hFq.2.1
          · exact isAffineImpartial_zeroForm.2 F hFu hFq
    · rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (isAffineImpartial_nimber 2).2 F hFy hFq
      · rw [manCR, follower_mk_iff] at hFy
        rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
        · exact absurd (by simp [isRightCheck_def]) hFq.2.2
        · rw [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact isAffineImpartial_zeroForm.2 F hFu hFq
          · rw [manYR, follower_mk_iff] at hFu
            rcases hFu with rfl | ⟨v, hv, hFv⟩ | ⟨v, hv, hFv⟩
            · exact absurd (by simp [isLeftCheck_def]) hFq.1.2
            · rw [Finset.mem_singleton] at hv; subst hv
              rw [follower_posInf_iff] at hFv; exact absurd hFv hFq.1.1
            · rw [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact isAffineImpartial_zeroForm.2 F hFv hFq
              · exact (isAffineImpartial_nimber 4).2 F hFv hFq
        · rw [Finset.mem_singleton] at hu; subst hu
          rw [follower_negInf_iff] at hFu; exact absurd hFu hFq.2.1
  have hq : manoeuvrableExampleForm.IsQuiet :=
    himp.isQuiet_iff_not_isLeftCheck.mpr (by
      simp only [isLeftCheck_def, manoeuvrableExampleForm, leftOptions_mk, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨((isFiniteForm_def _).mp (isFiniteForm_nimber 2)).1.symm,
        (mk_ne_posInf _ _ _ _).symm⟩)
  rw [isManoeuvrable_def]
  refine ⟨himp, hq, fun x hx => ?_⟩
  rw [manoeuvrableExampleForm, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact .immediate_nimber (isAffineImpartial_nimber 2) (outcome_nimber_add_nimber 2)
  · refine .step (y := manYL) (by simp [manCL]) (by simp [isRightCheck_def, manYL]) fun z hz => ?_
    rw [manYL, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact .immediate_nimber isAffineImpartial_zeroForm
        (by rw [← nimber_zero]; exact outcome_nimber_add_nimber 0)
    · exact .immediate_nimber (isAffineImpartial_nimber 4) (outcome_nimber_add_nimber 4)

/-! ### Observation 6 (line 650): `{ *, {∞ | *} | *, {* | -∞} }` -/

/-- Section 3 observation (line 651):
$G = \{*, \{\infty \mid *\} \mid *, \{* \mid \overline{\infty}\}\}$ is impartial-loony
($G =_{\mathbb{Im}^\infty} \moon$), yet not loony modulo $\mathbb{Np}^\infty$. -/
def nonLoonyMoonExampleForm : AffineForm :=
  mk {starForm, mkPair posInf starForm} {starForm, mkPair starForm negInf}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

theorem nonLoonyMoonExampleForm_isAffineImpartial :
    nonLoonyMoonExampleForm.IsAffineImpartial := by
  simpa [nonLoonyMoonExampleForm, starForm_eq_nimber_one, Finset.pair_comm] using
    isAffineImpartial_mk_check_quiet (isAffineImpartial_nimber 1) (isAffineImpartial_nimber 1)

theorem nonLoonyMoonExampleForm_impartialEquiv_moon :
    ImpartialEquiv nonLoonyMoonExampleForm moonForm := by
  simpa [nonLoonyMoonExampleForm, starForm_eq_nimber_one, Finset.pair_comm] using
    mk_check_nimber_impartialEquiv_moon 1

/-- Observation (Section 3, line 651): `nonLoonyMoonExampleForm` is not loony modulo
$\mathbb{Np}^\infty$, witnessed by the quiet game $X = \{0 \mid -1\} \in \mathscr{N}$. -/
theorem not_isLoony_nonLoonyMoonExampleForm : ¬ nonLoonyMoonExampleForm.IsLoony := by
  intro hloo
  have hXq : distinguishingZeroNegOne.IsQuiet := by
    refine ⟨⟨((isFiniteForm_def _).mp isFiniteForm_distinguishingZeroNegOne).1, ?_⟩,
      ⟨((isFiniteForm_def _).mp isFiniteForm_distinguishingZeroNegOne).2, ?_⟩⟩
    · simp [isLeftCheck_def, distinguishingZeroNegOne,
        ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).1.symm]
    · simp [isRightCheck_def, distinguishingZeroNegOne,
        ((isFiniteForm_def negOneForm).mp isFiniteForm_negOneForm).2.symm]
  have hXo : distinguishingZeroNegOne.outcome = .next := by
    have hX := isFiniteForm_distinguishingZeroNegOne
    have hlf : distinguishingZeroNegOne.leftWinsFirst = true :=
      (leftWinsFirst_eq_true_iff_of_isFiniteForm hX).mpr ⟨zeroForm, by
        simp [distinguishingZeroNegOne], by simp⟩
    have hls : distinguishingZeroNegOne.leftWinsSecond = false :=
      (leftWinsSecond_eq_false_iff_of_isFiniteForm hX).mpr ⟨negOneForm, by
        simp [distinguishingZeroNegOne], by simp⟩
    rw [outcome_eq_iff]; simp [hlf, hls]
  have hnext := hloo distinguishingZeroNegOne hXq (.inl hXo)
  have heq : nonLoonyMoonExampleForm = starMoonForm := by
    rw [nonLoonyMoonExampleForm, starMoonForm, mk_eq_mk]
    exact ⟨Finset.pair_comm _ _, Finset.pair_comm _ _⟩
  rw [heq] at hnext
  have hlf := (outcome_eq_iff.mp hnext).1
  rw [leftWinsFirst_starMoonForm_add_zeroNegOne] at hlf
  cases hlf

end AffineForm

end Papers.arxiv_2101_11699
