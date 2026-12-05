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

public import Papers.arxiv_2101_11699.Nimstring

/-!
# Section 1.1 and Section 4 Concrete Nimstring Positions

Formalization of every concrete Nimstring position, literal form, and game value in Section 1.1
("The ruleset Nimstring", Figures 1–2, equation `(1)`) and Section 4 ("Case study: Nimstring",
Figures 6–13, positions `(a)`–`(n)` and `H`) of Urban Larsson, Richard J. Nowakowski, and Carlos P.
Santos, *Impartial games with entailing moves*, arXiv:2101.11699 (v1), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.11699».Nimstring.doubleBoxMoon`, `posLForm`, `posNForm`, and
  `targetNimstringForm`: the literal affine forms from Section 1.1 (`earlymoonform`) and Section 4
  for `(l)`, `(n)`, and `H`, together with their impartial values (`\moon`, `*`, `*`, `*2`) and the
  disjunctive-sum winning check in `G + H`.
- `Papers.«arxiv-2101.11699».Nimstring.boardA` through `boardN`, `fullOneByOneBoard`,
  `doubleBoxBoard`, and `targetBoard`: concrete `Board` realizations of Figures 2 and 6–13 with
  exact evaluations under `Board.toAffineForm`:
  `(a),(b),(c),(d),(e) = 0`, `(f),(g),(h),(i),(j),(k) = \moon`, `(l),(m),(n) = *`, and `H = *2`.
- `Papers.«arxiv-2101.11699».Nimstring.boardF_add_targetBoard_outcome_next` and
  `boardF_carryOn_add_targetBoard_outcome_left`: verification that `G + H ∈ \mathscr{N}` in
  Section 1.1, with the entailing middle bar winning for Left.

## Source correspondence

- Section 1.1 (`sec:nimstringexample`, Figures 1–2, `earlymoonform`) and Section 4 (`sec:nimstring`,
  Figures 6–13, positions `(a)`–`(n)` and `H`) of `arXiv:2101.11699v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11699

namespace Nimstring

open AffineForm

/-! ### Helper lemmas for literal forms and quiet sums -/

private lemma mkPair_ne_posInf (a b : AffineForm) : mkPair a b ≠ posInf :=
  ((isFiniteForm_def (mkPair a b)).mp (isFiniteForm_mkPair a b)).1

private lemma isAffineImpartial_mkPair_check {a : AffineForm} (ha : a.IsAffineImpartial)
    (L : Finset AffineForm) (_hL : L.Nonempty) (hLimp : ∀ x ∈ L, x.IsAffineImpartial) :
    (mk (insert (mkPair posInf a) L) (insert (mkPair a negInf) (L.image conj))
      (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)).IsAffineImpartial := by
  have hsym : (mk (insert (mkPair posInf a) L) (insert (mkPair a negInf) (L.image conj))
      (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)).IsSymmetric := by
    refine ⟨isFiniteForm_mk _ _ _ _, ?_⟩
    rw [leftOptions_mk, rightOptions_mk, Finset.image_insert, conj_mkPair, conj_posInf,
      ha.isSymmetric.conj_eq]
  refine ⟨hsym, fun F hF hFq => ?_⟩
  rw [follower_mk_iff] at hF
  rcases hF with rfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
  · exact hsym
  · rw [Finset.mem_insert] at hy
    rcases hy with rfl | hyL
    · rw [mkPair_def, follower_mk_iff] at hFy
      rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
      · exact absurd (by simp [isLeftCheck_def]) hFq.1.2
      · rw [Finset.mem_singleton] at hu; subst hu
        rw [follower_posInf_iff] at hFu; exact absurd hFu hFq.1.1
      · rw [Finset.mem_singleton] at hu; subst hu; exact ha.2 F hFu hFq
    · exact (hLimp y hyL).2 F hFy hFq
  · rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨y', hy', rfl⟩
    · rw [mkPair_def, follower_mk_iff] at hFy
      rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
      · exact absurd (by simp [isRightCheck_def]) hFq.2.2
      · rw [Finset.mem_singleton] at hu; subst hu; exact ha.2 F hFu hFq
      · rw [Finset.mem_singleton] at hu; subst hu
        rw [follower_negInf_iff] at hFu; exact absurd hFu hFq.2.1
    · rw [(hLimp y' hy').conj_eq] at hFy
      exact (hLimp y' hy').2 F hFy hFq

private lemma checkPair_posInf_add_quiet_outcome_left_iff {y H : AffineForm}
    (hy : y.IsAffineImpartial) (hH : H.IsAffineImpartial) (hHq : H.IsQuiet) :
    (mkPair posInf y + H).outcome = .left ↔ (y + H).outcome ≠ .previous := by
  have hL : (mkPair posInf y).IsFiniteForm := isFiniteForm_mkPair posInf y
  have hHf := hH.isFiniteForm
  have hlf : (mkPair posInf y + H).leftWinsFirst = true :=
    (leftWinsFirst_eq_true_iff_of_isFiniteForm (hL.add hHf)).mpr ⟨posInf + H, by
      rw [leftOptions_add_of_isFiniteForm hL hHf, leftOptions_mkPair]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)),
      by rw [posInf_add ((isFiniteForm_def _).mp hHf).2]; simp⟩
  have hls_iff : (mkPair posInf y + H).leftWinsSecond = true ↔
      (y + H).leftWinsFirst = true := by
    rw [leftWinsSecond_eq_true_iff_of_isFiniteForm (hL.add hHf)]
    constructor
    · intro hall
      exact hall (y + H) (by
        rw [rightOptions_add_of_isFiniteForm hL hHf, rightOptions_mkPair]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)))
    · intro hyf w hw
      rw [rightOptions_add_of_isFiniteForm hL hHf, rightOptions_mkPair] at hw
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨_, rfl, rfl⟩ | ⟨hR, hhR, rfl⟩
      · exact hyf
      · by_cases hRpos : hR = posInf
        · subst hRpos
          rw [add_posInf ((isFiniteForm_def _).mp hL).2]; simp
        · have hRneg : hR ≠ negInf := fun h =>
            ((isQuiet_def H).mp hHq).2.2 ((isRightCheck_def H).mpr (h ▸ hhR))
          have hRfin : hR.IsFiniteForm := (isFiniteForm_def hR).mpr ⟨hRpos, hRneg⟩
          refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hL.add hRfin)).mpr
            ⟨posInf + hR, ?_, ?_⟩
          · rw [leftOptions_add_of_isFiniteForm hL hRfin, leftOptions_mkPair]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
          · rw [posInf_add hRneg]; simp
  have hsym := (hy.isSymmetric.add hH.isSymmetric).outcome_next_or_previous
  rw [outcome_eq_iff, Outcome.leftWinsFirst_left, Outcome.leftWinsSecond_left, hls_iff]
  rcases hsym with hnext | hprev
  · have hwf : (y + H).leftWinsFirst = true := by rw [outcome_eq_iff] at hnext; exact hnext.1
    simp [hlf, hnext, hwf]
  · have hwf : (y + H).leftWinsFirst = false := by rw [outcome_eq_iff] at hprev; exact hprev.1
    simp [hlf, hprev, hwf]

private lemma Board.isQuiet_toAffineForm {rows cols : ℕ} (B : Board rows cols) :
    B.toAffineForm.IsQuiet :=
  B.toAffineForm_isAffineImpartial.isQuiet_iff_not_isLeftCheck.mpr B.not_isLeftCheck_toAffineForm

/-! ### Literal forms of Section 1.1 and Section 4 -/

/-- Section 1.1 (`earlymoonform`, eq. (1)) / Section 4 (f) literal form:
$\{\{\infty \mid 0\}, 0 \mid \{0 \mid \overline{\infty}\}, 0\}$. -/
def doubleBoxMoon : AffineForm :=
  mk {mkPair posInf zeroForm, zeroForm} {mkPair zeroForm negInf, zeroForm}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

theorem doubleBoxMoon_isAffineImpartial : doubleBoxMoon.IsAffineImpartial := by
  have h0 : ({zeroForm} : Finset AffineForm).image conj = {zeroForm} := by simp [conj_zeroForm]
  have heq : doubleBoxMoon =
      mk (insert (mkPair posInf zeroForm) {zeroForm})
        (insert (mkPair zeroForm negInf) (({zeroForm} : Finset AffineForm).image conj))
        (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) := by
    rw [doubleBoxMoon, mk_eq_mk]
    exact ⟨rfl, by rw [h0]⟩
  rw [heq]
  exact isAffineImpartial_mkPair_check isAffineImpartial_zeroForm {zeroForm}
    (Finset.singleton_nonempty _) (fun _ h => by
      rw [Finset.mem_singleton] at h; subst h; exact isAffineImpartial_zeroForm)

theorem doubleBoxMoon_impartialEquiv_moon : doubleBoxMoon.ImpartialEquiv moonForm := by
  have hnlc : ¬ doubleBoxMoon.IsLeftCheck := by
    simp only [isLeftCheck_def, doubleBoxMoon, leftOptions_mk, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨(mkPair_ne_posInf _ _).symm,
      ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).1.symm⟩
  exact impartialEquiv_moon_of_zero_and_check_zero doubleBoxMoon_isAffineImpartial hnlc
    (by simp [doubleBoxMoon]) (by simp [doubleBoxMoon])
    isAffineImpartial_zeroForm isAffineImpartial_zeroForm (fun _ _ => rfl) (fun _ _ => rfl)

/-- Section 4 (l) literal form $l = \{0, \moon, \moon \mid 0, \moon, \moon\}$. -/
def posLForm : AffineForm :=
  mk {zeroForm, moonForm} {zeroForm, moonForm}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

theorem posLForm_isAffineImpartial : posLForm.IsAffineImpartial := by
  have hsym : posLForm.IsSymmetric := by
    refine ⟨isFiniteForm_mk _ _ _ _, ?_⟩
    rw [posLForm, leftOptions_mk, rightOptions_mk]
    simp [Finset.image_insert, Finset.image_singleton, conj_zeroForm, conj_moonForm]
  refine ⟨hsym, fun F hF hFq => ?_⟩
  rw [posLForm, follower_mk_iff] at hF
  rcases hF with rfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
  · exact hsym
  · rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact isAffineImpartial_zeroForm.2 F hFy hFq
    · exact isAffineImpartial_moonForm.2 F hFy hFq
  · rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact isAffineImpartial_zeroForm.2 F hFy hFq
    · exact isAffineImpartial_moonForm.2 F hFy hFq

theorem posLForm_eval :
    posLForm.immediateNimberIndices = {0} ∧ posLForm.protectedNimberIndices = ∅ ∧
      posLForm.ImpartialEquiv (nimber 1) := by
  have hnlc : ¬ posLForm.IsLeftCheck := by
    simp only [isLeftCheck_def, posLForm, leftOptions_mk, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).1.symm,
      ((isFiniteForm_def moonForm).mp isFiniteForm_moonForm).1.symm⟩
  have himm : posLForm.immediateNimberIndices = {0} := by
    ext k; simp only [mem_immediateNimberIndices, posLForm, leftOptions_mk, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl, _, hxp⟩
      · rw [← nimber_zero] at hxp
        by_contra hne
        rw [outcome_nimber_add_nimber_of_ne (Ne.symm hne)] at hxp; cases hxp
      · have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
          (isSymmetric_nimber k).outcome_next_or_previous
        rw [hxp] at hmn; cases hmn
    · rintro rfl
      exact ⟨zeroForm, .inl rfl, isAffineImpartial_zeroForm,
        by rw [← nimber_zero]; exact outcome_nimber_add_nimber 0⟩
  have hprot : posLForm.protectedNimberIndices = ∅ := by
    ext k
    rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨gL, hgL, hgLc, hleft⟩
    rw [posLForm, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hgL
    rcases hgL with rfl | rfl
    · exact absurd hgLc (by simp [isLeftCheck_def])
    · have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
        (isSymmetric_nimber k).outcome_next_or_previous
      rw [hleft] at hmn; cases hmn
  have hexcl : posLForm.nimberExclIndices = ({0} : Set ℕ) := by
    ext k; simp [nimberExclIndices_def, himm, hprot]
  have hne : posLForm.nimberExclIndices ≠ Set.univ := fun huniv => by
    have h1 : 1 ∈ posLForm.nimberExclIndices := huniv ▸ Set.mem_univ 1
    rw [hexcl] at h1; simp at h1
  have hmex := (mexRule_nimber posLForm_isAffineImpartial hne).1
  have hm1 : mexSet posLForm.nimberExclIndices = 1 := by
    rw [hexcl]
    have hex : ∃ n, n ∉ ({0} : Set ℕ) := ⟨1, by simp⟩
    have hnot := mexSet_not_mem_of_exists hex
    have hlt := fun j hj => lt_mexSet_mem_of_exists hex (k := j) hj
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h0 | hgt
    · have : mexSet ({0} : Set ℕ) = 0 := by omega
      rw [this] at hnot; exact hnot rfl
    · have := hlt 1 hgt; simp at this
  rw [hm1] at hmex
  exact ⟨himm, hprot, hmex⟩

/-- Section 4 (n) literal form $n = \{\moon, \moon, \moon, \{\infty \mid *\} \mid
\moon, \moon, \moon, \{* \mid \overline{\infty}\}\}$. -/
def posNForm : AffineForm :=
  mk {mkPair posInf (nimber 1), moonForm} {mkPair (nimber 1) negInf, moonForm}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

theorem posNForm_isAffineImpartial : posNForm.IsAffineImpartial := by
  have hm : ({moonForm} : Finset AffineForm).image conj = {moonForm} := by simp [conj_moonForm]
  have heq : posNForm =
      mk (insert (mkPair posInf (nimber 1)) {moonForm})
        (insert (mkPair (nimber 1) negInf) (({moonForm} : Finset AffineForm).image conj))
        (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) := by
    rw [posNForm, mk_eq_mk]
    exact ⟨rfl, by rw [hm]⟩
  rw [heq]
  exact isAffineImpartial_mkPair_check (isAffineImpartial_nimber 1) {moonForm}
    (Finset.singleton_nonempty _) (fun _ h => by
      rw [Finset.mem_singleton] at h; subst h; exact isAffineImpartial_moonForm)

theorem posNForm_eval :
    posNForm.immediateNimberIndices = ∅ ∧
    posNForm.protectedNimberIndices = {k : ℕ | k ≠ 1} ∧
    posNForm.ImpartialEquiv (nimber 1) := by
  have hnlc : ¬ posNForm.IsLeftCheck := by
    simp only [isLeftCheck_def, posNForm, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    exact ⟨(mkPair_ne_posInf _ _).symm,
      ((isFiniteForm_def moonForm).mp isFiniteForm_moonForm).1.symm⟩
  have himm : posNForm.immediateNimberIndices = ∅ := by
    ext k; simp only [mem_immediateNimberIndices, Finset.notMem_empty, iff_false]
    rintro ⟨x, hx, hximp, hxp⟩
    rw [posNForm, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have hsym := hximp.isSymmetric.rightOptions_eq
      have hm : conj posInf ∈ (mkPair posInf (nimber 1)).rightOptions := by
        rw [hsym]; exact Finset.mem_image_of_mem _ (by simp)
      rw [conj_posInf, rightOptions_mkPair, Finset.mem_singleton] at hm
      exact ((isFiniteForm_def (nimber 1)).mp (isFiniteForm_nimber 1)).2 hm.symm
    · have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
        (isSymmetric_nimber k).outcome_next_or_previous
      rw [hxp] at hmn; cases hmn
  have hprot : posNForm.protectedNimberIndices = {k : ℕ | k ≠ 1} := by
    ext k
    rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨gL, hgL, _, hleft⟩
      rw [posNForm, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hgL
      rcases hgL with rfl | rfl
      · rw [checkPair_posInf_add_nimber_outcome_left_iff (isAffineImpartial_nimber 1) k] at hleft
        rintro rfl
        rw [outcome_nimber_add_nimber] at hleft
        exact hleft rfl
      · have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
          (isSymmetric_nimber k).outcome_next_or_previous
        rw [hleft] at hmn; cases hmn
    · intro hne
      refine ⟨mkPair posInf (nimber 1), by simp [posNForm], by simp [isLeftCheck_def], ?_⟩
      rw [checkPair_posInf_add_nimber_outcome_left_iff (isAffineImpartial_nimber 1) k,
        outcome_nimber_add_nimber_of_ne (Ne.symm hne)]
      decide
  have hexcl : posNForm.nimberExclIndices = {k : ℕ | k ≠ 1} := by
    ext k; simp [nimberExclIndices_def, himm, hprot]
  have hne : posNForm.nimberExclIndices ≠ Set.univ := fun huniv => by
    have h1 : 1 ∈ posNForm.nimberExclIndices := huniv ▸ Set.mem_univ 1
    rw [hexcl] at h1; exact h1 rfl
  have hmex := (mexRule_nimber posNForm_isAffineImpartial hne).1
  have hm1 : mexSet posNForm.nimberExclIndices = 1 := by
    rw [hexcl]
    have hnot : (mexSet {k : ℕ | k ≠ 1}) ∉ ({k : ℕ | k ≠ 1} : Set ℕ) :=
      mexSet_not_mem_of_exists ⟨1, by simp⟩
    exact Classical.byContradiction fun h => hnot h
  rw [hm1] at hmex
  exact ⟨himm, hprot, hmex⟩

/-- Section 4 target Nimstring form $\{*, *, 0 \mid *, *, 0\} = \{*, 0 \mid *, 0\}$. -/
def targetNimstringForm : AffineForm :=
  mk {nimber 1, zeroForm} {nimber 1, zeroForm}
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

theorem targetNimstringForm_isAffineImpartial : targetNimstringForm.IsAffineImpartial := by
  have hsym : targetNimstringForm.IsSymmetric := by
    refine ⟨isFiniteForm_mk _ _ _ _, ?_⟩
    rw [targetNimstringForm, leftOptions_mk, rightOptions_mk]
    simp [Finset.image_insert, Finset.image_singleton, conj_nimber, conj_zeroForm]
  refine ⟨hsym, fun F hF hFq => ?_⟩
  rw [targetNimstringForm, follower_mk_iff] at hF
  rcases hF with rfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
  · exact hsym
  · rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (isAffineImpartial_nimber 1).2 F hFy hFq
    · exact isAffineImpartial_zeroForm.2 F hFy hFq
  · rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (isAffineImpartial_nimber 1).2 F hFy hFq
    · exact isAffineImpartial_zeroForm.2 F hFy hFq

theorem targetNimstringForm_isQuiet : targetNimstringForm.IsQuiet :=
  targetNimstringForm_isAffineImpartial.isQuiet_iff_not_isLeftCheck.mpr (by
    simp only [isLeftCheck_def, targetNimstringForm, leftOptions_mk, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨((isFiniteForm_def (nimber 1)).mp (isFiniteForm_nimber 1)).1.symm,
      ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).1.symm⟩)

theorem targetNimstringForm_impartialEquiv_two :
    targetNimstringForm.ImpartialEquiv (nimber 2) := by
  refine (impartialEquiv_two_of_quiet_zero_one targetNimstringForm_isAffineImpartial ?_
    (by simp [targetNimstringForm]) isAffineImpartial_zeroForm (fun _ _ => rfl)
    (by simp [targetNimstringForm]) (isAffineImpartial_nimber 1) (fun _ _ => rfl) ?_).2.2
  · intro x hx
    rw [targetNimstringForm, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (isConwayForm_nimber 1).isQuiet
    · exact isConwayForm_zeroForm.isQuiet
  · intro x hx
    rw [targetNimstringForm, leftOptions_mk, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨isAffineImpartial_nimber 1, .inr (fun _ _ => rfl)⟩
    · exact ⟨isAffineImpartial_zeroForm, .inl (fun _ _ => rfl)⟩

/-- Section 1.1: `doubleBoxMoon + targetNimstringForm ∈ \mathscr{N}`, and playing the entailing
option $\{\infty \mid 0\}$ wins for Left. -/
theorem doubleBoxMoon_add_targetNimstringForm_outcome_next :
    (doubleBoxMoon + targetNimstringForm).outcome = .next := by
  have heq :=
    (doubleBoxMoon_impartialEquiv_moon.add_right targetNimstringForm_isAffineImpartial).trans
      (targetNimstringForm_impartialEquiv_two.add_left isAffineImpartial_moonForm)
  have hout := heq (nimber 0) (isAffineImpartial_nimber 0)
  rw [nimber_zero, outcome_add_zeroForm, outcome_add_zeroForm] at hout
  have hmn := isLoony_moonForm (nimber 2) (isConwayForm_nimber 2).isQuiet
    (isSymmetric_nimber 2).outcome_next_or_previous
  exact hout.trans hmn

theorem checkZero_add_targetNimstringForm_outcome_left :
    (mkPair posInf zeroForm + targetNimstringForm).outcome = .left := by
  rw [checkPair_posInf_add_quiet_outcome_left_iff isAffineImpartial_zeroForm
    targetNimstringForm_isAffineImpartial targetNimstringForm_isQuiet, outcome_zeroForm_add]
  have hout := targetNimstringForm_impartialEquiv_two (nimber 0) (isAffineImpartial_nimber 0)
  have h2 := outcome_nimber_add_nimber_of_ne (by decide : (2 : ℕ) ≠ 0)
  rw [nimber_zero, outcome_add_zeroForm] at hout h2
  rw [outcome_add_zeroForm] at hout
  rw [hout, h2]; decide

/-! ### Concrete Nimstring boards (Figures 2 and 6–13) -/

/-- Completed $1 \times 1$ Nimstring board (no legal moves remaining). -/
@[expose] def fullOneByOneBoard : Board 1 1 where
  hEdges := {(0, 0), (1, 0)}
  vEdges := {(0, 0), (0, 1)}
  h_valid := by decide
  v_valid := by decide

theorem fullOneByOneBoard_toAffineForm : fullOneByOneBoard.toAffineForm = zeroForm :=
  Board.toAffineForm_eq_zeroForm_of_empty fullOneByOneBoard (by decide) (by decide)

theorem fullOneByOneBoard_impartialEquiv_zero :
    fullOneByOneBoard.toAffineForm.ImpartialEquiv zeroForm := by
  rw [fullOneByOneBoard_toAffineForm]

/-- Figure 7 (a): $1 \times 1$ U-box missing the top edge `(0, 0)H`. -/
@[expose] def boardA : Board 1 1 where
  hEdges := {(1, 0)}
  vEdges := {(0, 0), (0, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardA_impartialEquiv_zero : boardA.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero boardA.toAffineForm_isAffineImpartial
    boardA.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff boardA (.inl ⟨(0, 0), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, _⟩
  · have he_eq : e = (0, 0) := by
      have : boardA.availHEdges = {(0, 0)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn boardA (boardA.playH (0, 0) (by decide)) = true := by decide
    have hfull : boardA.playH (0, 0) (by decide) = fullOneByOneBoard :=
      Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_true, hfull, fullOneByOneBoard_toAffineForm]
    exact ⟨zeroForm, rfl, isAffineImpartial_zeroForm, fun _ _ => rfl⟩
  · have : boardA.availVEdges = ∅ := by decide
    rw [this] at he_av; cases he_av

private def rightUBox : Board 1 1 where
  hEdges := {(0, 0), (1, 0)}
  vEdges := {(0, 1)}
  h_valid := by decide
  v_valid := by decide

private lemma rightUBox_impartialEquiv_zero : rightUBox.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero rightUBox.toAffineForm_isAffineImpartial
    rightUBox.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff rightUBox (.inr ⟨(0, 0), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, _⟩ | ⟨e, _, he_av, rfl⟩
  · have : rightUBox.availHEdges = ∅ := by decide
    rw [this] at he_av; cases he_av
  · have he_eq : e = (0, 0) := by
      have : rightUBox.availVEdges = {(0, 0)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn rightUBox (rightUBox.playV (0, 0) (by decide)) = true := by decide
    have hfull : rightUBox.playV (0, 0) (by decide) = fullOneByOneBoard :=
      Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_true, hfull, fullOneByOneBoard_toAffineForm]
    exact ⟨zeroForm, rfl, isAffineImpartial_zeroForm, fun _ _ => rfl⟩

/-- Figure 7 (b) / Section 1.1 Fig. 2 middle `double-box`: $2 \times 1$ closed outline missing only
the dividing middle bar `(1, 0)H`. -/
@[expose] def boardB : Board 2 1 where
  hEdges := {(0, 0), (2, 0)}
  vEdges := {(0, 0), (1, 0), (0, 1), (1, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardB_impartialEquiv_zero : boardB.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero boardB.toAffineForm_isAffineImpartial
    boardB.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff boardB (.inl ⟨(1, 0), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, _⟩
  · have he_eq : e = (1, 0) := by
      have : boardB.availHEdges = {(1, 0)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn boardB (boardB.playH (1, 0) (by decide)) = true := by decide
    have heq0 : (boardB.playH (1, 0) (by decide)).toAffineForm = zeroForm :=
      Board.toAffineForm_eq_zeroForm_of_empty _ (by decide) (by decide)
    rw [hc, nimstringMoveLeft_true, heq0]
    exact ⟨zeroForm, rfl, isAffineImpartial_zeroForm, fun _ _ => rfl⟩
  · have : boardB.availVEdges = ∅ := by decide
    rw [this] at he_av; cases he_av

/-- Figure 8 (f) / Section 1.1 Fig. 2 left position $G$: $2 \times 1$ open-top tower missing
`(0, 0)H` and `(1, 0)H`. -/
@[expose] def boardF : Board 2 1 where
  hEdges := {(2, 0)}
  vEdges := {(0, 0), (1, 0), (0, 1), (1, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardF_impartialEquiv_moon : boardF.toAffineForm.ImpartialEquiv moonForm := by
  have hne : boardF.availHEdges.Nonempty ∨ boardF.availVEdges.Nonempty := .inl ⟨(0, 0), by decide⟩
  have hmem0 : boardB.toAffineForm ∈ boardF.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff boardF hne]
    refine .inl ⟨(0, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn boardF (boardF.playH (0, 0) (by decide)) = false := by decide
    have hB : boardF.playH (0, 0) (by decide) = boardB := Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_false, hB]
  have hmem1 : mkPair posInf boardA.toAffineForm ∈ boardF.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff boardF hne]
    refine .inl ⟨(1, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn boardF (boardF.playH (1, 0) (by decide)) = true := by decide
    have hdrop : (boardF.playH (1, 0) (by decide)).vflip.dropTopBox = boardA.vflip :=
      Board.ext (by decide) (by decide)
    have hto : (boardF.playH (1, 0) (by decide)).toAffineForm = boardA.toAffineForm := by
      rw [← (boardF.playH (1, 0) (by decide)).vflip_toAffineForm,
        ← Board.dropTopBox_toAffineForm _ (by decide), hdrop, Board.vflip_toAffineForm]
    rw [hc, nimstringMoveLeft_true, hto]
  exact impartialEquiv_moon_of_zero_and_check_zero boardF.toAffineForm_isAffineImpartial
    boardF.not_isLeftCheck_toAffineForm hmem0 hmem1 boardB.toAffineForm_isAffineImpartial
    boardA.toAffineForm_isAffineImpartial boardB_impartialEquiv_zero boardA_impartialEquiv_zero

theorem boardF_impartialEquiv_doubleBoxMoon :
    boardF.toAffineForm.ImpartialEquiv doubleBoxMoon :=
  boardF_impartialEquiv_moon.trans doubleBoxMoon_impartialEquiv_moon.symm

/-- Horizontal $1 \times 2$ double-box Nimstring position (`h = {(0,0),(1,0),(1,1)}`,
`v = {(0,0),(0,2)}`), symmetric via $90^\circ$ rotation to `boardF`. -/
@[expose] def doubleBoxBoard : Board 1 2 where
  hEdges := {(0, 0), (1, 0), (1, 1)}
  vEdges := {(0, 0), (0, 2)}
  h_valid := by decide
  v_valid := by decide

private def doubleBoxLoop : Board 1 2 where
  hEdges := {(0, 0), (0, 1), (1, 0), (1, 1)}
  vEdges := {(0, 0), (0, 2)}
  h_valid := by decide
  v_valid := by decide

private def doubleBoxRight : Board 1 2 where
  hEdges := {(0, 0), (1, 0), (1, 1)}
  vEdges := {(0, 0), (0, 1), (0, 2)}
  h_valid := by decide
  v_valid := by decide

private lemma doubleBoxLoop_impartialEquiv_zero :
    doubleBoxLoop.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero doubleBoxLoop.toAffineForm_isAffineImpartial
    doubleBoxLoop.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff doubleBoxLoop (.inr ⟨(0, 1), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, _⟩ | ⟨e, _, he_av, rfl⟩
  · have : doubleBoxLoop.availHEdges = ∅ := by decide
    rw [this] at he_av; cases he_av
  · have he_eq : e = (0, 1) := by
      have : doubleBoxLoop.availVEdges = {(0, 1)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn doubleBoxLoop (doubleBoxLoop.playV (0, 1) (by decide)) = true := by decide
    have h0 : (doubleBoxLoop.playV (0, 1) (by decide)).toAffineForm = zeroForm :=
      Board.toAffineForm_eq_zeroForm_of_empty _ (by decide) (by decide)
    rw [hc, nimstringMoveLeft_true, h0]
    exact ⟨zeroForm, rfl, isAffineImpartial_zeroForm, fun _ _ => rfl⟩

private lemma doubleBoxRight_impartialEquiv_zero :
    doubleBoxRight.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero doubleBoxRight.toAffineForm_isAffineImpartial
    doubleBoxRight.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff doubleBoxRight (.inl ⟨(0, 1), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, _⟩
  · have he_eq : e = (0, 1) := by
      have : doubleBoxRight.availHEdges = {(0, 1)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn doubleBoxRight (doubleBoxRight.playH (0, 1) (by decide)) = true := by decide
    have h0 : (doubleBoxRight.playH (0, 1) (by decide)).toAffineForm = zeroForm :=
      Board.toAffineForm_eq_zeroForm_of_empty _ (by decide) (by decide)
    rw [hc, nimstringMoveLeft_true, h0]
    exact ⟨zeroForm, rfl, isAffineImpartial_zeroForm, fun _ _ => rfl⟩
  · have : doubleBoxRight.availVEdges = ∅ := by decide
    rw [this] at he_av; cases he_av

theorem doubleBoxBoard_impartialEquiv_moon :
    doubleBoxBoard.toAffineForm.ImpartialEquiv moonForm := by
  have hne : doubleBoxBoard.availHEdges.Nonempty ∨ doubleBoxBoard.availVEdges.Nonempty :=
    .inl ⟨(0, 1), by decide⟩
  have hmem0 : doubleBoxLoop.toAffineForm ∈ doubleBoxBoard.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff doubleBoxBoard hne]
    refine .inl ⟨(0, 1), by decide, by decide, ?_⟩
    have hc : isCarryOn doubleBoxBoard (doubleBoxBoard.playH (0, 1) (by decide)) = false := by
      decide
    have hB : doubleBoxBoard.playH (0, 1) (by decide) = doubleBoxLoop :=
      Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_false, hB]
  have hmem1 : mkPair posInf doubleBoxRight.toAffineForm ∈
      doubleBoxBoard.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff doubleBoxBoard hne]
    refine .inr ⟨(0, 1), by decide, by decide, ?_⟩
    have hc : isCarryOn doubleBoxBoard (doubleBoxBoard.playV (0, 1) (by decide)) = true := by
      decide
    have hB : doubleBoxBoard.playV (0, 1) (by decide) = doubleBoxRight :=
      Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_true, hB]
  exact impartialEquiv_moon_of_zero_and_check_zero doubleBoxBoard.toAffineForm_isAffineImpartial
    doubleBoxBoard.not_isLeftCheck_toAffineForm hmem0 hmem1
    doubleBoxLoop.toAffineForm_isAffineImpartial doubleBoxRight.toAffineForm_isAffineImpartial
    doubleBoxLoop_impartialEquiv_zero doubleBoxRight_impartialEquiv_zero

/-- Figure 7 (d): $2 \times 1$ board missing `(2, 0)H` and `(0, 0)V`. -/
@[expose] def boardD : Board 2 1 where
  hEdges := {(0, 0), (1, 0)}
  vEdges := {(1, 0), (0, 1), (1, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardD_impartialEquiv_zero : boardD.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero boardD.toAffineForm_isAffineImpartial
    boardD.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff boardD (.inl ⟨(2, 0), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
  · have he_eq : e = (2, 0) := by
      have : boardD.availHEdges = {(2, 0)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn boardD (boardD.playH (2, 0) (by decide)) = true := by decide
    have hdrop : (boardD.playH (2, 0) (by decide)).vflip.dropTopBox = rightUBox :=
      Board.ext (by decide) (by decide)
    have hto : (boardD.playH (2, 0) (by decide)).toAffineForm = rightUBox.toAffineForm := by
      rw [← (boardD.playH (2, 0) (by decide)).vflip_toAffineForm,
        ← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
    rw [hc, nimstringMoveLeft_true, hto]
    exact ⟨rightUBox.toAffineForm, rfl, rightUBox.toAffineForm_isAffineImpartial,
      rightUBox_impartialEquiv_zero⟩
  · have he_eq : e = (0, 0) := by
      have : boardD.availVEdges = {(0, 0)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn boardD (boardD.playV (0, 0) (by decide)) = true := by decide
    have hdrop : (boardD.playV (0, 0) (by decide)).dropTopBox = boardA.vflip :=
      Board.ext (by decide) (by decide)
    have hto : (boardD.playV (0, 0) (by decide)).toAffineForm = boardA.toAffineForm := by
      rw [← Board.dropTopBox_toAffineForm _ (by decide), hdrop, Board.vflip_toAffineForm]
    rw [hc, nimstringMoveLeft_true, hto]
    exact ⟨boardA.toAffineForm, rfl, boardA.toAffineForm_isAffineImpartial,
      boardA_impartialEquiv_zero⟩

/-- Figure 9 (g): $2 \times 1$ board missing `(1, 0)H` and `(0, 0)V`. -/
@[expose] def boardG : Board 2 1 where
  hEdges := {(0, 0), (2, 0)}
  vEdges := {(1, 0), (0, 1), (1, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardG_impartialEquiv_moon : boardG.toAffineForm.ImpartialEquiv moonForm := by
  have hne : boardG.availHEdges.Nonempty ∨ boardG.availVEdges.Nonempty := .inl ⟨(1, 0), by decide⟩
  have hmem0 : boardB.toAffineForm ∈ boardG.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff boardG hne]
    refine .inr ⟨(0, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn boardG (boardG.playV (0, 0) (by decide)) = false := by decide
    have hB : boardG.playV (0, 0) (by decide) = boardB := Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_false, hB]
  have hmem1 : mkPair posInf rightUBox.toAffineForm ∈ boardG.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff boardG hne]
    refine .inl ⟨(1, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn boardG (boardG.playH (1, 0) (by decide)) = true := by decide
    have hdrop : (boardG.playH (1, 0) (by decide)).vflip.dropTopBox = rightUBox :=
      Board.ext (by decide) (by decide)
    have hto : (boardG.playH (1, 0) (by decide)).toAffineForm = rightUBox.toAffineForm := by
      rw [← (boardG.playH (1, 0) (by decide)).vflip_toAffineForm,
        ← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
    rw [hc, nimstringMoveLeft_true, hto]
  exact impartialEquiv_moon_of_zero_and_check_zero boardG.toAffineForm_isAffineImpartial
    boardG.not_isLeftCheck_toAffineForm hmem0 hmem1 boardB.toAffineForm_isAffineImpartial
    rightUBox.toAffineForm_isAffineImpartial boardB_impartialEquiv_zero
    rightUBox_impartialEquiv_zero

/-- Figure 7 (e): $3 \times 1$ board with all vertical edges and horizontal edges `(0, 0)`,
`(2, 0)`. -/
@[expose] def boardE : Board 3 1 where
  hEdges := {(0, 0), (2, 0)}
  vEdges := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardE_impartialEquiv_zero : boardE.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero boardE.toAffineForm_isAffineImpartial
    boardE.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff boardE (.inl ⟨(1, 0), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, _⟩
  · have he_cases : e = (1, 0) ∨ e = (3, 0) := by
      have : boardE.availHEdges = {(1, 0), (3, 0)} := by decide
      simpa [this] using he_av
    rcases he_cases with rfl | rfl
    · have hc : isCarryOn boardE (boardE.playH (1, 0) (by decide)) = true := by decide
      have hdrop2 : (boardE.playH (1, 0) (by decide)).dropTopBox.dropTopBox = boardA.vflip :=
        Board.ext (by decide) (by decide)
      have hto : (boardE.playH (1, 0) (by decide)).toAffineForm = boardA.toAffineForm := by
        rw [← Board.dropTopBox_toAffineForm (boardE.playH (1, 0) (by decide)) (by decide),
          ← Board.dropTopBox_toAffineForm _ (by decide), hdrop2, Board.vflip_toAffineForm]
      rw [hc, nimstringMoveLeft_true, hto]
      exact ⟨boardA.toAffineForm, rfl, boardA.toAffineForm_isAffineImpartial,
        boardA_impartialEquiv_zero⟩
    · have hc : isCarryOn boardE (boardE.playH (3, 0) (by decide)) = true := by decide
      have hdrop : (boardE.playH (3, 0) (by decide)).vflip.dropTopBox = boardB :=
        Board.ext (by decide) (by decide)
      have hto : (boardE.playH (3, 0) (by decide)).toAffineForm = boardB.toAffineForm := by
        rw [← (boardE.playH (3, 0) (by decide)).vflip_toAffineForm,
          ← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
      rw [hc, nimstringMoveLeft_true, hto]
      exact ⟨boardB.toAffineForm, rfl, boardB.toAffineForm_isAffineImpartial,
        boardB_impartialEquiv_zero⟩
  · have : boardE.availVEdges = ∅ := by decide
    rw [this] at he_av; cases he_av

/-- Figure 9 (h): $3 \times 1$ board with all vertical edges and only the bottom bar `(3, 0)H`. -/
@[expose] def boardH : Board 3 1 where
  hEdges := {(3, 0)}
  vEdges := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardH_impartialEquiv_moon : boardH.toAffineForm.ImpartialEquiv moonForm := by
  refine impartialEquiv_moon_of_check_moon boardH.toAffineForm_isAffineImpartial
    boardH.not_isLeftCheck_toAffineForm ?_ boardF.toAffineForm_isAffineImpartial
    boardF_impartialEquiv_moon
  rw [Board.mem_leftOptions_toAffineForm_iff boardH (.inl ⟨(2, 0), by decide⟩)]
  refine .inl ⟨(2, 0), by decide, by decide, ?_⟩
  have hc : isCarryOn boardH (boardH.playH (2, 0) (by decide)) = true := by decide
  have hdrop : (boardH.playH (2, 0) (by decide)).vflip.dropTopBox = boardF.vflip :=
    Board.ext (by decide) (by decide)
  have hto : (boardH.playH (2, 0) (by decide)).toAffineForm = boardF.toAffineForm := by
    rw [← (boardH.playH (2, 0) (by decide)).vflip_toAffineForm,
      ← Board.dropTopBox_toAffineForm _ (by decide), hdrop, Board.vflip_toAffineForm]
  rw [hc, nimstringMoveLeft_true, hto]

/-- Figure 9 (i): $3 \times 1$ board missing `(1, 0)H`, `(2, 0)H`, and `(1, 0)V`. -/
@[expose] def boardI : Board 3 1 where
  hEdges := {(0, 0), (3, 0)}
  vEdges := {(0, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardI_impartialEquiv_moon : boardI.toAffineForm.ImpartialEquiv moonForm := by
  refine impartialEquiv_moon_of_check_moon boardI.toAffineForm_isAffineImpartial
    boardI.not_isLeftCheck_toAffineForm ?_ boardG.toAffineForm_isAffineImpartial
    boardG_impartialEquiv_moon
  rw [Board.mem_leftOptions_toAffineForm_iff boardI (.inl ⟨(1, 0), by decide⟩)]
  refine .inl ⟨(1, 0), by decide, by decide, ?_⟩
  have hc : isCarryOn boardI (boardI.playH (1, 0) (by decide)) = true := by decide
  have hdrop : (boardI.playH (1, 0) (by decide)).dropTopBox = boardG :=
    Board.ext (by decide) (by decide)
  have hto : (boardI.playH (1, 0) (by decide)).toAffineForm = boardG.toAffineForm := by
    rw [← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
  rw [hc, nimstringMoveLeft_true, hto]

/-- Figure 9 (j): $3 \times 1$ board with all vertical edges and only `(1, 0)H`. -/
@[expose] def boardJ : Board 3 1 where
  hEdges := {(1, 0)}
  vEdges := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardJ_impartialEquiv_moon : boardJ.toAffineForm.ImpartialEquiv moonForm := by
  refine impartialEquiv_moon_of_check_moon boardJ.toAffineForm_isAffineImpartial
    boardJ.not_isLeftCheck_toAffineForm ?_ boardF.toAffineForm_isAffineImpartial
    boardF_impartialEquiv_moon
  rw [Board.mem_leftOptions_toAffineForm_iff boardJ (.inl ⟨(0, 0), by decide⟩)]
  refine .inl ⟨(0, 0), by decide, by decide, ?_⟩
  have hc : isCarryOn boardJ (boardJ.playH (0, 0) (by decide)) = true := by decide
  have hdrop : (boardJ.playH (0, 0) (by decide)).dropTopBox = boardF.vflip :=
    Board.ext (by decide) (by decide)
  have hto : (boardJ.playH (0, 0) (by decide)).toAffineForm = boardF.toAffineForm := by
    rw [← Board.dropTopBox_toAffineForm _ (by decide), hdrop, Board.vflip_toAffineForm]
  rw [hc, nimstringMoveLeft_true, hto]

/-- Figure 9 (k): $3 \times 1$ board missing `(0, 0)H`, `(2, 0)H`, and `(1, 0)V`. -/
@[expose] def boardK : Board 3 1 where
  hEdges := {(1, 0), (3, 0)}
  vEdges := {(0, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardK_impartialEquiv_moon : boardK.toAffineForm.ImpartialEquiv moonForm := by
  refine impartialEquiv_moon_of_check_moon boardK.toAffineForm_isAffineImpartial
    boardK.not_isLeftCheck_toAffineForm ?_ boardG.toAffineForm_isAffineImpartial
    boardG_impartialEquiv_moon
  rw [Board.mem_leftOptions_toAffineForm_iff boardK (.inl ⟨(0, 0), by decide⟩)]
  refine .inl ⟨(0, 0), by decide, by decide, ?_⟩
  have hc : isCarryOn boardK (boardK.playH (0, 0) (by decide)) = true := by decide
  have hdrop : (boardK.playH (0, 0) (by decide)).dropTopBox = boardG :=
    Board.ext (by decide) (by decide)
  have hto : (boardK.playH (0, 0) (by decide)).toAffineForm = boardG.toAffineForm := by
    rw [← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
  rw [hc, nimstringMoveLeft_true, hto]

/-- Figure 7 (c): $3 \times 1$ board with all six vertical edges and no horizontal edges. -/
@[expose] def boardC : Board 3 1 where
  hEdges := ∅
  vEdges := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardC_impartialEquiv_zero : boardC.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_moon boardC.toAffineForm_isAffineImpartial fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff boardC (.inl ⟨(0, 0), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, _⟩
  · have he_cases : e = (0, 0) ∨ e = (1, 0) ∨ e = (2, 0) ∨ e = (3, 0) := by
      have : boardC.availHEdges = {(0, 0), (1, 0), (2, 0), (3, 0)} := by decide
      simpa [this] using he_av
    rcases he_cases with rfl | rfl | rfl | rfl
    · have hc : isCarryOn boardC (boardC.playH (0, 0) (by decide)) = false := by decide
      have hv : (boardC.playH (0, 0) (by decide)).vflip = boardH :=
        Board.ext (by decide) (by decide)
      have hto : (boardC.playH (0, 0) (by decide)).toAffineForm = boardH.toAffineForm := by
        rw [← (boardC.playH (0, 0) (by decide)).vflip_toAffineForm, hv]
      rw [hc, nimstringMoveLeft_false, hto]
      exact ⟨boardH.toAffineForm_isAffineImpartial, boardH_impartialEquiv_moon⟩
    · have hc : isCarryOn boardC (boardC.playH (1, 0) (by decide)) = false := by decide
      have hJ : boardC.playH (1, 0) (by decide) = boardJ := Board.ext (by decide) (by decide)
      rw [hc, nimstringMoveLeft_false, hJ]
      exact ⟨boardJ.toAffineForm_isAffineImpartial, boardJ_impartialEquiv_moon⟩
    · have hc : isCarryOn boardC (boardC.playH (2, 0) (by decide)) = false := by decide
      have hv : (boardC.playH (2, 0) (by decide)).vflip = boardJ :=
        Board.ext (by decide) (by decide)
      have hto : (boardC.playH (2, 0) (by decide)).toAffineForm = boardJ.toAffineForm := by
        rw [← (boardC.playH (2, 0) (by decide)).vflip_toAffineForm, hv]
      rw [hc, nimstringMoveLeft_false, hto]
      exact ⟨boardJ.toAffineForm_isAffineImpartial, boardJ_impartialEquiv_moon⟩
    · have hc : isCarryOn boardC (boardC.playH (3, 0) (by decide)) = false := by decide
      have hH : boardC.playH (3, 0) (by decide) = boardH := Board.ext (by decide) (by decide)
      rw [hc, nimstringMoveLeft_false, hH]
      exact ⟨boardH.toAffineForm_isAffineImpartial, boardH_impartialEquiv_moon⟩
  · have : boardC.availVEdges = ∅ := by decide
    rw [this] at he_av; cases he_av

/-- Figure 10 (l): $2 \times 1$ board with `hEdges = {(0, 0)}` and
`vEdges = {(1, 0), (0, 1), (1, 1)}`. -/
@[expose] def boardL : Board 2 1 where
  hEdges := {(0, 0)}
  vEdges := {(1, 0), (0, 1), (1, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardL_eval :
    boardL.toAffineForm.immediateNimberIndices = {0} ∧
    boardL.toAffineForm.protectedNimberIndices = ∅ ∧
    boardL.toAffineForm.ImpartialEquiv (nimber 1) := by
  have hne : boardL.availHEdges.Nonempty ∨ boardL.availVEdges.Nonempty := .inl ⟨(1, 0), by decide⟩
  have hmem0 : boardD.toAffineForm ∈ boardL.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff boardL hne]
    refine .inl ⟨(1, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn boardL (boardL.playH (1, 0) (by decide)) = false := by decide
    have hD : boardL.playH (1, 0) (by decide) = boardD := Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_false, hD]
  have hq : ∀ x ∈ boardL.toAffineForm.leftOptions, x.IsQuiet := by
    intro x hx
    rw [Board.mem_leftOptions_toAffineForm_iff boardL hne] at hx
    rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
    · have he_cases : e = (1, 0) ∨ e = (2, 0) := by
        have : boardL.availHEdges = {(1, 0), (2, 0)} := by decide
        simpa [this] using he_av
      rcases he_cases with rfl | rfl
      · have hc : isCarryOn boardL (boardL.playH (1, 0) (by decide)) = false := by decide
        rw [hc, nimstringMoveLeft_false]; exact Board.isQuiet_toAffineForm _
      · have hc : isCarryOn boardL (boardL.playH (2, 0) (by decide)) = false := by decide
        rw [hc, nimstringMoveLeft_false]; exact Board.isQuiet_toAffineForm _
    · have he_eq : e = (0, 0) := by
        have : boardL.availVEdges = {(0, 0)} := by decide
        simpa [this] using he_av
      subst he_eq
      have hc : isCarryOn boardL (boardL.playV (0, 0) (by decide)) = false := by decide
      rw [hc, nimstringMoveLeft_false]; exact Board.isQuiet_toAffineForm _
  have hall : ∀ x ∈ boardL.toAffineForm.leftOptions, x.IsAffineImpartial ∧
      (x.ImpartialEquiv zeroForm ∨ x.ImpartialEquiv moonForm) := by
    intro x hx
    rw [Board.mem_leftOptions_toAffineForm_iff boardL hne] at hx
    rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
    · have he_cases : e = (1, 0) ∨ e = (2, 0) := by
        have : boardL.availHEdges = {(1, 0), (2, 0)} := by decide
        simpa [this] using he_av
      rcases he_cases with rfl | rfl
      · have hc : isCarryOn boardL (boardL.playH (1, 0) (by decide)) = false := by decide
        have hD : boardL.playH (1, 0) (by decide) = boardD := Board.ext (by decide) (by decide)
        rw [hc, nimstringMoveLeft_false, hD]
        exact ⟨boardD.toAffineForm_isAffineImpartial, .inl boardD_impartialEquiv_zero⟩
      · have hc : isCarryOn boardL (boardL.playH (2, 0) (by decide)) = false := by decide
        have hG : boardL.playH (2, 0) (by decide) = boardG := Board.ext (by decide) (by decide)
        rw [hc, nimstringMoveLeft_false, hG]
        exact ⟨boardG.toAffineForm_isAffineImpartial, .inr boardG_impartialEquiv_moon⟩
    · have he_eq : e = (0, 0) := by
        have : boardL.availVEdges = {(0, 0)} := by decide
        simpa [this] using he_av
      subst he_eq
      have hc : isCarryOn boardL (boardL.playV (0, 0) (by decide)) = false := by decide
      have hv : (boardL.playV (0, 0) (by decide)).vflip = boardF :=
        Board.ext (by decide) (by decide)
      have hto : (boardL.playV (0, 0) (by decide)).toAffineForm = boardF.toAffineForm := by
        rw [← (boardL.playV (0, 0) (by decide)).vflip_toAffineForm, hv]
      rw [hc, nimstringMoveLeft_false, hto]
      exact ⟨boardF.toAffineForm_isAffineImpartial, .inr boardF_impartialEquiv_moon⟩
  exact impartialEquiv_star_of_quiet_zero_and_moon boardL.toAffineForm_isAffineImpartial hq
    hmem0 boardD.toAffineForm_isAffineImpartial boardD_impartialEquiv_zero hall

theorem boardL_impartialEquiv_star : boardL.toAffineForm.ImpartialEquiv (nimber 1) :=
  boardL_eval.2.2

/-- Figure 11 (m): $3 \times 1$ board missing `(0, 0)H`, `(2, 0)H`, `(3, 0)H`, and `(1, 0)V`. -/
@[expose] def boardM : Board 3 1 where
  hEdges := {(1, 0)}
  vEdges := {(0, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

private def boardM2Mid : Board 3 1 where
  hEdges := {(1, 0), (2, 0)}
  vEdges := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

private def boardM2 : Board 3 1 where
  hEdges := {(1, 0), (2, 0)}
  vEdges := {(0, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

private lemma boardM2Mid_impartialEquiv_zero : boardM2Mid.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero boardM2Mid.toAffineForm_isAffineImpartial
    boardM2Mid.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff boardM2Mid (.inl ⟨(0, 0), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, _⟩
  · have he_cases : e = (0, 0) ∨ e = (3, 0) := by
      have : boardM2Mid.availHEdges = {(0, 0), (3, 0)} := by decide
      simpa [this] using he_av
    rcases he_cases with rfl | rfl
    · have hc : isCarryOn boardM2Mid (boardM2Mid.playH (0, 0) (by decide)) = true := by decide
      have hdrop2 : (boardM2Mid.playH (0, 0) (by decide)).dropTopBox.dropTopBox = boardA.vflip :=
        Board.ext (by decide) (by decide)
      have hto : (boardM2Mid.playH (0, 0) (by decide)).toAffineForm = boardA.toAffineForm := by
        rw [← Board.dropTopBox_toAffineForm (boardM2Mid.playH (0, 0) (by decide)) (by decide),
          ← Board.dropTopBox_toAffineForm _ (by decide), hdrop2, Board.vflip_toAffineForm]
      rw [hc, nimstringMoveLeft_true, hto]
      exact ⟨boardA.toAffineForm, rfl, boardA.toAffineForm_isAffineImpartial,
        boardA_impartialEquiv_zero⟩
    · have hc : isCarryOn boardM2Mid (boardM2Mid.playH (3, 0) (by decide)) = true := by decide
      have hdrop2 :
          (boardM2Mid.playH (3, 0) (by decide)).vflip.dropTopBox.dropTopBox = boardA.vflip :=
        Board.ext (by decide) (by decide)
      have hto : (boardM2Mid.playH (3, 0) (by decide)).toAffineForm = boardA.toAffineForm := by
        rw [← (boardM2Mid.playH (3, 0) (by decide)).vflip_toAffineForm,
          ← Board.dropTopBox_toAffineForm (boardM2Mid.playH (3, 0) (by decide)).vflip (by decide),
          ← Board.dropTopBox_toAffineForm _ (by decide), hdrop2, Board.vflip_toAffineForm]
      rw [hc, nimstringMoveLeft_true, hto]
      exact ⟨boardA.toAffineForm, rfl, boardA.toAffineForm_isAffineImpartial,
        boardA_impartialEquiv_zero⟩
  · have : boardM2Mid.availVEdges = ∅ := by decide
    rw [this] at he_av; cases he_av

private lemma boardM2_impartialEquiv_zero : boardM2.toAffineForm.ImpartialEquiv zeroForm := by
  refine impartialEquiv_zero_of_all_check_zero boardM2.toAffineForm_isAffineImpartial
    boardM2.not_isLeftCheck_toAffineForm fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff boardM2 (.inl ⟨(0, 0), by decide⟩)] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
  · have he_cases : e = (0, 0) ∨ e = (3, 0) := by
      have : boardM2.availHEdges = {(0, 0), (3, 0)} := by decide
      simpa [this] using he_av
    rcases he_cases with rfl | rfl
    · have hc : isCarryOn boardM2 (boardM2.playH (0, 0) (by decide)) = true := by decide
      have hdrop : (boardM2.playH (0, 0) (by decide)).dropTopBox = boardD :=
        Board.ext (by decide) (by decide)
      have hto : (boardM2.playH (0, 0) (by decide)).toAffineForm = boardD.toAffineForm := by
        rw [← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
      rw [hc, nimstringMoveLeft_true, hto]
      exact ⟨boardD.toAffineForm, rfl, boardD.toAffineForm_isAffineImpartial,
        boardD_impartialEquiv_zero⟩
    · have hc : isCarryOn boardM2 (boardM2.playH (3, 0) (by decide)) = true := by decide
      have hdrop : (boardM2.playH (3, 0) (by decide)).vflip.dropTopBox = boardD :=
        Board.ext (by decide) (by decide)
      have hto : (boardM2.playH (3, 0) (by decide)).toAffineForm = boardD.toAffineForm := by
        rw [← (boardM2.playH (3, 0) (by decide)).vflip_toAffineForm,
          ← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
      rw [hc, nimstringMoveLeft_true, hto]
      exact ⟨boardD.toAffineForm, rfl, boardD.toAffineForm_isAffineImpartial,
        boardD_impartialEquiv_zero⟩
  · have he_eq : e = (1, 0) := by
      have : boardM2.availVEdges = {(1, 0)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn boardM2 (boardM2.playV (1, 0) (by decide)) = true := by decide
    have hM2 : boardM2.playV (1, 0) (by decide) = boardM2Mid := Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_true, hM2]
    exact ⟨boardM2Mid.toAffineForm, rfl, boardM2Mid.toAffineForm_isAffineImpartial,
      boardM2Mid_impartialEquiv_zero⟩

theorem boardM_impartialEquiv_star :
    boardM.toAffineForm.protectedNimberIndices = {k : ℕ | k ≠ 1} ∧
    boardM.toAffineForm.ImpartialEquiv (nimber 1) := by
  have hne : boardM.availHEdges.Nonempty ∨ boardM.availVEdges.Nonempty := .inl ⟨(0, 0), by decide⟩
  have hmemL : mkPair posInf boardL.toAffineForm ∈ boardM.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff boardM hne]
    refine .inl ⟨(0, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn boardM (boardM.playH (0, 0) (by decide)) = true := by decide
    have hdrop : (boardM.playH (0, 0) (by decide)).dropTopBox = boardL :=
      Board.ext (by decide) (by decide)
    have hto : (boardM.playH (0, 0) (by decide)).toAffineForm = boardL.toAffineForm := by
      rw [← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
    rw [hc, nimstringMoveLeft_true, hto]
  refine impartialEquiv_star_of_check_star boardM.toAffineForm_isAffineImpartial
    boardM.not_isLeftCheck_toAffineForm hmemL boardL.toAffineForm_isAffineImpartial
    boardL_impartialEquiv_star fun x hx => ?_
  rw [Board.mem_leftOptions_toAffineForm_iff boardM hne] at hx
  rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
  · have he_cases : e = (0, 0) ∨ e = (2, 0) ∨ e = (3, 0) := by
      have : boardM.availHEdges = {(0, 0), (2, 0), (3, 0)} := by decide
      simpa [this] using he_av
    rcases he_cases with rfl | rfl | rfl
    · have hc : isCarryOn boardM (boardM.playH (0, 0) (by decide)) = true := by decide
      have hdrop : (boardM.playH (0, 0) (by decide)).dropTopBox = boardL :=
        Board.ext (by decide) (by decide)
      have hto : (boardM.playH (0, 0) (by decide)).toAffineForm = boardL.toAffineForm := by
        rw [← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
      rw [hc, nimstringMoveLeft_true, hto]
      exact .inr ⟨boardL.toAffineForm, rfl, boardL.toAffineForm_isAffineImpartial,
        boardL_impartialEquiv_star⟩
    · have hc : isCarryOn boardM (boardM.playH (2, 0) (by decide)) = false := by decide
      have hM2 : boardM.playH (2, 0) (by decide) = boardM2 := Board.ext (by decide) (by decide)
      rw [hc, nimstringMoveLeft_false, hM2]
      exact .inl ⟨Board.not_isLeftCheck_toAffineForm _, boardM2.toAffineForm_isAffineImpartial,
        .inl boardM2_impartialEquiv_zero⟩
    · have hc : isCarryOn boardM (boardM.playH (3, 0) (by decide)) = false := by decide
      have hK : boardM.playH (3, 0) (by decide) = boardK := Board.ext (by decide) (by decide)
      rw [hc, nimstringMoveLeft_false, hK]
      exact .inl ⟨Board.not_isLeftCheck_toAffineForm _, boardK.toAffineForm_isAffineImpartial,
        .inr boardK_impartialEquiv_moon⟩
  · have he_eq : e = (1, 0) := by
      have : boardM.availVEdges = {(1, 0)} := by decide
      simpa [this] using he_av
    subst he_eq
    have hc : isCarryOn boardM (boardM.playV (1, 0) (by decide)) = false := by decide
    have hJ : boardM.playV (1, 0) (by decide) = boardJ := Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_false, hJ]
    exact .inl ⟨Board.not_isLeftCheck_toAffineForm _, boardJ.toAffineForm_isAffineImpartial,
      .inr boardJ_impartialEquiv_moon⟩

/-- Figure 12 (n): $3 \times 1$ board missing `(0, 0)H`, `(1, 0)H`, `(2, 0)H`, and `(1, 0)V`. -/
@[expose] def boardN : Board 3 1 where
  hEdges := {(3, 0)}
  vEdges := {(0, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

theorem boardN_eval :
    boardN.toAffineForm.immediateNimberIndices = ∅ ∧
    boardN.toAffineForm.protectedNimberIndices = {k : ℕ | k ≠ 1} ∧
    boardN.toAffineForm.ImpartialEquiv (nimber 1) := by
  have hne : boardN.availHEdges.Nonempty ∨ boardN.availVEdges.Nonempty := .inl ⟨(2, 0), by decide⟩
  have hmemL : mkPair posInf boardL.toAffineForm ∈ boardN.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff boardN hne]
    refine .inl ⟨(2, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn boardN (boardN.playH (2, 0) (by decide)) = true := by decide
    have hdrop : (boardN.playH (2, 0) (by decide)).vflip.dropTopBox = boardL :=
      Board.ext (by decide) (by decide)
    have hto : (boardN.playH (2, 0) (by decide)).toAffineForm = boardL.toAffineForm := by
      rw [← (boardN.playH (2, 0) (by decide)).vflip_toAffineForm,
        ← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
    rw [hc, nimstringMoveLeft_true, hto]
  have hall : ∀ x ∈ boardN.toAffineForm.leftOptions,
      (¬ x.IsLeftCheck ∧ x.IsAffineImpartial ∧
        (x.ImpartialEquiv zeroForm ∨ x.ImpartialEquiv moonForm)) ∨
      (∃ z, x = mkPair posInf z ∧ z.IsAffineImpartial ∧ z.ImpartialEquiv (nimber 1)) := by
    intro x hx
    rw [Board.mem_leftOptions_toAffineForm_iff boardN hne] at hx
    rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
    · have he_cases : e = (0, 0) ∨ e = (1, 0) ∨ e = (2, 0) := by
        have : boardN.availHEdges = {(0, 0), (1, 0), (2, 0)} := by decide
        simpa [this] using he_av
      rcases he_cases with rfl | rfl | rfl
      · have hc : isCarryOn boardN (boardN.playH (0, 0) (by decide)) = false := by decide
        have hI : boardN.playH (0, 0) (by decide) = boardI := Board.ext (by decide) (by decide)
        rw [hc, nimstringMoveLeft_false, hI]
        exact .inl ⟨Board.not_isLeftCheck_toAffineForm _, boardI.toAffineForm_isAffineImpartial,
          .inr boardI_impartialEquiv_moon⟩
      · have hc : isCarryOn boardN (boardN.playH (1, 0) (by decide)) = false := by decide
        have hK : boardN.playH (1, 0) (by decide) = boardK := Board.ext (by decide) (by decide)
        rw [hc, nimstringMoveLeft_false, hK]
        exact .inl ⟨Board.not_isLeftCheck_toAffineForm _, boardK.toAffineForm_isAffineImpartial,
          .inr boardK_impartialEquiv_moon⟩
      · have hc : isCarryOn boardN (boardN.playH (2, 0) (by decide)) = true := by decide
        have hdrop : (boardN.playH (2, 0) (by decide)).vflip.dropTopBox = boardL :=
          Board.ext (by decide) (by decide)
        have hto : (boardN.playH (2, 0) (by decide)).toAffineForm = boardL.toAffineForm := by
          rw [← (boardN.playH (2, 0) (by decide)).vflip_toAffineForm,
            ← Board.dropTopBox_toAffineForm _ (by decide), hdrop]
        rw [hc, nimstringMoveLeft_true, hto]
        exact .inr ⟨boardL.toAffineForm, rfl, boardL.toAffineForm_isAffineImpartial,
          boardL_impartialEquiv_star⟩
    · have he_eq : e = (1, 0) := by
        have : boardN.availVEdges = {(1, 0)} := by decide
        simpa [this] using he_av
      subst he_eq
      have hc : isCarryOn boardN (boardN.playV (1, 0) (by decide)) = false := by decide
      have hH : boardN.playV (1, 0) (by decide) = boardH := Board.ext (by decide) (by decide)
      rw [hc, nimstringMoveLeft_false, hH]
      exact .inl ⟨Board.not_isLeftCheck_toAffineForm _, boardH.toAffineForm_isAffineImpartial,
        .inr boardH_impartialEquiv_moon⟩
  have hstar := impartialEquiv_star_of_check_star boardN.toAffineForm_isAffineImpartial
    boardN.not_isLeftCheck_toAffineForm hmemL boardL.toAffineForm_isAffineImpartial
    boardL_impartialEquiv_star hall
  have himm : boardN.toAffineForm.immediateNimberIndices = ∅ := by
    ext k; simp only [mem_immediateNimberIndices, Finset.notMem_empty, iff_false]
    rintro ⟨x, hx, hximp, hxp⟩
    rcases hall x hx with ⟨_, _, _ | hm⟩ | ⟨z, rfl, hz, _⟩
    · rw [Board.mem_leftOptions_toAffineForm_iff boardN hne] at hx
      rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
      · have he_cases : e = (0, 0) ∨ e = (1, 0) ∨ e = (2, 0) := by
          have : boardN.availHEdges = {(0, 0), (1, 0), (2, 0)} := by decide
          simpa [this] using he_av
        rcases he_cases with rfl | rfl | rfl
        · have hc : isCarryOn boardN (boardN.playH (0, 0) (by decide)) = false := by decide
          have hI : boardN.playH (0, 0) (by decide) = boardI := Board.ext (by decide) (by decide)
          rw [hc, nimstringMoveLeft_false, hI] at hxp
          have ho := boardI_impartialEquiv_moon (nimber k) (isAffineImpartial_nimber k)
          have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
            (isSymmetric_nimber k).outcome_next_or_previous
          rw [hxp, hmn] at ho; cases ho
        · have hc : isCarryOn boardN (boardN.playH (1, 0) (by decide)) = false := by decide
          have hK : boardN.playH (1, 0) (by decide) = boardK := Board.ext (by decide) (by decide)
          rw [hc, nimstringMoveLeft_false, hK] at hxp
          have ho := boardK_impartialEquiv_moon (nimber k) (isAffineImpartial_nimber k)
          have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
            (isSymmetric_nimber k).outcome_next_or_previous
          rw [hxp, hmn] at ho; cases ho
        · have hc : isCarryOn boardN (boardN.playH (2, 0) (by decide)) = true := by decide
          rw [hc, nimstringMoveLeft_true] at hxp hximp
          have hsym := hximp.isSymmetric.rightOptions_eq
          have hm : conj posInf ∈
              (mkPair posInf (boardN.playH (2, 0) (by decide)).toAffineForm).rightOptions := by
            rw [hsym]; exact Finset.mem_image_of_mem _ (by simp)
          rw [conj_posInf, rightOptions_mkPair, Finset.mem_singleton] at hm
          exact ((isFiniteForm_def _).mp (Board.toAffineForm_isFiniteForm _)).2 hm.symm
      · have he_eq : e = (1, 0) := by
          have : boardN.availVEdges = {(1, 0)} := by decide
          simpa [this] using he_av
        subst he_eq
        have hc : isCarryOn boardN (boardN.playV (1, 0) (by decide)) = false := by decide
        have hH : boardN.playV (1, 0) (by decide) = boardH := Board.ext (by decide) (by decide)
        rw [hc, nimstringMoveLeft_false, hH] at hxp
        have ho := boardH_impartialEquiv_moon (nimber k) (isAffineImpartial_nimber k)
        have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
          (isSymmetric_nimber k).outcome_next_or_previous
        rw [hxp, hmn] at ho; cases ho
    · have ho := hm (nimber k) (isAffineImpartial_nimber k)
      have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
        (isSymmetric_nimber k).outcome_next_or_previous
      rw [hxp, hmn] at ho; cases ho
    · have hsym := hximp.isSymmetric.rightOptions_eq
      have hm : conj posInf ∈ (mkPair posInf z).rightOptions := by
        rw [hsym]; exact Finset.mem_image_of_mem _ (by simp)
      rw [conj_posInf, rightOptions_mkPair, Finset.mem_singleton] at hm
      exact ((isFiniteForm_def z).mp hz.isFiniteForm).2 hm.symm
  exact ⟨himm, hstar.1, hstar.2⟩

/-- Figures 6 & 13 ($H$): $3 \times 1$ target Nimstring board (`hEdges = ∅`,
`vEdges = {(0, 0), (2, 0), (0, 1), (1, 1), (2, 1)}`) with value $*2$. -/
@[expose] def targetBoard : Board 3 1 where
  hEdges := ∅
  vEdges := {(0, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
  h_valid := by decide
  v_valid := by decide

theorem targetBoard_eval :
    targetBoard.toAffineForm.immediateNimberIndices = {0, 1} ∧
    targetBoard.toAffineForm.protectedNimberIndices = ∅ ∧
    targetBoard.toAffineForm.ImpartialEquiv (nimber 2) := by
  have hne : targetBoard.availHEdges.Nonempty ∨ targetBoard.availVEdges.Nonempty :=
    .inl ⟨(0, 0), by decide⟩
  have hmem0 : boardC.toAffineForm ∈ targetBoard.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff targetBoard hne]
    refine .inr ⟨(1, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn targetBoard (targetBoard.playV (1, 0) (by decide)) = false := by decide
    have hC : targetBoard.playV (1, 0) (by decide) = boardC := Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_false, hC]
  have hmem1 : boardN.toAffineForm ∈ targetBoard.toAffineForm.leftOptions := by
    rw [Board.mem_leftOptions_toAffineForm_iff targetBoard hne]
    refine .inl ⟨(3, 0), by decide, by decide, ?_⟩
    have hc : isCarryOn targetBoard (targetBoard.playH (3, 0) (by decide)) = false := by decide
    have hN : targetBoard.playH (3, 0) (by decide) = boardN := Board.ext (by decide) (by decide)
    rw [hc, nimstringMoveLeft_false, hN]
  have hq : ∀ x ∈ targetBoard.toAffineForm.leftOptions, x.IsQuiet := by
    intro x hx
    rw [Board.mem_leftOptions_toAffineForm_iff targetBoard hne] at hx
    rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
    · have he_cases : e = (0, 0) ∨ e = (1, 0) ∨ e = (2, 0) ∨ e = (3, 0) := by
        have : targetBoard.availHEdges = {(0, 0), (1, 0), (2, 0), (3, 0)} := by decide
        simpa [this] using he_av
      rcases he_cases with rfl | rfl | rfl | rfl
      · have hc : isCarryOn targetBoard (targetBoard.playH (0, 0) (by decide)) = false := by decide
        rw [hc, nimstringMoveLeft_false]; exact Board.isQuiet_toAffineForm _
      · have hc : isCarryOn targetBoard (targetBoard.playH (1, 0) (by decide)) = false := by decide
        rw [hc, nimstringMoveLeft_false]; exact Board.isQuiet_toAffineForm _
      · have hc : isCarryOn targetBoard (targetBoard.playH (2, 0) (by decide)) = false := by decide
        rw [hc, nimstringMoveLeft_false]; exact Board.isQuiet_toAffineForm _
      · have hc : isCarryOn targetBoard (targetBoard.playH (3, 0) (by decide)) = false := by decide
        rw [hc, nimstringMoveLeft_false]; exact Board.isQuiet_toAffineForm _
    · have he_eq : e = (1, 0) := by
        have : targetBoard.availVEdges = {(1, 0)} := by decide
        simpa [this] using he_av
      subst he_eq
      have hc : isCarryOn targetBoard (targetBoard.playV (1, 0) (by decide)) = false := by decide
      rw [hc, nimstringMoveLeft_false]; exact Board.isQuiet_toAffineForm _
  have hall : ∀ x ∈ targetBoard.toAffineForm.leftOptions, x.IsAffineImpartial ∧
      (x.ImpartialEquiv zeroForm ∨ x.ImpartialEquiv (nimber 1)) := by
    intro x hx
    rw [Board.mem_leftOptions_toAffineForm_iff targetBoard hne] at hx
    rcases hx with ⟨e, _, he_av, rfl⟩ | ⟨e, _, he_av, rfl⟩
    · have he_cases : e = (0, 0) ∨ e = (1, 0) ∨ e = (2, 0) ∨ e = (3, 0) := by
        have : targetBoard.availHEdges = {(0, 0), (1, 0), (2, 0), (3, 0)} := by decide
        simpa [this] using he_av
      rcases he_cases with rfl | rfl | rfl | rfl
      · have hc : isCarryOn targetBoard (targetBoard.playH (0, 0) (by decide)) = false := by decide
        have hv : (targetBoard.playH (0, 0) (by decide)).vflip = boardN :=
          Board.ext (by decide) (by decide)
        have hto : (targetBoard.playH (0, 0) (by decide)).toAffineForm = boardN.toAffineForm := by
          rw [← (targetBoard.playH (0, 0) (by decide)).vflip_toAffineForm, hv]
        rw [hc, nimstringMoveLeft_false, hto]
        exact ⟨boardN.toAffineForm_isAffineImpartial, .inr boardN_eval.2.2⟩
      · have hc : isCarryOn targetBoard (targetBoard.playH (1, 0) (by decide)) = false := by decide
        have hM : targetBoard.playH (1, 0) (by decide) = boardM := Board.ext (by decide) (by decide)
        rw [hc, nimstringMoveLeft_false, hM]
        exact ⟨boardM.toAffineForm_isAffineImpartial, .inr boardM_impartialEquiv_star.2⟩
      · have hc : isCarryOn targetBoard (targetBoard.playH (2, 0) (by decide)) = false := by decide
        have hv : (targetBoard.playH (2, 0) (by decide)).vflip = boardM :=
          Board.ext (by decide) (by decide)
        have hto : (targetBoard.playH (2, 0) (by decide)).toAffineForm = boardM.toAffineForm := by
          rw [← (targetBoard.playH (2, 0) (by decide)).vflip_toAffineForm, hv]
        rw [hc, nimstringMoveLeft_false, hto]
        exact ⟨boardM.toAffineForm_isAffineImpartial, .inr boardM_impartialEquiv_star.2⟩
      · have hc : isCarryOn targetBoard (targetBoard.playH (3, 0) (by decide)) = false := by decide
        have hN : targetBoard.playH (3, 0) (by decide) = boardN := Board.ext (by decide) (by decide)
        rw [hc, nimstringMoveLeft_false, hN]
        exact ⟨boardN.toAffineForm_isAffineImpartial, .inr boardN_eval.2.2⟩
    · have he_eq : e = (1, 0) := by
        have : targetBoard.availVEdges = {(1, 0)} := by decide
        simpa [this] using he_av
      subst he_eq
      have hc : isCarryOn targetBoard (targetBoard.playV (1, 0) (by decide)) = false := by decide
      have hC : targetBoard.playV (1, 0) (by decide) = boardC := Board.ext (by decide) (by decide)
      rw [hc, nimstringMoveLeft_false, hC]
      exact ⟨boardC.toAffineForm_isAffineImpartial, .inl boardC_impartialEquiv_zero⟩
  exact impartialEquiv_two_of_quiet_zero_one targetBoard.toAffineForm_isAffineImpartial hq
    hmem0 boardC.toAffineForm_isAffineImpartial boardC_impartialEquiv_zero
    hmem1 boardN.toAffineForm_isAffineImpartial boardN_eval.2.2 hall

theorem targetBoard_impartialEquiv_two : targetBoard.toAffineForm.ImpartialEquiv (nimber 2) :=
  targetBoard_eval.2.2

/-- Section 1.1: `boardF + targetBoard ∈ \mathscr{N}`, and playing the entailing middle bar
`(1, 0)H` in `boardF` is a winning Left first move in `boardF + targetBoard`. -/
theorem boardF_add_targetBoard_outcome_next :
    (boardF.toAffineForm + targetBoard.toAffineForm).outcome = .next := by
  have heq :=
    (boardF_impartialEquiv_moon.add_right targetBoard.toAffineForm_isAffineImpartial).trans
      (targetBoard_impartialEquiv_two.add_left isAffineImpartial_moonForm)
  have hout := heq (nimber 0) (isAffineImpartial_nimber 0)
  rw [nimber_zero, outcome_add_zeroForm, outcome_add_zeroForm] at hout
  have hmn := isLoony_moonForm (nimber 2) (isConwayForm_nimber 2).isQuiet
    (isSymmetric_nimber 2).outcome_next_or_previous
  exact hout.trans hmn

theorem boardF_carryOn_add_targetBoard_outcome_left :
    (nimstringMoveLeft (isCarryOn boardF (boardF.playH (1, 0) (by decide)))
        (boardF.playH (1, 0) (by decide)).toAffineForm +
      targetBoard.toAffineForm).outcome = .left := by
  have hc : isCarryOn boardF (boardF.playH (1, 0) (by decide)) = true := by decide
  have hdrop : (boardF.playH (1, 0) (by decide)).vflip.dropTopBox = boardA.vflip :=
    Board.ext (by decide) (by decide)
  have hto : (boardF.playH (1, 0) (by decide)).toAffineForm = boardA.toAffineForm := by
    rw [← (boardF.playH (1, 0) (by decide)).vflip_toAffineForm,
      ← Board.dropTopBox_toAffineForm _ (by decide), hdrop, Board.vflip_toAffineForm]
  rw [hc, nimstringMoveLeft_true, hto,
    checkPair_posInf_add_quiet_outcome_left_iff boardA.toAffineForm_isAffineImpartial
      targetBoard.toAffineForm_isAffineImpartial (Board.isQuiet_toAffineForm _)]
  have heq :=
    (boardA_impartialEquiv_zero.add_right targetBoard.toAffineForm_isAffineImpartial).trans
      (targetBoard_impartialEquiv_two.add_left isAffineImpartial_zeroForm)
  have hout := heq (nimber 0) (isAffineImpartial_nimber 0)
  have h2 := outcome_nimber_add_nimber_of_ne (by decide : (2 : ℕ) ≠ 0)
  rw [nimber_zero, outcome_add_zeroForm] at hout h2
  rw [outcome_add_zeroForm, outcome_zeroForm_add] at hout
  rw [hout, h2]; decide

end Nimstring

end Papers.arxiv_2101_11699
