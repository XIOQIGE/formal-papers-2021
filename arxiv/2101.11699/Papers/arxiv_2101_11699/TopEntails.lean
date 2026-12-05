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
# Top Entails Case Study

Formalization of Section 1.2 and Section 5 ("Case study: Top Entails") of Urban Larsson, Richard J.
Nowakowski, and Carlos P. Santos, *Impartial games with entailing moves*, arXiv:2101.11699 (v1),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.11699».AffineForm.topEntailsStack`: canonical literal form $\boldsymbol{n}$
  of a Top Entails stack of size $n$ in $\mathbb{Im}^\infty$, built recursively from splitting into
  $\boldsymbol{l} + \boldsymbol{r}$ ($l + r = n$, $l, r > 0$) and entailing top-token removal
  $\{\infty \mid (\boldsymbol{n-1})^{\mathcal{R}}\}$ and
  $\{(\boldsymbol{n-1})^{\mathcal{L}} \mid \overline{\infty}\}$.
- `Papers.«arxiv-2101.11699».AffineForm.isAffineImpartial_topEntailsStack`: every stack
  $\boldsymbol{n}$ belongs to $\mathbb{Im}^\infty$.
- `Papers.«arxiv-2101.11699».AffineForm.leftEntailOption_add_nimber_outcome_left_iff`: universal
  protection-duality theorem showing $(\{\infty \mid G^{\mathcal{R}}\} + *k) \in \mathscr{L}$
  iff $k \notin \mathcal{G}(S_G \cup P_G)$ for every quiet $G \in \mathbb{Im}^\infty$.
- `Papers.«arxiv-2101.11699».AffineForm.topEntails_protected_recurrence` and
  `topEntails_split_recurrence`: the Top Entails slick recurrence computing
  $P_{\boldsymbol{n}} = \mathbb{nim} \setminus (S_{\boldsymbol{n-1}} \cup P_{\boldsymbol{n-1}})$
  and $S_{\boldsymbol{n}} = \{\mathcal{G}(\boldsymbol{l} + \boldsymbol{r}) \mid l + r = n,
  l, r > 0, \boldsymbol{l} \neq \moon, \boldsymbol{r} \neq \moon\}$ for all $n > 0$.
- `Papers.«arxiv-2101.11699».AffineForm.topEntails_eq_moon_iff_subset`: moon-inclusion criterion
  $\boldsymbol{n} =_{\mathbb{Im}^\infty} \moon \iff S_{\boldsymbol{n-1}} \cup P_{\boldsymbol{n-1}}
  \subseteq S_{\boldsymbol{n}}$ for $n > 0$.
- `Papers.«arxiv-2101.11699».AffineForm.topEntails_spragueGrundy_table`,
  `topEntails_immediate_table`, `topEntails_protected_table`, and `topEntails_excl_table`:
  verified values $\mathcal{G}(\boldsymbol{n})$, $S_{\boldsymbol{n}}$, $P_{\boldsymbol{n}}$, and
  $S_{\boldsymbol{n}} \cup P_{\boldsymbol{n}}$ for $n = 0, \dots, 12$.

## Source correspondence

- Section 1.2 ("The ruleset Top Entails") and Section 5 (`sec:topentail`), Theorem 36
  (`th:slick`), stack evaluations $n = 0, \dots, 12$, and the Section 5 moon-inclusion
  criterion of `arXiv:2101.11699v1`.

## Formalization notes

- Section 5 (`Inf_Imp_Jan27.tex:807`) writes $P_{\boldsymbol{6}} = \mathbb{nim} \setminus
  \{0, *\}$ in the evaluation of $\boldsymbol{7}$ instead of $P_{\boldsymbol{7}}$; corrected in
  `topEntailsStack_seven_protected` (matching the Section 5 table) with disproof
  `topEntailsStack_six_protected_ne_compl_zero_one`.
-/

public section

namespace Papers.arxiv_2101_11699

namespace AffineForm

/-! ### Top Entails literal stack forms $\boldsymbol{n}$ -/

/-- Left entailing top-removal option $\{\infty \mid G^{\mathcal{R}}\}$ for $G = \boldsymbol{n}$. -/
@[expose] def leftEntailOption (G : AffineForm) (hG : G.IsFiniteForm) : AffineForm :=
  mk {posInf} G.rightOptions (Finset.singleton_nonempty posInf)
    (rightOptions_nonempty_iff.mpr hG)

/-- Right entailing top-removal option $\{G^{\mathcal{L}} \mid \overline{\infty}\}$ for
$G = \boldsymbol{n}$. -/
@[expose] def rightEntailOption (G : AffineForm) (hG : G.IsFiniteForm) : AffineForm :=
  mk G.leftOptions {negInf} (leftOptions_nonempty_iff.mpr hG)
    (Finset.singleton_nonempty negInf)

@[simp] theorem isFiniteForm_leftEntailOption (G : AffineForm) (hG : G.IsFiniteForm) :
    (leftEntailOption G hG).IsFiniteForm :=
  isFiniteForm_mk _ _ _ _

@[simp] theorem isFiniteForm_rightEntailOption (G : AffineForm) (hG : G.IsFiniteForm) :
    (rightEntailOption G hG).IsFiniteForm :=
  isFiniteForm_mk _ _ _ _

@[simp, grind =] theorem leftOptions_leftEntailOption (G : AffineForm) (hG : G.IsFiniteForm) :
    (leftEntailOption G hG).leftOptions = {posInf} :=
  leftOptions_mk _ _ _ _

@[simp, grind =] theorem rightOptions_leftEntailOption (G : AffineForm) (hG : G.IsFiniteForm) :
    (leftEntailOption G hG).rightOptions = G.rightOptions :=
  rightOptions_mk _ _ _ _

@[simp, grind =] theorem leftOptions_rightEntailOption (G : AffineForm) (hG : G.IsFiniteForm) :
    (rightEntailOption G hG).leftOptions = G.leftOptions :=
  leftOptions_mk _ _ _ _

@[simp, grind =] theorem rightOptions_rightEntailOption (G : AffineForm) (hG : G.IsFiniteForm) :
    (rightEntailOption G hG).rightOptions = {negInf} :=
  rightOptions_mk _ _ _ _

@[simp] theorem conj_leftEntailOption {G : AffineForm} (hG : G.IsFiniteForm)
    (hGsym : G.IsSymmetric) :
    conj (leftEntailOption G hG) = rightEntailOption G hG := by
  have hcfin := isFiniteForm_conj.mpr (isFiniteForm_leftEntailOption G hG)
  have h1 := mk_leftOptions_rightOptions hcfin
  have h2 := mk_leftOptions_rightOptions (isFiniteForm_rightEntailOption G hG)
  calc conj (leftEntailOption G hG)
      = mk (conj (leftEntailOption G hG)).leftOptions
          (conj (leftEntailOption G hG)).rightOptions
          (leftOptions_nonempty_iff.mpr hcfin) (rightOptions_nonempty_iff.mpr hcfin) := h1.symm
    _ = mk (rightEntailOption G hG).leftOptions (rightEntailOption G hG).rightOptions
          (leftOptions_nonempty_iff.mpr (isFiniteForm_rightEntailOption G hG))
          (rightOptions_nonempty_iff.mpr (isFiniteForm_rightEntailOption G hG)) := by
        rw [mk_eq_mk, leftOptions_conj, rightOptions_conj, rightOptions_leftEntailOption,
          leftOptions_leftEntailOption, leftOptions_rightEntailOption,
          rightOptions_rightEntailOption, Finset.image_singleton, conj_posInf]
        exact ⟨hGsym.leftOptions_eq.symm, rfl⟩
    _ = rightEntailOption G hG := h2

@[simp] theorem conj_rightEntailOption {G : AffineForm} (hG : G.IsFiniteForm)
    (hGsym : G.IsSymmetric) :
    conj (rightEntailOption G hG) = leftEntailOption G hG := by
  rw [← conj_leftEntailOption hG hGsym, conj_conj]

@[simp] theorem isLeftCheck_leftEntailOption (G : AffineForm) (hG : G.IsFiniteForm) :
    (leftEntailOption G hG).IsLeftCheck := by
  rw [isLeftCheck_def, leftOptions_leftEntailOption]
  exact Finset.mem_singleton_self posInf

@[simp] theorem isRightCheck_rightEntailOption (G : AffineForm) (hG : G.IsFiniteForm) :
    (rightEntailOption G hG).IsRightCheck := by
  rw [isRightCheck_def, rightOptions_rightEntailOption]
  exact Finset.mem_singleton_self negInf

private def topEntailsStackWithProof : ℕ → { G : AffineForm // G.IsFiniteForm }
  | 0 => ⟨zeroForm, isFiniteForm_zeroForm⟩
  | m + 1 =>
    let prev := topEntailsStackWithProof m
    let splits := (Finset.range m).attach.image fun ⟨j, hj⟩ =>
      have : j < m := Finset.mem_range.mp hj
      (topEntailsStackWithProof (j + 1)).1 + (topEntailsStackWithProof (m - j)).1
    let L := insert (leftEntailOption prev.1 prev.2) splits
    let R := insert (rightEntailOption prev.1 prev.2) splits
    ⟨mk L R (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _), isFiniteForm_mk _ _ _ _⟩
termination_by n => n

/-- Canonical literal form $\boldsymbol{n}$ of a Top Entails stack of size $n$ in
$\mathbb{Im}^\infty$: $\boldsymbol{0} = 0 = \{\overline{\infty} \mid \infty\}$, and for $n = m + 1$,
$\boldsymbol{n} = \{\boldsymbol{l} + \boldsymbol{r}, \{\infty \mid (\boldsymbol{m})^{\mathcal{R}}\}
\mid \boldsymbol{l} + \boldsymbol{r}, \{(\boldsymbol{m})^{\mathcal{L}} \mid \overline{\infty}\}\}$,
where $l, r \ge 1$ range over $l + r = n$. -/
def topEntailsStack (n : ℕ) : AffineForm :=
  (topEntailsStackWithProof n).1

@[simp, grind =] theorem topEntailsStack_zero : topEntailsStack 0 = zeroForm := by
  rw [topEntailsStack, topEntailsStackWithProof]

@[simp] theorem isFiniteForm_topEntailsStack (n : ℕ) : (topEntailsStack n).IsFiniteForm :=
  (topEntailsStackWithProof n).2

/-- Splitting options finset for `topEntailsStack (m + 1)`. -/
def topEntailsSplits (m : ℕ) : Finset AffineForm :=
  (Finset.range m).image fun j => topEntailsStack (j + 1) + topEntailsStack (m - j)

theorem mem_topEntailsSplits_iff {m : ℕ} {x : AffineForm} :
    x ∈ topEntailsSplits m ↔
      ∃ l r, 0 < l ∧ 0 < r ∧ l + r = m + 1 ∧
        x = topEntailsStack l + topEntailsStack r := by
  simp only [topEntailsSplits, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, m - j, Nat.succ_pos j, Nat.sub_pos_of_lt hj, by omega, rfl⟩
  · rintro ⟨l, r, hl, hr, hsum, rfl⟩
    refine ⟨l - 1, by omega, ?_⟩
    have h1 : l - 1 + 1 = l := by omega
    have h2 : m - (l - 1) = r := by omega
    rw [h1, h2]

private lemma topEntailsSplits_attach_eq (m : ℕ) :
    ((Finset.range m).attach.image fun ⟨j, hj⟩ =>
      have : j < m := Finset.mem_range.mp hj
      (topEntailsStackWithProof (j + 1)).1 + (topEntailsStackWithProof (m - j)).1) =
      topEntailsSplits m := by
  ext x
  simp only [topEntailsSplits, topEntailsStack, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h⟩⟩

@[simp, grind =] theorem leftOptions_topEntailsStack_succ (m : ℕ) :
    (topEntailsStack (m + 1)).leftOptions =
      insert (leftEntailOption (topEntailsStack m) (isFiniteForm_topEntailsStack m))
        (topEntailsSplits m) := by
  rw [topEntailsStack, topEntailsStackWithProof, leftOptions_mk, topEntailsSplits_attach_eq]
  rfl

@[simp, grind =] theorem rightOptions_topEntailsStack_succ (m : ℕ) :
    (topEntailsStack (m + 1)).rightOptions =
      insert (rightEntailOption (topEntailsStack m) (isFiniteForm_topEntailsStack m))
        (topEntailsSplits m) := by
  rw [topEntailsStack, topEntailsStackWithProof, rightOptions_mk, topEntailsSplits_attach_eq]
  rfl

theorem isAffineImpartial_topEntailsStack (n : ℕ) : (topEntailsStack n).IsAffineImpartial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [topEntailsStack_zero]; exact isAffineImpartial_zeroForm
    | succ m =>
      have ih_prev : (topEntailsStack m).IsAffineImpartial := ih m (Nat.lt_succ_self m)
      have hsym_splits : ∀ x ∈ topEntailsSplits m, x.IsAffineImpartial := by
        intro x hx
        obtain ⟨l, r, _, _, hsum, rfl⟩ := mem_topEntailsSplits_iff.mp hx
        exact (ih l (by omega)).add (ih r (by omega))
      have hsym_self : (topEntailsStack (m + 1)).IsSymmetric := by
        refine ⟨isFiniteForm_topEntailsStack (m + 1), ?_⟩
        rw [leftOptions_topEntailsStack_succ, rightOptions_topEntailsStack_succ,
          Finset.image_insert, conj_leftEntailOption _ ih_prev.isSymmetric]
        congr 1
        ext z; simp only [Finset.mem_image]
        exact ⟨fun hz => ⟨z, hz, (hsym_splits z hz).isSymmetric.conj_eq⟩,
               fun ⟨w, hw, hz⟩ => by rw [← hz, (hsym_splits w hw).isSymmetric.conj_eq]; exact hw⟩
      refine ⟨hsym_self, fun F hF hFq => ?_⟩
      have hmk := mk_leftOptions_rightOptions (isFiniteForm_topEntailsStack (m + 1))
      have hF' : F.Follower (mk (topEntailsStack (m + 1)).leftOptions
          (topEntailsStack (m + 1)).rightOptions
          (leftOptions_nonempty_iff.mpr (isFiniteForm_topEntailsStack (m + 1)))
          (rightOptions_nonempty_iff.mpr (isFiniteForm_topEntailsStack (m + 1)))) := by
        rwa [hmk]
      rw [follower_mk_iff] at hF'
      rcases hF' with hfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
      · rw [hfl, hmk]; exact hsym_self
      · rw [leftOptions_topEntailsStack_succ, Finset.mem_insert] at hy
        rcases hy with rfl | hsp
        · rw [leftEntailOption, follower_mk_iff] at hFy
          rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
          · exact absurd (by simp [isLeftCheck_def]) hFq.1.2
          · rw [Finset.mem_singleton] at hu; subst hu
            rw [follower_posInf_iff] at hFu; exact absurd hFu hFq.1.1
          · exact ih_prev.2 F (hFu.tail (Or.inr hu)) hFq
        · exact (hsym_splits y hsp).2 F hFy hFq
      · rw [rightOptions_topEntailsStack_succ, Finset.mem_insert] at hy
        rcases hy with rfl | hsp
        · rw [rightEntailOption, follower_mk_iff] at hFy
          rcases hFy with rfl | ⟨u, hu, hFu⟩ | ⟨u, hu, hFu⟩
          · exact absurd (by simp [isRightCheck_def]) hFq.2.2
          · exact ih_prev.2 F (hFu.tail (Or.inl hu)) hFq
          · rw [Finset.mem_singleton] at hu; subst hu
            rw [follower_negInf_iff] at hFu; exact absurd hFu hFq.2.1
        · exact (hsym_splits y hsp).2 F hFy hFq

/-! ### Slick recurrence for Top Entails -/

theorem topEntails_zero_immediate : (topEntailsStack 0).immediateNimberIndices = ∅ := by
  ext n; simp only [mem_immediateNimberIndices, topEntailsStack_zero, leftOptions_zeroForm,
    Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨x, rfl, hneg, _⟩
  exact ((isFiniteForm_def negInf).mp hneg.isFiniteForm).2 rfl

theorem topEntails_zero_protected : (topEntailsStack 0).protectedNimberIndices = ∅ := by
  ext n
  have hnlc : ¬ (topEntailsStack 0).IsLeftCheck := by
    simp [isLeftCheck_def, topEntailsStack_zero, leftOptions_zeroForm]
  rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
  simp [topEntailsStack_zero, leftOptions_zeroForm, isLeftCheck_def]

/-- Universal protection-duality theorem: for any quiet $G \in \mathbb{Im}^\infty$ and any
$k \in \mathbb{N}$, $(\{\infty \mid G^{\mathcal{R}}\} + *k) \in \mathscr{L}$ if and only if
$k \notin \mathcal{G}(S_G \cup P_G)$. -/
theorem leftEntailOption_add_nimber_outcome_left_iff {G : AffineForm}
    (hG : G.IsAffineImpartial) (hGq : G.IsQuiet) (k : ℕ) :
    (leftEntailOption G hG.isFiniteForm + nimber k).outcome = .left ↔
      k ∉ G.nimberExclIndices := by
  have hLE := isFiniteForm_leftEntailOption G hG.isFiniteForm
  have hN := isFiniteForm_nimber k
  have hnlc : ¬ G.IsLeftCheck := ((isQuiet_def G).mp hGq).1.2
  have hlf : (leftEntailOption G hG.isFiniteForm + nimber k).leftWinsFirst = true := by
    refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hLE.add hN)).mpr ⟨posInf + nimber k, ?_, ?_⟩
    · rw [leftOptions_add_of_isFiniteForm hLE hN, leftOptions_leftEntailOption]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
    · rw [posInf_add ((isFiniteForm_def _).mp hN).2]; simp
  have hls_iff : (leftEntailOption G hG.isFiniteForm + nimber k).leftWinsSecond = true ↔
      ∀ gL ∈ G.leftOptions, (gL + nimber k).leftWinsSecond = false := by
    rw [leftWinsSecond_eq_true_iff_of_isFiniteForm (hLE.add hN)]
    constructor
    · intro hall gL hgL
      have hconj : (conj gL + nimber k).leftWinsFirst = true :=
        hall (conj gL + nimber k) (by
          rw [rightOptions_add_of_isFiniteForm hLE hN, rightOptions_leftEntailOption, hG.1.2]
          exact Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hgL)))
      have hc : conj (gL + nimber k) = conj gL + nimber k := by rw [conj_add, conj_nimber]
      have hout := outcome_conj (gL + nimber k)
      rw [hc] at hout
      cases ho : (gL + nimber k).outcome <;> cases ho' : (conj gL + nimber k).outcome <;>
        simp_all [outcome_eq_iff]
    · intro hall w hw
      rw [rightOptions_add_of_isFiniteForm hLE hN] at hw
      simp only [Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨gR, hgR, rfl⟩ | ⟨kR, hkR, rfl⟩
      · rw [rightOptions_leftEntailOption, hG.1.2, Finset.mem_image] at hgR
        obtain ⟨gL, hgL, rfl⟩ := hgR
        have hfalse := hall gL hgL
        have hc : conj (gL + nimber k) = conj gL + nimber k := by rw [conj_add, conj_nimber]
        have hout := outcome_conj (gL + nimber k)
        rw [hc] at hout
        cases ho : (gL + nimber k).outcome <;> cases ho' : (conj gL + nimber k).outcome <;>
          simp_all [outcome_eq_iff]
      · rcases eq_or_ne k 0 with rfl | hne
        · rw [nimber_zero, rightOptions_zeroForm, Finset.mem_singleton] at hkR; subst hkR
          rw [add_posInf ((isFiniteForm_def _).mp hLE).2]; simp
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          rw [rightOptions_nimber_succ, Finset.mem_image] at hkR
          obtain ⟨i, _, rfl⟩ := hkR
          refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
            (hLE.add (isFiniteForm_nimber i))).mpr ⟨posInf + nimber i, ?_, ?_⟩
          · rw [leftOptions_add_of_isFiniteForm hLE (isFiniteForm_nimber i),
              leftOptions_leftEntailOption]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
          · rw [posInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber i)).2]; simp
  have hexcl_iff : (∀ gL ∈ G.leftOptions, (gL + nimber k).leftWinsSecond = false) ↔
      k ∉ G.nimberExclIndices := by
    rw [nimberExclIndices_def]
    simp only [Set.mem_union, Finset.mem_coe, not_or,
      mem_immediateNimberIndices, mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
    push Not
    constructor
    · intro hall
      refine ⟨fun gL hgL hgL_imp => ?_, fun gL hgL hgL_lc => ?_⟩
      · have h2 := hall gL hgL
        intro hp
        rw [outcome_eq_iff] at hp; rw [hp.2] at h2; cases h2
      · have h2 := hall gL hgL
        intro hl
        rw [outcome_eq_iff] at hl; rw [hl.2] at h2; cases h2
    · intro ⟨himm, hprot⟩ gL hgL
      have hgL_pos : gL ≠ posInf := fun h => hnlc ((isLeftCheck_def G).mpr (h ▸ hgL))
      by_cases hgL_neg : gL = negInf
      · subst hgL_neg; rw [negInf_add ((isFiniteForm_def _).mp hN).1]; simp
      · have hgL_fin : gL.IsFiniteForm := (isFiniteForm_def gL).mpr ⟨hgL_pos, hgL_neg⟩
        by_cases hgLq : gL.IsQuiet
        · have hgL_imp : gL.IsAffineImpartial := hG.of_isOption (Or.inl hgL) hgLq
          have hne := himm gL hgL hgL_imp
          have hsym := (hgL_imp.1.add (isSymmetric_nimber k)).outcome_next_or_previous
          have hnext := hsym.resolve_right hne
          rw [outcome_eq_iff] at hnext; simpa using hnext.2
        · by_cases hgL_rc : gL.IsRightCheck
          · refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hgL_fin.add hN)).mpr
              ⟨negInf + nimber k, ?_, ?_⟩
            · rw [rightOptions_add_of_isFiniteForm hgL_fin hN]
              exact Finset.mem_union_left _
                (Finset.mem_image_of_mem _ ((isRightCheck_def gL).mp hgL_rc))
            · rw [negInf_add ((isFiniteForm_def _).mp hN).1]; simp
          · have hgL_lc : gL.IsLeftCheck := by
              by_contra hnot
              exact hgLq ((isQuiet_def gL).mpr ⟨⟨hgL_pos, hnot⟩, ⟨hgL_neg, hgL_rc⟩⟩)
            have hnel := hprot gL hgL hgL_lc
            have hwlf : (gL + nimber k).leftWinsFirst = true :=
              (leftWinsFirst_eq_true_iff_of_isFiniteForm (hgL_fin.add hN)).mpr
                ⟨posInf + nimber k, by
                  rw [leftOptions_add_of_isFiniteForm hgL_fin hN]
                  exact Finset.mem_union_left _
                    (Finset.mem_image_of_mem _ ((isLeftCheck_def gL).mp hgL_lc)),
                  by rw [posInf_add ((isFiniteForm_def _).mp hN).2]; simp⟩
            cases ho : (gL + nimber k).outcome with
            | left => exact (hnel ho).elim
            | next => rw [outcome_eq_iff] at ho; simpa using ho.2
            | previous => rw [outcome_eq_iff] at ho; rw [hwlf] at ho; cases ho.1
            | right => rw [outcome_eq_iff] at ho; rw [hwlf] at ho; cases ho.1
  rw [outcome_eq_iff, Outcome.leftWinsFirst_left, Outcome.leftWinsSecond_left]
  exact ⟨fun h => hexcl_iff.mp (hls_iff.mp h.2), fun h => ⟨hlf, hls_iff.mpr (hexcl_iff.mpr h)⟩⟩

private lemma xor_div_two (x y : ℕ) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  have h := @Nat.shiftRight_xor_distrib 1 x y
  simpa [Nat.shiftRight_eq_div_pow] using h

private lemma xor_mod_two (x y : ℕ) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have h := Nat.testBit_xor x y 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with hxy | hxy <;>
    simp_all

private lemma xor_step_lt {a b i : ℕ} (hi : i < a ^^^ b) :
    (i ^^^ b < a) ∨ (a ^^^ i < b) := by
  induction hs : a + b using Nat.strong_induction_on generalizing a b i with
  | ind s ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [Nat.zero_xor] at hi ⊢; exact .inr hi
    · rcases eq_or_ne b 0 with rfl | hb0
      · rw [Nat.xor_zero] at hi ⊢; exact .inl hi
      · have hdiv_le : i / 2 ≤ (a / 2) ^^^ (b / 2) := by
          rw [← xor_div_two]; omega
        rcases lt_or_eq_of_le hdiv_le with hlt | heq
        · rcases ih (a / 2 + b / 2) (by omega) hlt rfl with h1 | h2
          · left; rw [← xor_div_two] at h1; omega
          · right; rw [← xor_div_two] at h2; omega
        · have himod : i % 2 = 0 ∧ (a ^^^ b) % 2 = 1 := by
            rw [← xor_div_two] at heq; omega
          have habmod := xor_mod_two a b
          rw [himod.2] at habmod
          rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
          · simp [ha2, hb2] at habmod
          · right
            have h1 : (a ^^^ i) / 2 = b / 2 := by
              rw [xor_div_two, heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            have h2 : (a ^^^ i) % 2 = 0 := by rw [xor_mod_two, ha2, himod.1]
            omega
          · left
            have h1 : (i ^^^ b) / 2 = a / 2 := by
              rw [xor_div_two, heq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            have h2 : (i ^^^ b) % 2 = 0 := by rw [xor_mod_two, himod.1, hb2]
            omega
          · simp [ha2, hb2] at habmod

/-- Sprague-Grundy addition theorem for canonical nimbers:
$*a + *b =_{\mathbb{Im}^\infty} *(a \oplus b)$. -/
theorem impartialEquiv_nimber_add_nimber (a b : ℕ) :
    ImpartialEquiv (nimber a + nimber b) (nimber (a ^^^ b)) := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    rw [nimber_impartialEquiv_iff ((isAffineImpartial_nimber a).add (isAffineImpartial_nimber b))]
    have hlf : (nimber a + nimber b + nimber (a ^^^ b)).leftWinsFirst = false := by
      have hfin : (nimber a + nimber b + nimber (a ^^^ b)).IsFiniteForm :=
        ((isFiniteForm_nimber a).add (isFiniteForm_nimber b)).add
          (isFiniteForm_nimber (a ^^^ b))
      refine (leftWinsFirst_eq_false_iff_of_isFiniteForm hfin).mpr fun w hw => ?_
      rw [leftOptions_add_of_isFiniteForm ((isFiniteForm_nimber a).add (isFiniteForm_nimber b))
        (isFiniteForm_nimber (a ^^^ b))] at hw
      simp only [Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
      · rw [leftOptions_add_of_isFiniteForm (isFiniteForm_nimber a) (isFiniteForm_nimber b)]
          at hu
        simp only [Finset.mem_union, Finset.mem_image] at hu
        rcases hu with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
        · rcases eq_or_ne a 0 with rfl | hne
          · rw [nimber_zero, leftOptions_zeroForm, Finset.mem_singleton] at ha'; subst ha'
            rw [Nat.zero_xor, negInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber b)).1,
              negInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber b)).1]
            simp
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
            rw [leftOptions_nimber_succ, Finset.mem_image] at ha'
            obtain ⟨i, hi, rfl⟩ := ha'
            have hilt : i < m + 1 := Finset.mem_range.mp hi
            have hne_xor : (i ^^^ b) ≠ ((m + 1) ^^^ b) := fun heq => by
              have h1 := congrArg (· ^^^ b) heq
              simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
              omega
            have hib : ImpartialEquiv (nimber i + nimber b) (nimber (i ^^^ b)) :=
              ih (i + b) (by omega) i b rfl
            have h3 := hib (nimber ((m + 1) ^^^ b))
              (isAffineImpartial_nimber ((m + 1) ^^^ b))
            rw [outcome_nimber_add_nimber_of_ne hne_xor, outcome_eq_iff] at h3
            simpa using h3.2
        · rcases eq_or_ne b 0 with rfl | hne
          · rw [nimber_zero, leftOptions_zeroForm, Finset.mem_singleton] at hb'; subst hb'
            rw [Nat.xor_zero, add_negInf ((isFiniteForm_def _).mp (isFiniteForm_nimber a)).1,
              negInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber a)).1]
            simp
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
            rw [leftOptions_nimber_succ, Finset.mem_image] at hb'
            obtain ⟨i, hi, rfl⟩ := hb'
            have hilt : i < m + 1 := Finset.mem_range.mp hi
            have hne_xor : (a ^^^ i) ≠ (a ^^^ (m + 1)) := fun heq => by
              have h1 := congrArg (a ^^^ ·) heq
              simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
              omega
            have hai : ImpartialEquiv (nimber a + nimber i) (nimber (a ^^^ i)) :=
              ih (a + i) (by omega) a i rfl
            have h3 := hai (nimber (a ^^^ (m + 1)))
              (isAffineImpartial_nimber (a ^^^ (m + 1)))
            rw [outcome_nimber_add_nimber_of_ne hne_xor, outcome_eq_iff] at h3
            simpa using h3.2
      · rcases eq_or_ne (a ^^^ b) 0 with h0 | hne
        · rw [h0, nimber_zero, leftOptions_zeroForm, Finset.mem_singleton] at hv; subst hv
          rw [add_negInf (((isFiniteForm_nimber a).add (isFiniteForm_nimber b)).1)]; simp
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne
          rw [hm_eq, leftOptions_nimber_succ, Finset.mem_image] at hv
          obtain ⟨i, hi, rfl⟩ := hv
          have hilt : i < a ^^^ b := by have := Finset.mem_range.mp hi; omega
          rcases xor_step_lt hilt with ha_lt | hb_lt
          · have ha_pos : a ≠ 0 := by omega
            obtain ⟨pa, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos
            have hrw : (i ^^^ b) ^^^ b = i := by
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            have hih := ih ((i ^^^ b) + b) (by omega) (i ^^^ b) b rfl
            rw [hrw] at hih
            have hprev := (nimber_impartialEquiv_iff
              ((isAffineImpartial_nimber (i ^^^ b)).add (isAffineImpartial_nimber b)) i).mp hih
            refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
              (((isFiniteForm_nimber (pa + 1)).add (isFiniteForm_nimber b)).add
                (isFiniteForm_nimber i))).mpr ⟨(nimber (i ^^^ b) + nimber b) + nimber i, ?_, ?_⟩
            · rw [rightOptions_add_of_isFiniteForm ((isFiniteForm_nimber (pa + 1)).add
                (isFiniteForm_nimber b)) (isFiniteForm_nimber i)]
              refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
              rw [rightOptions_add_of_isFiniteForm (isFiniteForm_nimber (pa + 1))
                (isFiniteForm_nimber b), rightOptions_nimber_succ]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
                (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ha_lt)))
            · rw [outcome_eq_iff] at hprev; exact hprev.1
          · have hb_pos : b ≠ 0 := by omega
            obtain ⟨pb, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_pos
            have hrw : a ^^^ (a ^^^ i) = i := by
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            have hih := ih (a + (a ^^^ i)) (by omega) a (a ^^^ i) rfl
            rw [hrw] at hih
            have hprev := (nimber_impartialEquiv_iff
              ((isAffineImpartial_nimber a).add (isAffineImpartial_nimber (a ^^^ i))) i).mp hih
            refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
              (((isFiniteForm_nimber a).add (isFiniteForm_nimber (pb + 1))).add
                (isFiniteForm_nimber i))).mpr ⟨(nimber a + nimber (a ^^^ i)) + nimber i, ?_, ?_⟩
            · rw [rightOptions_add_of_isFiniteForm ((isFiniteForm_nimber a).add
                (isFiniteForm_nimber (pb + 1))) (isFiniteForm_nimber i)]
              refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
              rw [rightOptions_add_of_isFiniteForm (isFiniteForm_nimber a)
                (isFiniteForm_nimber (pb + 1)), rightOptions_nimber_succ]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hb_lt)))
            · rw [outcome_eq_iff] at hprev; exact hprev.1
    have hsym := ((isSymmetric_nimber a).add (isSymmetric_nimber b)).add (isSymmetric_nimber
      (a ^^^ b))
    exact (hsym.outcome_next_or_previous).resolve_left fun hn => by
      rw [outcome_eq_iff] at hn; rw [hn.1] at hlf; cases hlf

private lemma impartialEquiv_add_congr {G G' H H' : AffineForm}
    (_hG : G.IsAffineImpartial) (hG' : G'.IsAffineImpartial)
    (hH : H.IsAffineImpartial) (_hH' : H'.IsAffineImpartial)
    (heqG : ImpartialEquiv G G') (heqH : ImpartialEquiv H H') :
    ImpartialEquiv (G + H) (G' + H') :=
  (heqG.add_right hH).trans (heqH.add_left hG')

/-- Disjunctive sum of two affine impartial forms equals a nimber iff both components equal
nimbers (and then equals the XOR of their nimber indices). -/
theorem impartialEquiv_add_nimber_iff {G H : AffineForm}
    (hG : G.IsAffineImpartial) (hH : H.IsAffineImpartial) (k : ℕ) :
    ImpartialEquiv (G + H) (nimber k) ↔
      ∃ a b : ℕ, ImpartialEquiv G (nimber a) ∧ ImpartialEquiv H (nimber b) ∧
        k = a ^^^ b := by
  constructor
  · intro heq
    rcases affineImpartial_values hG with ⟨a, ha⟩ | hGm
    · rcases affineImpartial_values hH with ⟨b, hb⟩ | hHm
      · refine ⟨a, b, ha, hb, ?_⟩
        have h1 : ImpartialEquiv (G + H) (nimber (a ^^^ b)) :=
          (impartialEquiv_add_congr hG (isAffineImpartial_nimber a) hH (isAffineImpartial_nimber b)
            ha hb).trans (impartialEquiv_nimber_add_nimber a b)
        have h2 := (heq.symm.trans h1) (nimber k) (isAffineImpartial_nimber k)
        rw [outcome_nimber_add_nimber] at h2
        by_contra hne
        rw [outcome_nimber_add_nimber_of_ne (Ne.symm hne)] at h2; cases h2
      · exfalso
        have h1 : ImpartialEquiv (G + H) moonForm :=
          (hHm.add_left hG).trans (by rw [add_comm]; exact moon_absorbing hG)
        have hcontra := (h1.symm.trans heq) (nimber k) (isAffineImpartial_nimber k)
        rw [outcome_nimber_add_nimber] at hcontra
        have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
          (isSymmetric_nimber k).outcome_next_or_previous
        rw [hmn] at hcontra; cases hcontra
    · exfalso
      have h1 : ImpartialEquiv (G + H) moonForm :=
        (hGm.add_right hH).trans (moon_absorbing hH)
      have hcontra := (h1.symm.trans heq) (nimber k) (isAffineImpartial_nimber k)
      rw [outcome_nimber_add_nimber] at hcontra
      have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
        (isSymmetric_nimber k).outcome_next_or_previous
      rw [hmn] at hcontra; cases hcontra
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact (impartialEquiv_add_congr hG (isAffineImpartial_nimber a) hH (isAffineImpartial_nimber b)
      ha hb).trans (impartialEquiv_nimber_add_nimber a b)

theorem topEntails_not_isLeftCheck (n : ℕ) : ¬ (topEntailsStack n).IsLeftCheck := by
  cases n with
  | zero => simp [isLeftCheck_def, topEntailsStack_zero, leftOptions_zeroForm]
  | succ m =>
    rw [isLeftCheck_def, leftOptions_topEntailsStack_succ, Finset.mem_insert]
    rintro (heq | hsp)
    · exact mk_ne_posInf _ _ _ _ heq.symm
    · obtain ⟨l, r, _, _, _, heq⟩ := mem_topEntailsSplits_iff.mp hsp
      exact ((isFiniteForm_def _).mp
        ((isFiniteForm_topEntailsStack l).add (isFiniteForm_topEntailsStack r))).1 heq.symm

theorem topEntails_isQuiet (n : ℕ) : (topEntailsStack n).IsQuiet :=
  (isAffineImpartial_topEntailsStack n).isQuiet_iff_not_isLeftCheck.mpr
    (topEntails_not_isLeftCheck n)

/-- Protected nimber recurrence for Top Entails: for every $n > 0$ (i.e. $n = m + 1$),
$P_{\boldsymbol{n}} = \mathbb{nim} \setminus (S_{\boldsymbol{n-1}} \cup P_{\boldsymbol{n-1}})$. -/
theorem topEntails_protected_recurrence (m k : ℕ) :
    k ∈ (topEntailsStack (m + 1)).protectedNimberIndices ↔
      k ∉ (topEntailsStack m).nimberExclIndices := by
  have hnlc := topEntails_not_isLeftCheck (m + 1)
  rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
  have hm := isAffineImpartial_topEntailsStack m
  have hmq := topEntails_isQuiet m
  constructor
  · rintro ⟨gL, hgL, hgLc, hleft⟩
    rw [leftOptions_topEntailsStack_succ, Finset.mem_insert] at hgL
    rcases hgL with rfl | hsp
    · exact (leftEntailOption_add_nimber_outcome_left_iff hm hmq k).mp hleft
    · exfalso
      obtain ⟨l, r, _, _, _, rfl⟩ := mem_topEntailsSplits_iff.mp hsp
      have himp_lr :=
        (isAffineImpartial_topEntailsStack l).add (isAffineImpartial_topEntailsStack r)
      have hsum_next : (topEntailsStack l + topEntailsStack r + nimber k).outcome = .next := by
        rw [add_comm]
        exact outcome_add_next_of_not_isQuiet (isFiniteForm_nimber k) himp_lr
          (fun hq => ((isQuiet_def _).mp hq).1.2 hgLc)
      rw [hsum_next] at hleft; cases hleft
  · intro hnot
    refine ⟨leftEntailOption (topEntailsStack m) (isFiniteForm_topEntailsStack m),
      ?_, isLeftCheck_leftEntailOption _ _, ?_⟩
    · rw [leftOptions_topEntailsStack_succ]; exact Finset.mem_insert_self _ _
    · exact (leftEntailOption_add_nimber_outcome_left_iff hm hmq k).mpr hnot

/-- Immediate nimber recurrence for Top Entails: for every $n > 0$ (i.e. $n = m + 1$),
$S_{\boldsymbol{n}} = \{a \oplus b \mid l + r = n,\; l, r > 0,\;
\mathcal{G}(\boldsymbol{l}) = \mathrm{some}\; a,\;
\mathcal{G}(\boldsymbol{r}) = \mathrm{some}\; b\}$. -/
theorem topEntails_split_recurrence (m k : ℕ) :
    k ∈ (topEntailsStack (m + 1)).immediateNimberIndices ↔
      ∃ l r a b : ℕ, 0 < l ∧ 0 < r ∧ l + r = m + 1 ∧
        (topEntailsStack l).spragueGrundy = some a ∧
        (topEntailsStack r).spragueGrundy = some b ∧
        k = a ^^^ b := by
  rw [mem_immediateNimberIndices]
  constructor
  · rintro ⟨x, hx, hximp, hxp⟩
    rw [leftOptions_topEntailsStack_succ, Finset.mem_insert] at hx
    rcases hx with rfl | hsp
    · exfalso
      have hLE := isFiniteForm_leftEntailOption (topEntailsStack m) (isFiniteForm_topEntailsStack m)
      have hN := isFiniteForm_nimber k
      have hlf : (leftEntailOption (topEntailsStack m) (isFiniteForm_topEntailsStack m) +
          nimber k).leftWinsFirst = true :=
        (leftWinsFirst_eq_true_iff_of_isFiniteForm (hLE.add hN)).mpr ⟨posInf + nimber k,
          by rw [leftOptions_add_of_isFiniteForm hLE hN, leftOptions_leftEntailOption]
             exact Finset.mem_union_left _
               (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)),
          by rw [posInf_add ((isFiniteForm_def _).mp hN).2]; simp⟩
      rw [outcome_eq_iff, Outcome.leftWinsFirst_previous] at hxp
      rw [hlf] at hxp; cases hxp.1
    · obtain ⟨l, r, hl, hr, hsum, rfl⟩ := mem_topEntailsSplits_iff.mp hsp
      have heq := (nimber_impartialEquiv_iff hximp k).mpr hxp
      obtain ⟨a, b, ha, hb, hxor⟩ := (impartialEquiv_add_nimber_iff
        (isAffineImpartial_topEntailsStack l) (isAffineImpartial_topEntailsStack r) k).mp heq
      exact ⟨l, r, a, b, hl, hr, hsum,
        (spragueGrundy_eq_some_iff (isAffineImpartial_topEntailsStack l)).mpr ha,
        (spragueGrundy_eq_some_iff (isAffineImpartial_topEntailsStack r)).mpr hb, hxor⟩
  · rintro ⟨l, r, a, b, hl, hr, hsum, hga, hgb, rfl⟩
    have hl_imp := isAffineImpartial_topEntailsStack l
    have hr_imp := isAffineImpartial_topEntailsStack r
    refine ⟨topEntailsStack l + topEntailsStack r, ?_, hl_imp.add hr_imp, ?_⟩
    · rw [leftOptions_topEntailsStack_succ]
      exact Finset.mem_insert_of_mem (mem_topEntailsSplits_iff.mpr ⟨l, r, hl, hr, hsum, rfl⟩)
    · rw [← nimber_impartialEquiv_iff (hl_imp.add hr_imp)]
      exact (impartialEquiv_add_nimber_iff hl_imp hr_imp _).mpr
        ⟨a, b, (spragueGrundy_eq_some_iff hl_imp).mp hga,
          (spragueGrundy_eq_some_iff hr_imp).mp hgb, rfl⟩

/-- Moon-inclusion criterion: for $n = m + 1 > 0$,
$\boldsymbol{n} =_{\mathbb{Im}^\infty} \moon$ if and only if
$S_{\boldsymbol{n-1}} \cup P_{\boldsymbol{n-1}} \subseteq S_{\boldsymbol{n}}$. -/
theorem topEntails_eq_moon_iff_subset (m : ℕ) :
    ImpartialEquiv (topEntailsStack (m + 1)) moonForm ↔
      (topEntailsStack m).nimberExclIndices ⊆
        ((topEntailsStack (m + 1)).immediateNimberIndices : Set ℕ) := by
  have hm1 := isAffineImpartial_topEntailsStack (m + 1)
  rw [← spragueGrundy_eq_none_iff hm1]
  have hiff : (topEntailsStack (m + 1)).spragueGrundy = none ↔
      (topEntailsStack (m + 1)).nimberExclIndices = Set.univ := by
    constructor
    · intro hnone
      by_contra hne
      have hsome := (mexRule_nimber hm1 hne).2
      rw [hnone] at hsome; cases hsome
    · intro huniv
      exact (mexRule_moon hm1 huniv).2
  rw [hiff]
  constructor
  · intro huniv k hk
    have hmem : k ∈ (topEntailsStack (m + 1)).nimberExclIndices := huniv ▸ Set.mem_univ k
    rw [nimberExclIndices_def, Set.mem_union, Finset.mem_coe, topEntails_protected_recurrence]
      at hmem
    exact hmem.elim id fun hn => absurd hk hn
  · intro hsub
    ext k; simp only [Set.mem_univ, iff_true, nimberExclIndices_def, Set.mem_union,
      Finset.mem_coe, topEntails_protected_recurrence]
    by_cases hk : k ∈ (topEntailsStack m).nimberExclIndices
    · exact .inl (hsub hk)
    · exact .inr hk

/-! ### Explicit executable recurrence and verified Top Entails table ($n = 0, \dots, 12$) -/

/-- Insert `x : ℕ` into an ascending duplicate-free `List ℕ`. -/
@[expose] def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

private lemma mem_insertSorted {x z : ℕ} {l : List ℕ} :
    z ∈ insertSorted x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split_ifs with hlt heq
    · simp
    · simp only [beq_iff_eq] at heq; subst heq; simp
    · simp [ih]; tauto

private lemma sorted_insertSorted {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (insertSorted x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    simp only [insertSorted]
    split_ifs with hlt heq
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hlt
      · exact lt_trans hlt (hl.1 z hzy)
    · exact List.pairwise_cons.mpr hl
    · simp only [beq_iff_eq] at heq
      have hyx : y < x := by omega
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hl.2⟩
      rcases mem_insertSorted.mp hz with rfl | hzy
      · exact hyx
      · exact hl.1 z hzy

/-- Finite or cofinite canonical descriptor for $S_{\boldsymbol{n}} \cup P_{\boldsymbol{n}}$:
when `isCompl = false`, represents `{k | k ∈ elems}`; when `isCompl = true`, represents
`{k | k ∉ elems}`, with `elems` stored in strictly ascending order. -/
structure StackExcl where
  /-- Strictly ascending list of nimber indices (either the set itself or its complement). -/
  elems : List ℕ
  /-- Whether `elems` represents the excluded complement (`true`) or the set directly (`false`). -/
  isCompl : Bool
  deriving DecidableEq

/-- Membership in `StackExcl`. -/
@[expose] def StackExcl.mem (E : StackExcl) (k : ℕ) : Prop :=
  if E.isCompl then k ∉ E.elems else k ∈ E.elems

/-- Minimum excluded natural `≥ cur` of a strictly ascending list whose elements are all `≥ cur`. -/
@[expose] def mexSorted : ℕ → List ℕ → ℕ
  | cur, [] => cur
  | cur, x :: xs => if cur == x then mexSorted (cur + 1) xs else cur

private lemma cur_le_mexSorted : ∀ cur l, cur ≤ mexSorted cur l
  | cur, [] => le_rfl
  | cur, _ :: xs => by
    simp only [mexSorted]
    split_ifs
    · exact le_trans (Nat.le_succ cur) (cur_le_mexSorted (cur + 1) xs)
    · exact le_rfl

private lemma mexSorted_spec :
    ∀ cur (l : List ℕ), l.Pairwise (· < ·) → (∀ z ∈ l, cur ≤ z) →
      mexSorted cur l ∉ l ∧ ∀ j, cur ≤ j → j < mexSorted cur l → j ∈ l
  | cur, [], _, _ => ⟨by simp [mexSorted], fun _ h1 h2 => by simp [mexSorted] at h2; omega⟩
  | cur, x :: xs, hp, hge => by
    rw [List.pairwise_cons] at hp
    simp only [mexSorted]
    split_ifs with heq
    · simp only [beq_iff_eq] at heq; subst heq
      have hge' : ∀ z ∈ xs, cur + 1 ≤ z := fun z hz => hp.1 z hz
      obtain ⟨hnot, hlt⟩ := mexSorted_spec (cur + 1) xs hp.2 hge'
      have hgt : cur < mexSorted (cur + 1) xs := cur_le_mexSorted (cur + 1) xs
      refine ⟨?_, fun j hj1 hj2 => ?_⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨by omega, hnot⟩
      · rcases eq_or_lt_of_le hj1 with rfl | hjlt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem cur (hlt j hjlt hj2)
    · simp only [beq_iff_eq] at heq
      have hcx : cur < x := lt_of_le_of_ne (hge x List.mem_cons_self) heq
      refine ⟨?_, fun _ hj1 hj2 => by omega⟩
      simp only [List.mem_cons, not_or]
      exact ⟨heq, fun hz => Nat.ne_of_lt (lt_trans hcx (hp.1 _ hz)) rfl⟩

/-- Minimum excluded value (`none` for $\infty$, i.e. $\moon$) of a sorted `StackExcl`. -/
@[expose] def StackExcl.mexOpt (E : StackExcl) : Option ℕ :=
  if E.isCompl then
    match E.elems with
    | [] => none
    | x :: _ => some x
  else
    some (mexSorted 0 E.elems)

/-- Union of two ascending lists via `insertSorted`. -/
@[expose] def unionSorted (l₁ l₂ : List ℕ) : List ℕ :=
  l₂.foldl (fun acc x => insertSorted x acc) l₁

private lemma mem_unionSorted {k : ℕ} {l₁ l₂ : List ℕ} :
    k ∈ unionSorted l₁ l₂ ↔ k ∈ l₁ ∨ k ∈ l₂ := by
  unfold unionSorted
  induction l₂ generalizing l₁ with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, mem_insertSorted, List.mem_cons]
    tauto

private lemma sorted_unionSorted {l₁ l₂ : List ℕ} (hl₁ : l₁.Pairwise (· < ·)) :
    (unionSorted l₁ l₂).Pairwise (· < ·) := by
  unfold unionSorted
  induction l₂ generalizing l₁ with
  | nil => exact hl₁
  | cons y ys ih => exact ih (sorted_insertSorted hl₁)

/-- Single split-accumulation step for stack index `j`. -/
@[expose] def splitStepFn (hist : List (List ℕ × StackExcl × Option ℕ)) (m : ℕ)
    (acc : List ℕ) (j : ℕ) : List ℕ :=
  match (hist[j + 1]?).bind (·.2.2), (hist[m - j]?).bind (·.2.2) with
  | some a, some b => insertSorted (a ^^^ b) acc
  | _, _ => acc

/-- Single recurrence step computing `(S_{m+1}, S_{m+1} ∪ P_{m+1}, G(m+1))` from `hist[0..m]`. -/
@[expose] def topEntailsStep (hist : List (List ℕ × StackExcl × Option ℕ)) (m : ℕ) :
    List ℕ × StackExcl × Option ℕ :=
  let prev := match hist[m]? with
    | some e => e
    | none => ([], ⟨[], false⟩, some 0)
  let S := (List.range m).foldl (splitStepFn hist m) []
  let excl : StackExcl :=
    if prev.2.1.isCompl then ⟨unionSorted S prev.2.1.elems, false⟩
    else ⟨prev.2.1.elems.filter (· ∉ S), true⟩
  (S, excl, excl.mexOpt)

/-- Structural table history for stacks `0, ..., n`. -/
@[expose] def topEntailsHistory : ℕ → List (List ℕ × StackExcl × Option ℕ)
  | 0 => [([], ⟨[], false⟩, some 0)]
  | m + 1 =>
    let hist := topEntailsHistory m
    hist ++ [topEntailsStep hist m]

/-- Executable recurrence entry `(S_n, S_n ∪ P_n, G(n))` for stack `n`. -/
@[expose] def topEntailsEntry (n : ℕ) : List ℕ × StackExcl × Option ℕ :=
  match (topEntailsHistory n)[n]? with
  | some e => e
  | none => ([], ⟨[], false⟩, some 0)

private lemma length_topEntailsHistory (n : ℕ) : (topEntailsHistory n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [topEntailsHistory, ih]

private lemma getElem?_topEntailsHistory_succ_self (m : ℕ) :
    (topEntailsHistory (m + 1))[m + 1]? = some (topEntailsStep (topEntailsHistory m) m) := by
  have hlen := length_topEntailsHistory m
  rw [topEntailsHistory, List.getElem?_append_right (by omega)]
  simp [hlen]

private lemma getElem?_topEntailsHistory_le {k n : ℕ} (hkn : k ≤ n) :
    (topEntailsHistory n)[k]? = some (topEntailsEntry k) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · have hget := getElem?_topEntailsHistory_succ_self m
      simp [topEntailsEntry, hget]
    · have hle : k ≤ m := by omega
      have hlen := length_topEntailsHistory m
      rw [topEntailsHistory, List.getElem?_append_left (by omega)]
      exact ih hle

private lemma topEntailsEntry_zero : topEntailsEntry 0 = ([], ⟨[], false⟩, some 0) := rfl

private lemma topEntailsEntry_succ (m : ℕ) :
    topEntailsEntry (m + 1) = topEntailsStep (topEntailsHistory m) m := by
  have hget := getElem?_topEntailsHistory_succ_self m
  simp [topEntailsEntry, hget]

private lemma foldl_hist_sorted (hist : List (List ℕ × StackExcl × Option ℕ)) (m : ℕ) :
    ∀ (l : List ℕ) (acc : List ℕ), acc.Pairwise (· < ·) →
      (l.foldl (splitStepFn hist m) acc).Pairwise (· < ·)
  | [], acc, hacc => hacc
  | j :: js, acc, hacc => by
    simp only [List.foldl_cons]
    refine foldl_hist_sorted hist m js _ ?_
    simp only [splitStepFn]
    cases (hist[j + 1]?).bind (·.2.2) with
    | none => exact hacc
    | some x =>
      cases (hist[m - j]?).bind (·.2.2) with
      | none => exact hacc
      | some y => exact sorted_insertSorted hacc

private lemma mem_foldl_hist (hist : List (List ℕ × StackExcl × Option ℕ)) (m : ℕ) :
    ∀ (l : List ℕ) (acc : List ℕ) (k : ℕ),
      k ∈ l.foldl (splitStepFn hist m) acc ↔
      k ∈ acc ∨ ∃ j ∈ l, ∃ x y,
        (hist[j + 1]?).bind (·.2.2) = some x ∧
        (hist[m - j]?).bind (·.2.2) = some y ∧ k = x ^^^ y
  | [], acc, k => by simp
  | j :: js, acc, k => by
    simp only [List.foldl_cons, mem_foldl_hist hist m js, List.mem_cons]
    constructor
    · rintro (hhead | ⟨j', hj', rest⟩)
      · simp only [splitStepFn] at hhead
        cases h1 : (hist[j + 1]?).bind (·.2.2) with
        | none => rw [h1] at hhead; exact .inl hhead
        | some x =>
          cases h2 : (hist[m - j]?).bind (·.2.2) with
          | none => rw [h1, h2] at hhead; exact .inl hhead
          | some y =>
            rw [h1, h2, mem_insertSorted] at hhead
            rcases hhead with rfl | hacc
            · exact .inr ⟨j, .inl rfl, x, y, h1, h2, rfl⟩
            · exact .inl hacc
      · exact .inr ⟨j', .inr hj', rest⟩
    · rintro (hacc | ⟨j', rfl | hj', x, y, h1, h2, rfl⟩)
      · left
        simp only [splitStepFn]
        cases (hist[j + 1]?).bind (·.2.2) with
        | none => exact hacc
        | some vx =>
          cases (hist[m - j]?).bind (·.2.2) with
          | none => exact hacc
          | some vy => exact mem_insertSorted.mpr (.inr hacc)
      · left; simp [splitStepFn, h1, h2, mem_insertSorted]
      · exact .inr ⟨j', hj', x, y, h1, h2, rfl⟩

private lemma mem_StackExcl_mexOpt_some {E : StackExcl} (hsort : E.elems.Pairwise (· < ·))
    {k : ℕ} (hmex : E.mexOpt = some k) : ¬ E.mem k ∧ ∀ j < k, E.mem j := by
  by_cases hc : E.isCompl
  · simp only [StackExcl.mexOpt, hc, ↓reduceIte] at hmex
    cases he : E.elems with
    | nil => rw [he] at hmex; cases hmex
    | cons x xs =>
      rw [he] at hmex hsort
      obtain rfl := Option.some.inj hmex
      rw [List.pairwise_cons] at hsort
      refine ⟨by simp [StackExcl.mem, hc, he], fun j hj => ?_⟩
      simp only [StackExcl.mem, hc, ↓reduceIte, he, List.mem_cons, not_or]
      exact ⟨by omega, fun hxs => Nat.ne_of_lt (lt_trans hj (hsort.1 _ hxs)) rfl⟩
  · have hfalse : E.isCompl = false := by cases h : E.isCompl <;> simp_all
    simp only [StackExcl.mexOpt, hfalse, Bool.false_eq_true, ↓reduceIte] at hmex
    obtain rfl := Option.some.inj hmex
    obtain ⟨hnot, hlt⟩ := mexSorted_spec 0 E.elems hsort (fun _ _ => Nat.zero_le _)
    refine ⟨by simp [StackExcl.mem, hfalse, hnot], fun j hj => ?_⟩
    simp [StackExcl.mem, hfalse, hlt j (Nat.zero_le j) hj]

private lemma mem_StackExcl_mexOpt_none {E : StackExcl} (hmex : E.mexOpt = none) :
    ∀ k, E.mem k := by
  by_cases hc : E.isCompl
  · simp only [StackExcl.mexOpt, hc, ↓reduceIte] at hmex
    cases he : E.elems with
    | nil => intro k; simp [StackExcl.mem, hc, he]
    | cons x xs => rw [he] at hmex; cases hmex
  · have hfalse : E.isCompl = false := by cases h : E.isCompl <;> simp_all
    simp [StackExcl.mexOpt, hfalse] at hmex

private lemma topEntailsEntry_spec (n : ℕ) :
    (topEntailsEntry n).1.Pairwise (· < ·) ∧
    (topEntailsEntry n).2.1.elems.Pairwise (· < ·) ∧
    (∀ k, k ∈ (topEntailsEntry n).1 ↔ k ∈ (topEntailsStack n).immediateNimberIndices) ∧
    (∀ k, (topEntailsEntry n).2.1.mem k ↔ k ∈ (topEntailsStack n).nimberExclIndices) ∧
    (topEntailsEntry n).2.2 = (topEntailsStack n).spragueGrundy := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 : (topEntailsStack 0).spragueGrundy = some 0 :=
        (spragueGrundy_eq_some_iff (isAffineImpartial_topEntailsStack 0)).mpr (by
          rw [topEntailsStack_zero, nimber_zero])
      rw [topEntailsEntry_zero]
      refine ⟨List.Pairwise.nil, List.Pairwise.nil, fun k => ?_, fun k => ?_, h0.symm⟩
      · rw [topEntails_zero_immediate]; simp
      · rw [nimberExclIndices_def, topEntails_zero_immediate, topEntails_zero_protected]
        simp [StackExcl.mem]
    | succ m =>
      obtain ⟨_, ihSortE, _, ihE_m, _⟩ := ih m (Nat.lt_succ_self m)
      have hstep := topEntailsEntry_succ m
      have hprev_eq : (topEntailsHistory m)[m]? = some (topEntailsEntry m) :=
        getElem?_topEntailsHistory_le le_rfl
      have hsortS : (topEntailsEntry (m + 1)).1.Pairwise (· < ·) := by
        rw [hstep, topEntailsStep]
        exact foldl_hist_sorted (topEntailsHistory m) m (List.range m) [] List.Pairwise.nil
      have hsortE : (topEntailsEntry (m + 1)).2.1.elems.Pairwise (· < ·) := by
        have hS' := hsortS
        rw [hstep, topEntailsStep] at hS' ⊢
        simp only [hprev_eq]
        split_ifs
        · exact sorted_unionSorted hS'
        · exact ihSortE.filter _
      have hS_spec : ∀ k, k ∈ (topEntailsEntry (m + 1)).1 ↔
          k ∈ (topEntailsStack (m + 1)).immediateNimberIndices := by
        intro k
        rw [hstep, topEntailsStep]
        dsimp only
        rw [mem_foldl_hist, topEntails_split_recurrence]
        simp only [List.not_mem_nil, false_or, List.mem_range]
        constructor
        · rintro ⟨j, hj, a, b, h1, h2, rfl⟩
          have hj1 : j + 1 ≤ m := by omega
          have hj2 : m - j ≤ m := by omega
          rw [getElem?_topEntailsHistory_le hj1, Option.bind_some] at h1
          rw [getElem?_topEntailsHistory_le hj2, Option.bind_some] at h2
          have hi1 := (ih (j + 1) (by omega)).2.2.2.2
          have hi2 := (ih (m - j) (by omega)).2.2.2.2
          exact ⟨j + 1, m - j, a, b, Nat.succ_pos j, Nat.sub_pos_of_lt hj,
            by omega, hi1 ▸ h1, hi2 ▸ h2, rfl⟩
        · rintro ⟨l, r, a, b, hl, hr, hsum, hga, hgb, rfl⟩
          have hl1 : l - 1 + 1 = l := by omega
          have hr1 : m - (l - 1) = r := by omega
          have hi1 := (ih l (by omega)).2.2.2.2
          have hi2 := (ih r (by omega)).2.2.2.2
          refine ⟨l - 1, by omega, a, b, ?_, ?_, rfl⟩
          · rw [hl1, getElem?_topEntailsHistory_le (by omega), Option.bind_some]
            exact hi1.trans hga
          · rw [hr1, getElem?_topEntailsHistory_le (by omega), Option.bind_some]
            exact hi2.trans hgb
      have hE_spec : ∀ k, (topEntailsEntry (m + 1)).2.1.mem k ↔
          k ∈ (topEntailsStack (m + 1)).nimberExclIndices := by
        intro k
        have hS_k := hS_spec k
        rw [hstep, topEntailsStep] at hS_k ⊢
        dsimp only at hS_k ⊢
        simp only [hprev_eq]
        rw [nimberExclIndices_def, Set.mem_union, Finset.mem_coe,
          topEntails_protected_recurrence, ← hS_k, ← ihE_m k]
        cases hc : (topEntailsEntry m).2.1.isCompl
        · simp only [Bool.false_eq_true, ↓reduceIte, StackExcl.mem, hc, List.mem_filter,
            decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
          tauto
        · simp only [↓reduceIte, StackExcl.mem, hc, Bool.false_eq_true, mem_unionSorted]
          tauto
      have hentry_G : (topEntailsEntry (m + 1)).2.2 =
          (topEntailsEntry (m + 1)).2.1.mexOpt := by
        rw [hstep, topEntailsStep]
      refine ⟨hsortS, hsortE, hS_spec, hE_spec, ?_⟩
      have hm1 := isAffineImpartial_topEntailsStack (m + 1)
      cases hg : (topEntailsEntry (m + 1)).2.2 with
      | none =>
        have hmex : (topEntailsEntry (m + 1)).2.1.mexOpt = none := hentry_G ▸ hg
        have huniv : (topEntailsStack (m + 1)).nimberExclIndices = Set.univ := by
          ext k; simp only [Set.mem_univ, iff_true]
          exact (hE_spec k).mp (mem_StackExcl_mexOpt_none hmex k)
        exact (mexRule_moon hm1 huniv).2.symm
      | some k =>
        have hmex : (topEntailsEntry (m + 1)).2.1.mexOpt = some k := hentry_G ▸ hg
        obtain ⟨hnot, hlt⟩ := mem_StackExcl_mexOpt_some hsortE hmex
        symm
        rw [spragueGrundy_eq_some_iff hm1]
        have heq_mex := (mexRule_nimber hm1 (by
          intro huniv
          have := hE_spec k
          rw [huniv] at this
          exact hnot (this.mpr (Set.mem_univ k)))).1
        have hkmex : mexSet (topEntailsStack (m + 1)).nimberExclIndices = k := by
          have hex : ∃ x, x ∉ (topEntailsStack (m + 1)).nimberExclIndices :=
            ⟨k, fun hk => hnot ((hE_spec k).mpr hk)⟩
          have hfin_not : k ∉ (topEntailsStack (m + 1)).nimberExclIndices :=
            fun hk => hnot ((hE_spec k).mpr hk)
          have hlt_in : ∀ j < k, j ∈ (topEntailsStack (m + 1)).nimberExclIndices :=
            fun j hj => (hE_spec j).mp (hlt j hj)
          have hm1_not := mexSet_not_mem_of_exists hex
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt1 | hlt2
          · exact hm1_not (hlt_in _ hlt1)
          · exact hfin_not (lt_mexSet_mem_of_exists hex hlt2)
        rwa [hkmex] at heq_mex

theorem topEntailsStack_spragueGrundy_eq (n : ℕ) :
    (topEntailsStack n).spragueGrundy = (topEntailsEntry n).2.2 :=
  (topEntailsEntry_spec n).2.2.2.2.symm

theorem mem_topEntailsStack_immediate_iff (n k : ℕ) :
    k ∈ (topEntailsStack n).immediateNimberIndices ↔ k ∈ (topEntailsEntry n).1 :=
  ((topEntailsEntry_spec n).2.2.1 k).symm

theorem mem_topEntailsStack_excl_iff (n k : ℕ) :
    k ∈ (topEntailsStack n).nimberExclIndices ↔ (topEntailsEntry n).2.1.mem k :=
  ((topEntailsEntry_spec n).2.2.2.1 k).symm

theorem mem_topEntailsStack_protected_iff (m k : ℕ) :
    k ∈ (topEntailsStack (m + 1)).protectedNimberIndices ↔
      ¬ (topEntailsEntry m).2.1.mem k :=
  (topEntails_protected_recurrence m k).trans
    (not_congr ((topEntailsEntry_spec m).2.2.2.1 k).symm)

/-- Verified generalized Sprague-Grundy values $\mathcal{G}(\boldsymbol{n})$ for
stacks $n = 0, \dots, 12$ (`some k` denotes $*k$ and `none` denotes $\moon$). -/
theorem topEntails_spragueGrundy_table :
    List.map (fun n => (topEntailsStack n).spragueGrundy) (List.range 13) =
      [some 0, none, some 0, none, some 1, some 0, some 2, some 1, some 3, some 0, some 1,
       some 3, some 4] := by
  simp only [topEntailsStack_spragueGrundy_eq]
  rfl

/-- Verified immediate nimber lists $S_{\boldsymbol{n}}$ (sorted) for $n = 0, \dots, 12$. -/
theorem topEntails_immediate_table :
    List.map (fun n => (topEntailsEntry n).1) (List.range 13) =
      [[], [], [], [], [0], [], [1], [0], [0, 2], [1], [0, 3], [0, 2], [0, 1, 2]] :=
  rfl

/-- Verified excluded nimber descriptors $S_{\boldsymbol{n}} \cup P_{\boldsymbol{n}}$
for $n = 0, \dots, 12$. -/
theorem topEntails_excl_table :
    List.map (fun n => (topEntailsEntry n).2.1) (List.range 13) =
      [⟨[], false⟩, ⟨[], true⟩, ⟨[], false⟩, ⟨[], true⟩, ⟨[0], false⟩, ⟨[0], true⟩,
       ⟨[0, 1], false⟩, ⟨[1], true⟩, ⟨[0, 1, 2], false⟩, ⟨[0, 2], true⟩,
       ⟨[0, 2, 3], false⟩, ⟨[3], true⟩, ⟨[0, 1, 2, 3], false⟩] :=
  rfl

/-- Verified protected nimber descriptors $P_{\boldsymbol{n}}$ for $n = 1, \dots, 12$. -/
theorem topEntails_protected_table :
    List.map (fun m =>
      let prev := (topEntailsEntry m).2.1
      (⟨prev.elems, !prev.isCompl⟩ : StackExcl)) (List.range 12) =
      [⟨[], true⟩, ⟨[], false⟩, ⟨[], true⟩, ⟨[], false⟩, ⟨[0], true⟩, ⟨[0], false⟩,
       ⟨[0, 1], true⟩, ⟨[1], false⟩, ⟨[0, 1, 2], true⟩, ⟨[0, 2], false⟩,
       ⟨[0, 2, 3], true⟩, ⟨[3], false⟩] :=
  rfl

/-- Section 5 literal form of stack $\mathbf{1}$:
$\mathbf{1} = \{\{\infty \mid \infty\} \mid \{\overline{\infty} \mid \overline{\infty}\}\}$. -/
theorem topEntailsStack_one_eq :
    topEntailsStack 1 =
      mk {mkPair posInf posInf} {mkPair negInf negInf}
        (Finset.singleton_nonempty _) (Finset.singleton_nonempty _) := by
  rw [← mk_leftOptions_rightOptions (isFiniteForm_topEntailsStack 1), mk_eq_mk,
    leftOptions_topEntailsStack_succ 0, rightOptions_topEntailsStack_succ 0]
  have hsp : topEntailsSplits 0 = ∅ := by simp [topEntailsSplits]
  simp only [hsp]
  have hL : leftEntailOption (topEntailsStack 0) (isFiniteForm_topEntailsStack 0) =
      mkPair posInf posInf := by
    rw [← mk_leftOptions_rightOptions (isFiniteForm_leftEntailOption _ _), mkPair_def, mk_eq_mk,
      leftOptions_leftEntailOption, rightOptions_leftEntailOption, topEntailsStack_zero,
      rightOptions_zeroForm]
    exact ⟨rfl, rfl⟩
  have hR : rightEntailOption (topEntailsStack 0) (isFiniteForm_topEntailsStack 0) =
      mkPair negInf negInf := by
    rw [← mk_leftOptions_rightOptions (isFiniteForm_rightEntailOption _ _), mkPair_def, mk_eq_mk,
      leftOptions_rightEntailOption, rightOptions_rightEntailOption, topEntailsStack_zero,
      leftOptions_zeroForm]
    exact ⟨rfl, rfl⟩
  rw [hL, hR]
  exact ⟨rfl, rfl⟩

/-- Section 1.2 / Section 5: stack $\mathbf{1} =_{\mathbb{Im}^\infty} \moon$. -/
theorem topEntailsStack_one_impartialEquiv_moon :
    ImpartialEquiv (topEntailsStack 1) moonForm := by
  rw [← spragueGrundy_eq_none_iff (isAffineImpartial_topEntailsStack 1),
    topEntailsStack_spragueGrundy_eq]
  rfl

/-- Section 5: stack $\mathbf{2} =_{\mathbb{Im}^\infty} 0$. -/
theorem topEntailsStack_two_impartialEquiv_zero :
    ImpartialEquiv (topEntailsStack 2) zeroForm := by
  rw [← nimber_zero, ← spragueGrundy_eq_some_iff (isAffineImpartial_topEntailsStack 2),
    topEntailsStack_spragueGrundy_eq]
  rfl

/-- Section 1.2 (Figures 4–6): Left options of a Top Entails heap $\mathbf{3}$ of size $3$
are the split $\mathbf{1} + \mathbf{2}$ and the entailing top-removal option
$\{\infty \mid \mathbf{2}^{\mathcal{R}}\}$. -/
theorem topEntailsStack_three_leftOptions :
    (topEntailsStack 3).leftOptions =
      {leftEntailOption (topEntailsStack 2) (isFiniteForm_topEntailsStack 2),
        topEntailsStack 1 + topEntailsStack 2} := by
  rw [leftOptions_topEntailsStack_succ 2]
  congr 1
  ext x
  rw [mem_topEntailsSplits_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨l, r, hl, hr, hsum, rfl⟩
    have hl_le : l = 1 ∨ l = 2 := by omega
    rcases hl_le with rfl | rfl
    · have : r = 2 := by omega
      subst this; rfl
    · have : r = 1 := by omega
      subst this; exact add_comm _ _
  · rintro rfl
    exact ⟨1, 2, by omega, by omega, by omega, rfl⟩

/-- Section 1.2: the entailing option $\{\infty \mid \mathbf{2}^{\mathcal{R}}\}$ of heap
$\mathbf{3}$ has Right options $\{\mathbf{1}_{\mathrm{entail}}, \mathbf{1} + \mathbf{1}\}$. -/
theorem topEntailsStack_three_entail_rightOptions :
    (leftEntailOption (topEntailsStack 2) (isFiniteForm_topEntailsStack 2)).rightOptions =
      {rightEntailOption (topEntailsStack 1) (isFiniteForm_topEntailsStack 1),
        topEntailsStack 1 + topEntailsStack 1} := by
  rw [rightOptions_leftEntailOption, rightOptions_topEntailsStack_succ 1]
  simp [topEntailsSplits]

/-- Section 1.2 / Section 5: stack $\mathbf{3} =_{\mathbb{Im}^\infty} \moon$. -/
theorem topEntailsStack_three_impartialEquiv_moon :
    ImpartialEquiv (topEntailsStack 3) moonForm := by
  rw [← spragueGrundy_eq_none_iff (isAffineImpartial_topEntailsStack 3),
    topEntailsStack_spragueGrundy_eq]
  rfl

/-- Section 5: stack $\mathbf{4} =_{\mathbb{Im}^\infty} *$. -/
theorem topEntailsStack_four_impartialEquiv_star :
    ImpartialEquiv (topEntailsStack 4) (nimber 1) := by
  rw [← spragueGrundy_eq_some_iff (isAffineImpartial_topEntailsStack 4),
    topEntailsStack_spragueGrundy_eq]
  rfl

/-- Section 5: $P_{\mathbf{6}} = \{0\}$. -/
theorem topEntailsStack_six_protected :
    (topEntailsStack 6).protectedNimberIndices = {0} := by
  ext k
  rw [mem_topEntailsStack_protected_iff 5 k, Set.mem_singleton_iff]
  have h5 : (topEntailsEntry 5).2.1 = ⟨[0], true⟩ := by rfl
  simp [h5, StackExcl.mem]

/-- Section 5 (table / corrected index of line 807): $P_{\mathbf{7}} = \mathbb{N} \setminus
\{0, 1\}$. -/
theorem topEntailsStack_seven_protected :
    (topEntailsStack 7).protectedNimberIndices = {k : ℕ | k ≠ 0 ∧ k ≠ 1} := by
  ext k
  rw [mem_topEntailsStack_protected_iff 6 k, Set.mem_ofPred_eq]
  have h6 : (topEntailsEntry 6).2.1 = ⟨[0, 1], false⟩ := by rfl
  simp [h6, StackExcl.mem, not_or]

/-- Disproof of the literal `P_6 = \mathbb{nim} \setminus \{0, *\}` statement at Section 5
(`Inf_Imp_Jan27.tex:807`): `0 ∈ P_6` (and `P_6 = {0}` by `topEntailsStack_six_protected`), whereas
the intended protected set at that step is `P_7` (`topEntailsStack_seven_protected`). -/
theorem topEntailsStack_six_protected_ne_compl_zero_one :
    (topEntailsStack 6).protectedNimberIndices ≠ {k : ℕ | k ≠ 0 ∧ k ≠ 1} := by
  rw [topEntailsStack_six_protected]
  intro h
  have h0 : (0 : ℕ) ∈ ({k : ℕ | k ≠ 0 ∧ k ≠ 1} : Set ℕ) := h ▸ Set.mem_singleton 0
  exact h0.1 rfl

end AffineForm

end Papers.arxiv_2101_11699
