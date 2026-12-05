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

public import Mathlib.Data.Nat.Find
public import Papers.arxiv_2101_11699.AffineOrder

/-!
# Affine Impartial Theory

Formalization of Section 3 ("Affine impartial theory") of Urban Larsson, Richard J. Nowakowski,
and Carlos P. Santos, *Impartial games with entailing moves*, arXiv:2101.11699 (v1), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.11699».AffineForm.IsSymmetric` and `IsAffineImpartial`: symmetric forms
  ($G \notin \{\infty, \overline{\infty}\}$ with $G^{\mathcal{R}} = \overline{G^{\mathcal{L}}}$)
  and affine impartial forms ($\mathbb{Im}^\infty$), with closure under quiet followers,
  conjugation, and disjunctive sum.
- `Papers.«arxiv-2101.11699».AffineForm.ImpartialEquiv`: impartial game equality
  $G =_{\mathbb{Im}^\infty} H$.
- `Papers.«arxiv-2101.11699».AffineForm.nimber`: canonical literal nimber forms $*n$ and the
  equivalence criterion `nimber_impartialEquiv_iff`.
- `Papers.«arxiv-2101.11699».AffineForm.IsNimberEquivalent`: the subset
  $\mathbb{nim} \subseteq \mathbb{Im}^\infty$ of affine impartial forms equivalent to a nimber
  modulo $=_{\mathbb{Im}^\infty}$.
- `Papers.«arxiv-2101.11699».AffineForm.IsLoony`, `loony_impartialEquiv`, and
  `moon_absorbing`: loony games, uniqueness modulo $\mathbb{Im}^\infty$, and absorption of
  $\moon = \{\infty \mid \overline{\infty}\}$.
- `Papers.«arxiv-2101.11699».AffineForm.immediateNimberIndices`, `protectedNimberIndices`,
  `IsManoeuvrable`, `IsManoeuvrable.finite_protectedNimberIndices`, and
  `IsManoeuvrable.impartialEquiv_nimber_mex`: immediate and protected nimbers, manoeuvrable
  forms, and the manoeuvrable mex theorem.
- `Papers.«arxiv-2101.11699».AffineForm.nonNimber_add_outcome_next`, `affineImpartial_values`,
  `mexRule_nimber`, `mexRule_moon`, and `impartialEquiv_nimber_of_quiet_options`: the Affine
  Impartial Values classification theorem ($\mathbb{nim} \cup \{\moon\}$), the Affine Impartial
  Minimum Excluded Rule, and the quiet-options nimber corollary.

## Source correspondence

- Section 3 (`sec:SG`), Definitions 14–16, 18, 21–24 (`def:symmetric`, `def:impartial`,
  `equalityI`, `def:imm`, `def:prot`, `def:maneu`), Observations 17 and 30, Theorems 19, 20, 25,
  29, 31, 34 (`symmetric`, `nimbers`, `loo`, `gsg`, `absorbing`, `gmr`), Lemmas 26–28
  (`ff`, `man`, `tl`), and Corollaries 32 and 35 of `arXiv:2101.11699v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11699

namespace AffineForm

/-! ### Symmetric and affine impartial forms ($\mathbb{Im}^\infty$) -/

/-- A form $G \in \mathbb{Np}^\infty$ is symmetric if $G \notin \{\infty, \overline{\infty}\}$
and $G^{\mathcal{R}} = \overline{G^{\mathcal{L}}}$. -/
@[expose] def IsSymmetric (G : AffineForm) : Prop :=
  G.IsFiniteForm ∧ G.rightOptions = G.leftOptions.image conj

theorem isSymmetric_def (G : AffineForm) :
    G.IsSymmetric ↔ G.IsFiniteForm ∧ G.rightOptions = G.leftOptions.image conj := Iff.rfl

instance (G : AffineForm) : Decidable G.IsSymmetric :=
  inferInstanceAs (Decidable (G.IsFiniteForm ∧ G.rightOptions = G.leftOptions.image conj))

theorem IsSymmetric.isFiniteForm {G : AffineForm} (h : G.IsSymmetric) : G.IsFiniteForm := h.1

theorem IsSymmetric.rightOptions_eq {G : AffineForm} (h : G.IsSymmetric) :
    G.rightOptions = G.leftOptions.image conj := h.2

theorem IsSymmetric.leftOptions_eq {G : AffineForm} (h : G.IsSymmetric) :
    G.leftOptions = G.rightOptions.image conj := by
  rw [h.2, Finset.image_image]
  ext x; simp only [Finset.mem_image, Function.comp_apply, conj_conj, exists_eq_right]

@[simp] theorem isSymmetric_conj_iff {G : AffineForm} : (conj G).IsSymmetric ↔ G.IsSymmetric := by
  refine ⟨fun h => ⟨isFiniteForm_conj.mp h.1, ?_⟩, fun h => ⟨isFiniteForm_conj.mpr h.1, ?_⟩⟩
  · have := h.2; rw [rightOptions_conj, leftOptions_conj] at this
    have hinv := congrArg (Finset.image conj) this
    rw [Finset.image_image, Finset.image_image] at hinv
    have hinv' : G.leftOptions = (G.rightOptions.image conj) := by
      simpa [Function.comp_def, conj_conj] using hinv
    have hinv2 := congrArg (Finset.image conj) hinv'
    rw [Finset.image_image] at hinv2
    simpa [Function.comp_def, conj_conj] using hinv2.symm
  · rw [rightOptions_conj, leftOptions_conj]; exact congrArg (Finset.image conj) h.leftOptions_eq

theorem IsSymmetric.conj_eq {G : AffineForm} (h : G.IsSymmetric) : conj G = G := by
  obtain ⟨L, R, hL, hR, rfl⟩ := isFiniteForm_iff_exists_mk.mp h.1
  rw [conj_mk, mk_eq_mk]
  have hR' := h.2; simp only [leftOptions_mk, rightOptions_mk] at hR'
  have hL' := h.leftOptions_eq; simp only [leftOptions_mk, rightOptions_mk] at hL'
  exact ⟨hL'.symm, hR'.symm⟩

theorem isSymmetric_mk_image (L : Finset AffineForm) (hL : L.Nonempty) :
    (mk L (L.image conj) hL (hL.image conj)).IsSymmetric := by
  simp [IsSymmetric]

/-- A form $G \in \mathbb{Np}^\infty$ is affine impartial ($G \in \mathbb{Im}^\infty$) if $G$ is
symmetric and every quiet follower of $G$ is symmetric. -/
@[expose] def IsAffineImpartial (G : AffineForm) : Prop :=
  G.IsSymmetric ∧ ∀ F, Follower F G → F.IsQuiet → F.IsSymmetric

theorem isAffineImpartial_def (G : AffineForm) :
    G.IsAffineImpartial ↔ G.IsSymmetric ∧ ∀ F, Follower F G → F.IsQuiet → F.IsSymmetric := Iff.rfl

instance (G : AffineForm) : Decidable G.IsAffineImpartial :=
  decidable_of_iff
    (G.IsSymmetric ∧ ∀ F ∈ G.followersFinset, F.IsQuiet → F.IsSymmetric) <| by
      simp [IsAffineImpartial]

theorem IsAffineImpartial.isSymmetric {G : AffineForm} (h : G.IsAffineImpartial) : G.IsSymmetric :=
  h.1

theorem IsAffineImpartial.isFiniteForm {G : AffineForm} (h : G.IsAffineImpartial) :
    G.IsFiniteForm := h.1.1

theorem IsAffineImpartial.conj_eq {G : AffineForm} (h : G.IsAffineImpartial) : conj G = G :=
  h.1.conj_eq

theorem IsAffineImpartial.of_follower {G F : AffineForm}
    (hG : G.IsAffineImpartial) (hFG : Follower F G) (hFq : F.IsQuiet) : F.IsAffineImpartial :=
  ⟨hG.2 F hFG hFq, fun K hKF hKq => hG.2 K (hKF.trans hFG) hKq⟩

theorem IsAffineImpartial.of_isOption {G F : AffineForm}
    (hG : G.IsAffineImpartial) (hFG : IsOption F G) (hFq : F.IsQuiet) : F.IsAffineImpartial :=
  hG.of_follower (Relation.ReflTransGen.single hFG) hFq

theorem IsAffineImpartial.isQuiet_iff_not_isLeftCheck {G : AffineForm} (hG : G.IsAffineImpartial) :
    G.IsQuiet ↔ ¬ G.IsLeftCheck := by
  refine ⟨fun hq => hq.1.2, fun hn => ⟨⟨((isFiniteForm_def G).mp hG.isFiniteForm).1, hn⟩,
    ⟨((isFiniteForm_def G).mp hG.isFiniteForm).2, fun hrc => ?_⟩⟩⟩
  rw [isRightCheck_def, hG.1.2, Finset.mem_image] at hrc
  obtain ⟨x, hx, hxc⟩ := hrc
  rw [conj_eq_negInf_iff] at hxc; subst hxc; exact hn hx

theorem IsAffineImpartial.isLeftCheck_iff_isRightCheck {G : AffineForm}
    (hG : G.IsAffineImpartial) : G.IsLeftCheck ↔ G.IsRightCheck := by
  simp only [isLeftCheck_def, isRightCheck_def, hG.1.2, Finset.mem_image, conj_eq_negInf_iff,
    exists_eq_right]

/-- Theorem 19 (`symmetric`): every symmetric form has outcome $\mathscr{N}$ or $\mathscr{P}$. -/
theorem IsSymmetric.outcome_next_or_previous {G : AffineForm} (hG : G.IsSymmetric) :
    G.outcome = .next ∨ G.outcome = .previous := by
  have h1 : G.outcome.swap = G.outcome := by rw [← outcome_conj, hG.conj_eq]
  cases ho : G.outcome <;> rw [ho] at h1 <;> simp at h1 ⊢

theorem IsSymmetric.leftWinsFirst_iff_not_leftWinsSecond {G : AffineForm} (hG : G.IsSymmetric) :
    G.leftWinsFirst = !G.leftWinsSecond := by
  rcases hG.outcome_next_or_previous with h | h <;> rw [outcome_eq_iff] at h <;>
    simp [h.1, h.2]

theorem IsSymmetric.add {G H : AffineForm} (hG : G.IsSymmetric) (hH : H.IsSymmetric) :
    (G + H).IsSymmetric := by
  refine ⟨hG.1.add hH.1, ?_⟩
  rw [rightOptions_add_of_isFiniteForm hG.1 hH.1, leftOptions_add_of_isFiniteForm hG.1 hH.1,
    Finset.image_union, Finset.image_image, Finset.image_image, hG.2, hH.2,
    Finset.image_image, Finset.image_image]
  congr 1
  · refine Finset.image_congr fun x _ => ?_; simp [conj_add, hH.conj_eq]
  · refine Finset.image_congr fun y _ => ?_; simp [conj_add, hG.conj_eq]

private lemma isFiniteForm_option_add_left {x H : AffineForm}
    (hH : H.IsFiniteForm) (hF : (x + H).IsFiniteForm) : x.IsFiniteForm :=
  ((isFiniteForm_add_iff (Addable.of_isFiniteForm_right hH)).mp hF).1

private lemma isFiniteForm_option_add_right {G y : AffineForm}
    (hG : G.IsFiniteForm) (hF : (G + y).IsFiniteForm) : y.IsFiniteForm :=
  ((isFiniteForm_add_iff (Addable.of_isFiniteForm_left hG)).mp hF).2

private lemma follower_add_finite {F G H : AffineForm}
    (hG : G.IsFiniteForm) (hH : H.IsFiniteForm)
    (hF_fin : F.IsFiniteForm) (hF : Follower F (G + H)) :
    ∃ G' H', Follower G' G ∧ Follower H' H ∧ G'.IsFiniteForm ∧ H'.IsFiniteForm ∧ F = G' + H' := by
  have hmain : ∀ a b, Follower a b → b = G + H → a.IsFiniteForm →
      ∃ G' H', Follower G' G ∧ Follower H' H ∧ G'.IsFiniteForm ∧ H'.IsFiniteForm ∧ a = G' + H' := by
    intro a b hab hS ha_fin
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => subst hS; exact ⟨G, H, .refl, .refl, hG, hH, rfl⟩
    | @head x y hxy _ ih =>
      have hy_fin : y.IsFiniteForm :=
        rank_pos_iff.mp (lt_trans (rank_pos_iff.mpr ha_fin) hxy.rank_lt)
      obtain ⟨G', H', hG'G, hH'H, hG'f, hH'f, rfl⟩ := ih hy_fin
      have hmem : x ∈ G'.leftOptions.image (· + H') ∪ H'.leftOptions.image (G' + ·) ∨
          x ∈ G'.rightOptions.image (· + H') ∪ H'.rightOptions.image (G' + ·) := by
        rw [← leftOptions_add_of_isFiniteForm hG'f hH'f,
          ← rightOptions_add_of_isFiniteForm hG'f hH'f]
        exact hxy
      rcases hmem with hL | hR
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hL
        rcases hL with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
        · exact ⟨u, H', .head (Or.inl hu) hG'G, hH'H,
            isFiniteForm_option_add_left hH'f ha_fin, hH'f, rfl⟩
        · exact ⟨G', v, hG'G, .head (Or.inl hv) hH'H,
            hG'f, isFiniteForm_option_add_right hG'f ha_fin, rfl⟩
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hR
        rcases hR with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
        · exact ⟨u, H', .head (Or.inr hu) hG'G, hH'H,
            isFiniteForm_option_add_left hH'f ha_fin, hH'f, rfl⟩
        · exact ⟨G', v, hG'G, .head (Or.inr hv) hH'H,
            hG'f, isFiniteForm_option_add_right hG'f ha_fin, rfl⟩
  exact hmain F (G + H) hF rfl hF_fin

private lemma isQuiet_left_right_of_add {G H : AffineForm}
    (hG : G.IsFiniteForm) (hH : H.IsFiniteForm) (hq : (G + H).IsQuiet) :
    G.IsQuiet ∧ H.IsQuiet := by
  have hg₁ : G ≠ posInf := ((isFiniteForm_def G).mp hG).1
  have hg₂ : G ≠ negInf := ((isFiniteForm_def G).mp hG).2
  have hh₁ : H ≠ posInf := ((isFiniteForm_def H).mp hH).1
  have hh₂ : H ≠ negInf := ((isFiniteForm_def H).mp hH).2
  have hlc : ¬ (G + H).IsLeftCheck := hq.1.2
  have hrc : ¬ (G + H).IsRightCheck := hq.2.2
  simp only [isLeftCheck_def, leftOptions_add_of_isFiniteForm hG hH, Finset.mem_union,
    Finset.mem_image] at hlc
  simp only [isRightCheck_def, rightOptions_add_of_isFiniteForm hG hH, Finset.mem_union,
    Finset.mem_image] at hrc
  refine ⟨⟨⟨hg₁, fun hc => hlc (.inl ⟨posInf, hc, posInf_add hh₂⟩)⟩,
           ⟨hg₂, fun hc => hrc (.inl ⟨negInf, hc, negInf_add hh₁⟩)⟩⟩,
          ⟨⟨hh₁, fun hc => hlc (.inr ⟨posInf, hc, add_posInf hg₂⟩)⟩,
           ⟨hh₂, fun hc => hrc (.inr ⟨negInf, hc, add_negInf hg₁⟩)⟩⟩⟩

theorem IsAffineImpartial.add {G H : AffineForm}
    (hG : G.IsAffineImpartial) (hH : H.IsAffineImpartial) : (G + H).IsAffineImpartial := by
  refine ⟨hG.1.add hH.1, fun F hF hFq => ?_⟩
  have hF_fin : F.IsFiniteForm := (isFiniteForm_def F).mpr ⟨hFq.1.1, hFq.2.1⟩
  obtain ⟨G', H', hG'G, hH'H, hG'f, hH'f, rfl⟩ :=
    follower_add_finite hG.isFiniteForm hH.isFiniteForm hF_fin hF
  obtain ⟨hG'q, hH'q⟩ := isQuiet_left_right_of_add hG'f hH'f hFq
  exact (hG.2 G' hG'G hG'q).add (hH.2 H' hH'H hH'q)

@[simp] theorem isAffineImpartial_conj_iff {G : AffineForm} :
    (conj G).IsAffineImpartial ↔ G.IsAffineImpartial := by
  constructor
  · intro h; have h' := h.conj_eq; rw [conj_conj] at h'; exact h'.symm ▸ h
  · intro h; rwa [h.conj_eq]

@[simp] theorem isAffineImpartial_zeroForm : zeroForm.IsAffineImpartial := by
  refine ⟨⟨isFiniteForm_zeroForm, by simp [leftOptions_zeroForm, rightOptions_zeroForm]⟩,
    fun F hF hFq => ?_⟩
  rw [follower_zeroForm_iff] at hF
  rcases hF with rfl | rfl | rfl
  · exact ⟨isFiniteForm_zeroForm, by simp [leftOptions_zeroForm, rightOptions_zeroForm]⟩
  · exact absurd rfl hFq.2.1
  · exact absurd rfl hFq.1.1

@[simp] theorem isAffineImpartial_moonForm : moonForm.IsAffineImpartial := by
  refine ⟨⟨isFiniteForm_moonForm, by simp [leftOptions_moonForm, rightOptions_moonForm]⟩,
    fun F hF hFq => ?_⟩
  rw [follower_moonForm_iff] at hF
  rcases hF with rfl | rfl | rfl
  · exact absurd (by simp [isLeftCheck_def, leftOptions_moonForm]) hFq.1.2
  · exact absurd rfl hFq.1.1
  · exact absurd rfl hFq.2.1

theorem IsAffineImpartial.isLeftCheck_and_isRightCheck_of_not_isQuiet {G : AffineForm}
    (hG : G.IsAffineImpartial) (hnq : ¬ G.IsQuiet) :
    G.IsLeftCheck ∧ G.IsRightCheck := by
  have hlc : G.IsLeftCheck := by
    by_contra hc; exact hnq (hG.isQuiet_iff_not_isLeftCheck.mpr hc)
  exact ⟨hlc, hG.isLeftCheck_iff_isRightCheck.mp hlc⟩

theorem IsAffineImpartial.outcome_next_of_not_isQuiet {G : AffineForm}
    (hG : G.IsAffineImpartial) (hnq : ¬ G.IsQuiet) : G.outcome = .next := by
  obtain ⟨hlc, hrc⟩ := hG.isLeftCheck_and_isRightCheck_of_not_isQuiet hnq
  have hlf : G.leftWinsFirst = true :=
    (leftWinsFirst_eq_true_iff_of_isFiniteForm hG.isFiniteForm).mpr ⟨posInf, hlc, by simp⟩
  have hls : G.leftWinsSecond = false :=
    (leftWinsSecond_eq_false_iff_of_isFiniteForm hG.isFiniteForm).mpr ⟨negInf, hrc, by simp⟩
  rw [outcome_eq_iff]; simp [hlf, hls]

/-! ### Impartial equality ($=_{\mathbb{Im}^\infty}$) and nimbers ($*n$) -/

/-- Impartial equality $G =_{\mathbb{Im}^\infty} H$ (Definition 16): for all affine impartial
forms $X \in \mathbb{Im}^\infty$, $o(G + X) = o(H + X)$. -/
@[expose] def ImpartialEquiv (G H : AffineForm) : Prop :=
  ∀ X, X.IsAffineImpartial → (G + X).outcome = (H + X).outcome

theorem impartialEquiv_def (G H : AffineForm) :
    ImpartialEquiv G H ↔ ∀ X, X.IsAffineImpartial → (G + X).outcome = (H + X).outcome := Iff.rfl

@[refl] theorem ImpartialEquiv.refl (G : AffineForm) : ImpartialEquiv G G := fun _ _ => rfl
@[symm] theorem ImpartialEquiv.symm {G H : AffineForm} (h : ImpartialEquiv G H) :
    ImpartialEquiv H G := fun X hX => (h X hX).symm
theorem ImpartialEquiv.trans {G H K : AffineForm}
    (h₁ : ImpartialEquiv G H) (h₂ : ImpartialEquiv H K) : ImpartialEquiv G K :=
  fun X hX => (h₁ X hX).trans (h₂ X hX)

theorem ImpartialEquiv.outcome_eq {G H : AffineForm} (h : ImpartialEquiv G H) :
    G.outcome = H.outcome := by
  simpa using h zeroForm isAffineImpartial_zeroForm

theorem ImpartialEquiv.of_gameEquiv {G H : AffineForm} (h : GameEquiv G H) :
    ImpartialEquiv G H := fun X hX => gameEquiv_iff_forall_outcome_eq.mp h X hX.isFiniteForm

theorem ImpartialEquiv.add_right {G H J : AffineForm}
    (hJ : J.IsAffineImpartial) (h : ImpartialEquiv G H) : ImpartialEquiv (G + J) (H + J) := by
  intro X hX
  rw [add_assoc_any_left G hJ.isFiniteForm hX.isFiniteForm,
    add_assoc_any_left H hJ.isFiniteForm hX.isFiniteForm]
  exact h (J + X) (hJ.add hX)

theorem ImpartialEquiv.add_left {G H J : AffineForm}
    (hJ : J.IsAffineImpartial) (h : ImpartialEquiv G H) : ImpartialEquiv (J + G) (J + H) := by
  rw [add_comm J G, add_comm J H]; exact h.add_right hJ

/-- Canonical nimber literal forms $*n$ in $\mathbb{Np}^\infty$: $*0 = 0 = \{\overline{\infty} \mid
\infty\}$ and $*(n+1) = \{*0, \dots, *n \mid *0, \dots, *n\}$. -/
def nimber : ℕ → AffineForm
  | 0 => zeroForm
  | n + 1 =>
    let S := (Finset.range (n + 1)).image fun k =>
      if h : k < n + 1 then nimber k else zeroForm
    have hS : S.Nonempty := ⟨nimber 0, Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩
    mk S S hS hS
termination_by n => n

@[simp, grind =] theorem nimber_zero : nimber 0 = zeroForm := by rw [nimber]

private lemma nimber_succ_image_eq (n : ℕ) :
    ((Finset.range (n + 1)).image fun k => if _ : k < n + 1 then nimber k else zeroForm) =
      (Finset.range (n + 1)).image nimber := by
  ext x; simp only [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    have hlt := Finset.mem_range.mp hk
    split_ifs
    rfl
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    have hlt := Finset.mem_range.mp hk
    split_ifs
    rfl

@[simp] theorem isFiniteForm_nimber (n : ℕ) : (nimber n).IsFiniteForm := by
  cases n with
  | zero => rw [nimber_zero]; exact isFiniteForm_zeroForm
  | succ n => rw [nimber]; exact isFiniteForm_mk _ _ _ _

@[simp, grind =] theorem leftOptions_nimber_succ (n : ℕ) :
    (nimber (n + 1)).leftOptions = (Finset.range (n + 1)).image nimber := by
  have h1 : (nimber (n + 1)).leftOptions =
      (Finset.range (n + 1)).image fun k => if _ : k < n + 1 then nimber k else zeroForm := by
    rw [nimber]; exact leftOptions_mk _ _ _ _
  rw [h1, nimber_succ_image_eq]

@[simp, grind =] theorem rightOptions_nimber_succ (n : ℕ) :
    (nimber (n + 1)).rightOptions = (Finset.range (n + 1)).image nimber := by
  have h1 : (nimber (n + 1)).rightOptions =
      (Finset.range (n + 1)).image fun k => if _ : k < n + 1 then nimber k else zeroForm := by
    rw [nimber]; exact rightOptions_mk _ _ _ _
  rw [h1, nimber_succ_image_eq]

theorem nimber_succ (n : ℕ) :
    nimber (n + 1) =
      mk ((Finset.range (n + 1)).image nimber) ((Finset.range (n + 1)).image nimber)
        ⟨nimber 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
        ⟨nimber 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩ := by
  have hfin := isFiniteForm_nimber (n + 1)
  rw [← mk_leftOptions_rightOptions hfin]
  exact (mk_eq_mk).mpr ⟨leftOptions_nimber_succ n, rightOptions_nimber_succ n⟩

theorem isConwayForm_nimber (n : ℕ) : (nimber n).IsConwayForm := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [nimber_zero]; exact isConwayForm_zeroForm
    | succ m =>
      rw [isConwayForm_def]
      refine ⟨isFiniteForm_nimber (m + 1), fun F hF => ?_⟩
      have hF' : F.Follower (mk ((Finset.range (m + 1)).image nimber)
          ((Finset.range (m + 1)).image nimber)
          ⟨nimber 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
          ⟨nimber 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩) :=
        nimber_succ m ▸ hF
      have hF'' := follower_mk_iff.mp hF'
      rcases hF'' with hfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
      · rw [hfl, ← nimber_succ]
        simp only [isCheck_def, isLeftCheck_def, isRightCheck_def, leftOptions_nimber_succ,
          rightOptions_nimber_succ, Finset.mem_image]
        rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩)
        · exact ((isFiniteForm_def (nimber k)).mp (isFiniteForm_nimber k)).1 hk
        · exact ((isFiniteForm_def (nimber k)).mp (isFiniteForm_nimber k)).2 hk
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        exact ((isConwayForm_def _).mp (ih k (Finset.mem_range.mp hk))).2 F hFy
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        exact ((isConwayForm_def _).mp (ih k (Finset.mem_range.mp hk))).2 F hFy

@[simp, grind =] theorem conj_nimber (n : ℕ) : conj (nimber n) = nimber n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hcfin := isFiniteForm_conj.mpr (isFiniteForm_nimber (m + 1))
      have hfin := isFiniteForm_nimber (m + 1)
      have h1 := mk_leftOptions_rightOptions hcfin
      have h2 := mk_leftOptions_rightOptions hfin
      calc conj (nimber (m + 1))
          = mk (conj (nimber (m + 1))).leftOptions (conj (nimber (m + 1))).rightOptions
              (leftOptions_nonempty_iff.mpr hcfin) (rightOptions_nonempty_iff.mpr hcfin) := h1.symm
        _ = mk (nimber (m + 1)).leftOptions (nimber (m + 1)).rightOptions
              (leftOptions_nonempty_iff.mpr hfin) (rightOptions_nonempty_iff.mpr hfin) := by
            rw [mk_eq_mk, leftOptions_conj, rightOptions_conj,
              leftOptions_nimber_succ, rightOptions_nimber_succ]
            have himg : ((Finset.range (m + 1)).image nimber).image conj =
                (Finset.range (m + 1)).image nimber := by
              ext z; simp only [Finset.mem_image]
              exact ⟨fun ⟨w, ⟨k, hk, hkw⟩, hz⟩ =>
                  ⟨k, hk, by rw [← hz, ← hkw, ih k (Finset.mem_range.mp hk)]⟩,
                fun ⟨k, hk, hz⟩ =>
                  ⟨nimber k, ⟨k, hk, rfl⟩, by rw [← hz, ih k (Finset.mem_range.mp hk)]⟩⟩
            exact ⟨himg, himg⟩
        _ = nimber (m + 1) := h2

theorem isSymmetric_nimber (n : ℕ) : (nimber n).IsSymmetric := by
  refine ⟨isFiniteForm_nimber n, ?_⟩
  cases n with
  | zero => simp [leftOptions_zeroForm, rightOptions_zeroForm]
  | succ m =>
    rw [leftOptions_nimber_succ, rightOptions_nimber_succ]
    ext z; simp only [Finset.mem_image]
    exact ⟨fun ⟨k, hk, hz⟩ => ⟨nimber k, ⟨k, hk, rfl⟩, by rw [← hz, conj_nimber]⟩,
           fun ⟨w, ⟨k, hk, hkw⟩, hz⟩ => ⟨k, hk, by rw [← hz, ← hkw, conj_nimber]⟩⟩

private lemma follower_nimber_eq {n : ℕ} {F : AffineForm}
    (hF : Follower F (nimber n)) : F = posInf ∨ F = negInf ∨ ∃ m ≤ n, F = nimber m := by
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    cases n with
    | zero =>
      rw [nimber_zero, follower_zeroForm_iff] at hF
      rcases hF with rfl | rfl | rfl
      · exact .inr (.inr ⟨0, le_rfl, nimber_zero.symm⟩)
      · exact .inr (.inl rfl)
      · exact .inl rfl
    | succ m =>
      have hF' : F.Follower (mk ((Finset.range (m + 1)).image nimber)
          ((Finset.range (m + 1)).image nimber)
          ⟨nimber 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
          ⟨nimber 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩) :=
        nimber_succ m ▸ hF
      have hF'' := follower_mk_iff.mp hF'
      rcases hF'' with hfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
      · exact .inr (.inr ⟨m + 1, le_rfl, hfl.trans (nimber_succ m).symm⟩)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        have hklt := Finset.mem_range.mp hk
        rcases ih k hklt hFy with rfl | rfl | ⟨p, hp, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨p, by omega, rfl⟩)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        have hklt := Finset.mem_range.mp hk
        rcases ih k hklt hFy with rfl | rfl | ⟨p, hp, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨p, by omega, rfl⟩)

@[simp] theorem isAffineImpartial_nimber (n : ℕ) : (nimber n).IsAffineImpartial := by
  refine ⟨isSymmetric_nimber n, fun F hF hFq => ?_⟩
  rcases follower_nimber_eq hF with rfl | rfl | ⟨m, _, rfl⟩
  · exact absurd rfl hFq.1.1
  · exact absurd rfl hFq.2.1
  · exact isSymmetric_nimber m

@[simp] theorem rank_nimber (n : ℕ) : (nimber n).rank = n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [nimber_zero, rank_eq_birthday_add_one isFiniteForm_zeroForm, birthday_zeroForm]
    | succ m =>
      have hr : (nimber (m + 1)).rank =
          1 + max ((nimber (m + 1)).leftOptions.sup rank)
              ((nimber (m + 1)).rightOptions.sup rank) := by
        have hmk := mk_leftOptions_rightOptions (isFiniteForm_nimber (m + 1))
        calc (nimber (m + 1)).rank
            = (mk (nimber (m + 1)).leftOptions (nimber (m + 1)).rightOptions _ _).rank :=
              congrArg rank hmk.symm
          _ = 1 + max ((nimber (m + 1)).leftOptions.sup rank)
              ((nimber (m + 1)).rightOptions.sup rank) := rank_mk _ _ _ _
      rw [hr, leftOptions_nimber_succ, rightOptions_nimber_succ, max_self, Finset.sup_image]
      have hsup : (Finset.range (m + 1)).sup (rank ∘ nimber) = m + 1 := by
        refine le_antisymm (Finset.sup_le fun k hk => ?_) ?_
        · have hklt := Finset.mem_range.mp hk; rw [Function.comp_apply, ih k hklt]; omega
        · have hm := Finset.mem_range.mpr (Nat.lt_succ_self m)
          have hle := Finset.le_sup (f := rank ∘ nimber) hm
          rwa [Function.comp_apply, ih m (Nat.lt_succ_self m)] at hle
      rw [hsup]; omega

theorem nimber_injective : Function.Injective nimber := fun a b h => by
  have := congrArg rank h; simp only [rank_nimber] at this; omega

@[simp] theorem nimber_eq_nimber_iff {a b : ℕ} : nimber a = nimber b ↔ a = b :=
  nimber_injective.eq_iff

@[simp] theorem gameEquiv_nimber_add_nimber (n : ℕ) : GameEquiv (nimber n + nimber n) zeroForm := by
  simpa [conj_nimber] using (isConwayForm_nimber n).add_conj_gameEquiv_zero

@[simp] theorem outcome_nimber_add_nimber (n : ℕ) : (nimber n + nimber n).outcome = .previous :=
  gameEquiv_zeroForm_iff.mp (gameEquiv_nimber_add_nimber n)

theorem outcome_nimber_add_nimber_of_ne {m n : ℕ} (hne : m ≠ n) :
    (nimber m + nimber n).outcome = .next := by
  wlog hlt : m < n generalizing m n
  · rw [add_comm]; exact this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hsum := (isFiniteForm_nimber m).add (isFiniteForm_nimber n)
  have hlf : (nimber m + nimber n).leftWinsFirst = true := by
    refine (leftWinsFirst_eq_true_iff_of_isFiniteForm hsum).mpr ⟨nimber m + nimber m, ?_, ?_⟩
    · cases n with
      | zero => omega
      | succ k =>
        rw [leftOptions_add_of_isFiniteForm (isFiniteForm_nimber m) (isFiniteForm_nimber (k + 1)),
          leftOptions_nimber_succ]
        exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)))
    · have := outcome_nimber_add_nimber m
      rw [outcome_eq_iff, Outcome.leftWinsSecond_previous] at this
      exact this.2
  have hsym := (isSymmetric_nimber m).add (isSymmetric_nimber n)
  have hls := hsym.leftWinsFirst_iff_not_leftWinsSecond
  rw [hlf] at hls
  have hlsf : (nimber m + nimber n).leftWinsSecond = false := by
    cases h : (nimber m + nimber n).leftWinsSecond with
    | false => rfl
    | true => rw [h] at hls; cases hls
  rw [outcome_eq_iff, Outcome.leftWinsFirst_next, Outcome.leftWinsSecond_next]
  exact ⟨hlf, hlsf⟩

/-- Theorem 20 (`nimbers`): for $G \in \mathbb{Im}^\infty$, $G =_{\mathbb{Im}^\infty} *n$ iff
$G + *n \in \mathscr{P}$. -/
theorem nimber_impartialEquiv_iff {G : AffineForm} (_hG : G.IsAffineImpartial) (n : ℕ) :
    ImpartialEquiv G (nimber n) ↔ (G + nimber n).outcome = .previous := by
  constructor
  · intro heq
    have hout := heq (nimber n) (isAffineImpartial_nimber n)
    rwa [outcome_nimber_add_nimber] at hout
  · intro hp
    have hge : GameEquiv G (nimber n) :=
      (isConwayForm_nimber n).isConwayGame.gameEquiv_iff_outcome_add_conj.mpr
        (by simpa [conj_nimber] using hp)
    exact ImpartialEquiv.of_gameEquiv hge

theorem gameEquiv_nimber_of_add_outcome_previous {G : AffineForm} {n : ℕ}
    (hp : (G + nimber n).outcome = .previous) : GameEquiv G (nimber n) :=
  (isConwayForm_nimber n).isConwayGame.gameEquiv_iff_outcome_add_conj.mpr
    (by simpa [conj_nimber] using hp)

/-- Subset $\mathbb{nim} \subseteq \mathbb{Im}^\infty$ of affine impartial forms equivalent to a
nimber (Notation 21). -/
@[expose] def IsNimberEquivalent (G : AffineForm) : Prop :=
  G.IsAffineImpartial ∧ ∃ n : ℕ, ImpartialEquiv G (nimber n)

theorem isNimberEquivalent_def (G : AffineForm) :
    G.IsNimberEquivalent ↔ G.IsAffineImpartial ∧ ∃ n : ℕ, ImpartialEquiv G (nimber n) := Iff.rfl

theorem isNimberEquivalent_iff_exists_previous {G : AffineForm} (hG : G.IsAffineImpartial) :
    G.IsNimberEquivalent ↔ ∃ n : ℕ, (G + nimber n).outcome = .previous :=
  ⟨fun ⟨_, n, h⟩ => ⟨n, (nimber_impartialEquiv_iff hG n).mp h⟩,
   fun ⟨n, h⟩ => ⟨hG, n, (nimber_impartialEquiv_iff hG n).mpr h⟩⟩

/-! ### Loony games and uniqueness of the moon $\moon = \{\infty \mid \overline{\infty}\}$ -/

/-- Definition 22 (Loony Game): $G \in \mathbb{Np}^\infty$ is loony if for every quiet
$X \in \mathbb{Np}^\infty \cap (\mathscr{N} \cup \mathscr{P})$, $(G + X) \in \mathscr{N}$. -/
@[expose] def IsLoony (G : AffineForm) : Prop :=
  ∀ X, X.IsQuiet → (X.outcome = .next ∨ X.outcome = .previous) → (G + X).outcome = .next

theorem isLoony_def (G : AffineForm) :
    G.IsLoony ↔
      ∀ X, X.IsQuiet → (X.outcome = .next ∨ X.outcome = .previous) → (G + X).outcome = .next :=
  Iff.rfl

theorem IsLoony.isFiniteForm {G : AffineForm} (h : G.IsLoony) : G.IsFiniteForm := by
  have h0 := h zeroForm isConwayForm_zeroForm.isQuiet (.inr outcome_zeroForm)
  refine (isFiniteForm_def G).mpr ⟨?_, ?_⟩ <;> rintro rfl
  · rw [posInf_add ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).2, outcome_posInf] at h0
    cases h0
  · rw [negInf_add ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).1, outcome_negInf] at h0
    cases h0

/-- Observation 23: there are no loony games among Conway forms (and hence none in
$\mathbb{Np}$). -/
theorem not_isLoony_of_isConwayForm {G : AffineForm} (hG : G.IsConwayForm) : ¬ G.IsLoony := by
  intro hloo
  rcases ho : G.outcome with _ | _ | _ | _
  · have h1 := hloo zeroForm isConwayForm_zeroForm.isQuiet (.inr outcome_zeroForm)
    rw [outcome_add_zeroForm, ho] at h1; cases h1
  · have hcG : (conj G).IsConwayForm := isConwayForm_conj_iff.mpr hG
    have hc_out : (conj G).outcome = .next := by rw [outcome_conj, ho]; rfl
    have h1 := hloo (conj G) hcG.isQuiet (.inl hc_out)
    have h2 := gameEquiv_zeroForm_iff.mp hG.add_conj_gameEquiv_zero
    rw [h1] at h2; cases h2
  · have h1 := hloo zeroForm isConwayForm_zeroForm.isQuiet (.inr outcome_zeroForm)
    rw [outcome_add_zeroForm, ho] at h1; cases h1
  · have h1 := hloo zeroForm isConwayForm_zeroForm.isQuiet (.inr outcome_zeroForm)
    rw [outcome_add_zeroForm, ho] at h1; cases h1

/-- Observation 24: $\moon = \{\infty \mid \overline{\infty}\}$ is loony. -/
theorem isLoony_moonForm : moonForm.IsLoony := by
  intro X hXq _
  have hq := (isQuiet_def X).mp hXq
  have hXfin : X.IsFiniteForm := (isFiniteForm_def X).mpr ⟨hq.1.1, hq.2.1⟩
  have hM := isFiniteForm_moonForm
  have hlf : (moonForm + X).leftWinsFirst = true := by
    refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hM.add hXfin)).mpr ⟨posInf + X, ?_, ?_⟩
    · rw [leftOptions_add_of_isFiniteForm hM hXfin, leftOptions_moonForm]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
    · rw [posInf_add hq.2.1]; simp
  have hls : (moonForm + X).leftWinsSecond = false := by
    refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hM.add hXfin)).mpr ⟨negInf + X, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm hM hXfin, rightOptions_moonForm]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
    · rw [negInf_add hq.1.1]; simp
  rw [outcome_eq_iff]; simp [hlf, hls]

/-- Helper: if $G \notin \{\infty, \overline{\infty}\}$ and $X \in \mathbb{Im}^\infty$ is not quiet,
then $G + X \in \mathscr{N}$. -/
theorem outcome_add_next_of_not_isQuiet {G X : AffineForm}
    (hG : G.IsFiniteForm) (hX : X.IsAffineImpartial) (hnq : ¬ X.IsQuiet) :
    (G + X).outcome = .next := by
  obtain ⟨hlc, hrc⟩ := hX.isLeftCheck_and_isRightCheck_of_not_isQuiet hnq
  have hsum := hG.add hX.isFiniteForm
  have hlf : (G + X).leftWinsFirst = true := by
    refine (leftWinsFirst_eq_true_iff_of_isFiniteForm hsum).mpr ⟨G + posInf, ?_, ?_⟩
    · rw [leftOptions_add_of_isFiniteForm hG hX.isFiniteForm]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ((isLeftCheck_def X).mp hlc))
    · rw [add_posInf ((isFiniteForm_def G).mp hG).2]; simp
  have hls : (G + X).leftWinsSecond = false := by
    refine (leftWinsSecond_eq_false_iff_of_isFiniteForm hsum).mpr ⟨G + negInf, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm hG hX.isFiniteForm]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ((isRightCheck_def X).mp hrc))
    · rw [add_negInf ((isFiniteForm_def G).mp hG).1]; simp
  rw [outcome_eq_iff]; simp [hlf, hls]

/-- Theorem 25 (`loo`): all loony games are equal modulo $\mathbb{Im}^\infty$. -/
theorem loony_impartialEquiv {G G' : AffineForm}
    (hG : G.IsLoony) (hG' : G'.IsLoony) : ImpartialEquiv G G' := by
  intro X hX
  by_cases hq : X.IsQuiet
  · have hXo := hX.isSymmetric.outcome_next_or_previous
    rw [hG X hq hXo, hG' X hq hXo]
  · rw [outcome_add_next_of_not_isQuiet hG.isFiniteForm hX hq,
        outcome_add_next_of_not_isQuiet hG'.isFiniteForm hX hq]

/-! ### Immediate nimbers, protected nimbers, and manoeuvrable forms -/

/-- Immediate nimber indices $\mathcal{G}(S_G) = \{n \in \mathbb{N} \mid \exists x \in
G^{\mathcal{L}}, x \in \mathbb{Im}^\infty \wedge x =_{\mathbb{Im}^\infty} *n\}$ (Definition 21,
$S_G = G^{\mathcal{L}} \cap \mathbb{nim}$). -/
noncomputable def immediateNimberIndices (G : AffineForm) : Finset ℕ :=
  G.leftOptions.attach.biUnion fun ⟨x, _⟩ =>
    by classical exact
      if h : x.IsAffineImpartial ∧ ∃ n : ℕ, (x + nimber n).outcome = .previous
      then {Classical.choose h.2} else ∅

theorem mem_immediateNimberIndices {G : AffineForm} {n : ℕ} :
    n ∈ G.immediateNimberIndices ↔
      ∃ x ∈ G.leftOptions, x.IsAffineImpartial ∧ (x + nimber n).outcome = .previous := by
  classical
  simp only [immediateNimberIndices, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨x, hx, h⟩; split_ifs at h with hex
    · rw [Finset.mem_singleton] at h; subst h
      exact ⟨x, hx, hex.1, Classical.choose_spec hex.2⟩
    · simp at h
  · rintro ⟨x, hx, hximp, hxp⟩
    refine ⟨x, hx, ?_⟩
    have hex : x.IsAffineImpartial ∧ ∃ m : ℕ, (x + nimber m).outcome = .previous :=
      ⟨hximp, n, hxp⟩
    split_ifs
    rw [Finset.mem_singleton]
    have hm := Classical.choose_spec hex.2
    have heq := (nimber_impartialEquiv_iff hximp (Classical.choose hex.2)).mpr hm
    have hout := heq (nimber n) (isAffineImpartial_nimber n)
    rw [hxp] at hout
    by_contra hne
    rw [outcome_nimber_add_nimber_of_ne (Ne.symm hne)] at hout
    cases hout

/-- Protected nimber indices $\mathcal{G}(P_G)$ (Definition 22):
all of $\mathbb{N}$ if $\infty \in G^{\mathcal{L}}$, and otherwise
$\{n \in \mathbb{N} \mid \exists G^{\to L} \in G^{\mathcal{L}}, \infty \in (G^{\to L})^{\mathcal{L}}
\wedge (G^{\to L} + *n) \in \mathscr{L}\}$. -/
def protectedNimberIndices (G : AffineForm) : Set ℕ :=
  if posInf ∈ G.leftOptions then Set.univ
  else { n : ℕ | ∃ gL ∈ G.leftOptions, posInf ∈ gL.leftOptions ∧ (gL + nimber n).outcome = .left }

theorem mem_protectedNimberIndices_of_isLeftCheck {G : AffineForm}
    (h : G.IsLeftCheck) (n : ℕ) : n ∈ G.protectedNimberIndices := by
  simp [protectedNimberIndices, show posInf ∈ G.leftOptions from (isLeftCheck_def G).mp h]

theorem mem_protectedNimberIndices_iff_of_not_isLeftCheck {G : AffineForm}
    (h : ¬ G.IsLeftCheck) {n : ℕ} :
    n ∈ G.protectedNimberIndices ↔
      ∃ gL ∈ G.leftOptions, gL.IsLeftCheck ∧ (gL + nimber n).outcome = .left := by
  have hn : posInf ∉ G.leftOptions := fun hm => h ((isLeftCheck_def G).mpr hm)
  simp [protectedNimberIndices, isLeftCheck_def, hn]

/-- Right-forcing strategy (Definition 23 and Lemma 28): starting at a form `x` where it is
Right's turn, Right can force (using Right-checks followed by any Left response, or directly
via $\overline{\infty} \in x^{\mathcal{R}}$) a move by either player to $\overline{\infty}$ or a
Left move to an affine impartial nimber-equivalent game $*m \in \mathbb{nim}$. -/
inductive RightCanForceNimberOrNegInf : AffineForm → Prop
  | immediate_negInf {x : AffineForm} (hx : x = negInf) : RightCanForceNimberOrNegInf x
  | immediate_nimber {x : AffineForm} {m : ℕ} (hx : x.IsAffineImpartial)
      (hxp : (x + nimber m).outcome = .previous) : RightCanForceNimberOrNegInf x
  | check_negInf {x : AffineForm} (hx : negInf ∈ x.rightOptions) : RightCanForceNimberOrNegInf x
  | step {x y : AffineForm} (hy : y ∈ x.rightOptions) (hy_check : y.IsRightCheck)
      (hL : ∀ z ∈ y.leftOptions, RightCanForceNimberOrNegInf z) :
      RightCanForceNimberOrNegInf x

/-- Definition 23 (Manoeuvrable Form): a quiet form $G \in \mathbb{Im}^\infty$ is manoeuvrable
if after every Left move $x \in G^{\mathcal{L}}$, `RightCanForceNimberOrNegInf x` holds. -/
def IsManoeuvrable (G : AffineForm) : Prop :=
  G.IsAffineImpartial ∧ G.IsQuiet ∧ ∀ x ∈ G.leftOptions, RightCanForceNimberOrNegInf x

theorem isManoeuvrable_def (G : AffineForm) :
    G.IsManoeuvrable ↔
      G.IsAffineImpartial ∧ G.IsQuiet ∧ ∀ x ∈ G.leftOptions, RightCanForceNimberOrNegInf x :=
  Iff.rfl

private noncomputable def forcingNimberSet (x : AffineForm) : Finset ℕ :=
  by classical exact
    if hx : x.IsAffineImpartial ∧ ∃ m, (x + nimber m).outcome = .previous then
      {Classical.choose hx.2}
    else
      x.rightOptions.attach.biUnion fun ⟨y, hy⟩ =>
        y.leftOptions.attach.biUnion fun ⟨z, hz⟩ =>
          have : z.rank < x.rank :=
            lt_trans (rank_lt_of_mem_leftOptions hz) (rank_lt_of_mem_rightOptions hy)
          forcingNimberSet z
termination_by x.rank

private lemma forcing_wins_outside_set {x : AffineForm}
    (hx : RightCanForceNimberOrNegInf x) {n : ℕ} (hn : n ∉ forcingNimberSet x)
    (hx_ne : x ≠ posInf) : (x + nimber n).leftWinsSecond = false := by
  classical
  induction hx with
  | immediate_negInf h =>
    subst h; rw [negInf_add ((isFiniteForm_def (nimber n)).mp (isFiniteForm_nimber n)).1]; simp
  | @immediate_nimber x m hximp hxp =>
    have hex : x.IsAffineImpartial ∧ ∃ k, (x + nimber k).outcome = .previous := ⟨hximp, m, hxp⟩
    have hneq : n ≠ Classical.choose hex.2 := by
      intro hnm; apply hn
      rw [forcingNimberSet]; split_ifs
      rw [Finset.mem_singleton]; exact hnm
    have heq := (nimber_impartialEquiv_iff hximp _).mpr (Classical.choose_spec hex.2)
    have hout := heq (nimber n) (isAffineImpartial_nimber n)
    rw [outcome_nimber_add_nimber_of_ne hneq.symm, outcome_eq_iff] at hout
    simpa using hout.2
  | @check_negInf x hx_r =>
    have hx_fin : x.IsFiniteForm := (isFiniteForm_def x).mpr
      ⟨hx_ne, fun h => by subst h; simp at hx_r⟩
    refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hx_fin.add (isFiniteForm_nimber n))).mpr
      ⟨negInf + nimber n, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm hx_fin (isFiniteForm_nimber n)]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx_r)
    · rw [negInf_add ((isFiniteForm_def (nimber n)).mp (isFiniteForm_nimber n)).1]; simp
  | @step x y hy hy_check hL ih =>
    by_cases hnim : x.IsAffineImpartial ∧ ∃ m, (x + nimber m).outcome = .previous
    · have hneq : n ≠ Classical.choose hnim.2 := by
        intro hnm; apply hn
        rw [forcingNimberSet]; split_ifs
        rw [Finset.mem_singleton]; exact hnm
      have heq := (nimber_impartialEquiv_iff hnim.1 (Classical.choose hnim.2)).mpr
        (Classical.choose_spec hnim.2)
      have hout := heq (nimber n) (isAffineImpartial_nimber n)
      rw [outcome_nimber_add_nimber_of_ne hneq.symm, outcome_eq_iff] at hout
      simpa using hout.2
    · have hn_sub : ∀ z ∈ y.leftOptions, n ∉ forcingNimberSet z := by
        intro z hz hzin; apply hn
        rw [forcingNimberSet]; split_ifs
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨y, hy, z, hz, hzin⟩
      have hx_fin : x.IsFiniteForm := (isFiniteForm_def x).mpr
        ⟨hx_ne, fun h => by subst h; simp at hy⟩
      have hy_rc : negInf ∈ y.rightOptions := (isRightCheck_def y).mp hy_check
      have hy_ne_neg : y ≠ negInf := fun h => by subst h; simp at hy_rc
      by_cases hy_pos : y = posInf
      · subst hy_pos; simp at hy_rc
      · have hy_fin : y.IsFiniteForm := (isFiniteForm_def y).mpr ⟨hy_pos, hy_ne_neg⟩
        have hsum := hx_fin.add (isFiniteForm_nimber n)
        refine (leftWinsSecond_eq_false_iff_of_isFiniteForm hsum).mpr ⟨y + nimber n, ?_, ?_⟩
        · rw [rightOptions_add_of_isFiniteForm hx_fin (isFiniteForm_nimber n)]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
        · refine (leftWinsFirst_eq_false_iff_of_isFiniteForm
            (hy_fin.add (isFiniteForm_nimber n))).mpr fun w hw => ?_
          rw [leftOptions_add_of_isFiniteForm hy_fin (isFiniteForm_nimber n)] at hw
          simp only [Finset.mem_union, Finset.mem_image] at hw
          rcases hw with ⟨z, hz, rfl⟩ | ⟨k, hk, rfl⟩
          · by_cases hz_pos : z = posInf
            · exfalso
              have hz_force := hL z hz
              rw [hz_pos] at hz_force
              cases hz_force with
              | immediate_negInf h => exact posInf_ne_negInf h
              | immediate_nimber h _ => exact ((isFiniteForm_def _).mp h.isFiniteForm).1 rfl
              | check_negInf h => simp at h
              | step hy' _ _ => simp at hy'
            · exact ih z hz (hn_sub z hz) hz_pos
          · rcases eq_or_ne n 0 with hn0 | hn_ne
            · rw [hn0, nimber_zero, leftOptions_zeroForm, Finset.mem_singleton] at hk; subst hk
              rw [add_negInf hy_pos]; simp
            · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
              rw [hm_eq, leftOptions_nimber_succ, Finset.mem_image] at hk
              obtain ⟨i, _, rfl⟩ := hk
              refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
                (hy_fin.add (isFiniteForm_nimber i))).mpr ⟨negInf + nimber i, ?_, ?_⟩
              · rw [rightOptions_add_of_isFiniteForm hy_fin (isFiniteForm_nimber i)]
                exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy_rc)
              · rw [negInf_add ((isFiniteForm_def (nimber i)).mp (isFiniteForm_nimber i)).1]; simp

/-- Lemma 26 (`ff`): if $G \in \mathbb{Im}^\infty$ is manoeuvrable, then $\mathcal{G}(P_G)$ is
finite. -/
theorem IsManoeuvrable.finite_protectedNimberIndices {G : AffineForm}
    (hG : G.IsManoeuvrable) : G.protectedNimberIndices.Finite := by
  classical
  have hGq := (isQuiet_def G).mp hG.2.1
  have hGnlc : ¬ G.IsLeftCheck := hGq.1.2
  let B : Finset ℕ := G.leftOptions.attach.biUnion fun ⟨gL, _⟩ => forcingNimberSet gL
  refine B.finite_toSet.subset fun n hn => ?_
  rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hGnlc] at hn
  obtain ⟨gL, hgL, _, hleft⟩ := hn
  by_contra hnot
  have hnot' : n ∉ forcingNimberSet gL := fun h => hnot (Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨⟨gL, hgL⟩, Finset.mem_attach _ _, h⟩))
  have hgL_ne : gL ≠ posInf := fun h => hGq.1.2 ((isLeftCheck_def G).mpr (h ▸ hgL))
  have hls := forcing_wins_outside_set (hG.2.2 gL hgL) hnot' hgL_ne
  rw [outcome_eq_iff, Outcome.leftWinsSecond_left] at hleft
  have := hleft.2; rw [hls] at this; cases this

private lemma exists_not_mem_of_finite_set {S : Set ℕ} (hfin : S.Finite) : ∃ n, n ∉ S := by
  by_contra! hall
  exact (Set.infinite_univ.mono (fun _ _ => hall _)) hfin

/-- Minimum excluded natural number $\mathrm{mex}(S)$ of a finite set $S \subset \mathbb{N}$. -/
noncomputable def mexSet (S : Set ℕ) : ℕ :=
  by classical exact if h : ∃ n, n ∉ S then Nat.find h else 0

theorem mexSet_not_mem_of_exists {S : Set ℕ} (hex : ∃ n, n ∉ S) : mexSet S ∉ S := by
  classical
  rw [mexSet]; split_ifs
  exact Nat.find_spec hex

theorem lt_mexSet_mem_of_exists {S : Set ℕ} (hex : ∃ n, n ∉ S) {k : ℕ} (hk : k < mexSet S) :
    k ∈ S := by
  classical
  rw [mexSet] at hk; split_ifs at hk
  by_contra hnot; exact Nat.lt_le_asymm hk (Nat.find_min' hex hnot)

theorem mexSet_not_mem {S : Set ℕ} (hfin : S.Finite) : mexSet S ∉ S :=
  mexSet_not_mem_of_exists (exists_not_mem_of_finite_set hfin)

theorem lt_mexSet_mem {S : Set ℕ} (hfin : S.Finite) {k : ℕ} (hk : k < mexSet S) : k ∈ S :=
  lt_mexSet_mem_of_exists (exists_not_mem_of_finite_set hfin) hk

/-- Combined set of immediate and protected nimber indices $\mathcal{G}(S_G \cup P_G)$. -/
@[expose] noncomputable def nimberExclIndices (G : AffineForm) : Set ℕ :=
  (G.immediateNimberIndices : Set ℕ) ∪ G.protectedNimberIndices

theorem nimberExclIndices_def (G : AffineForm) :
    G.nimberExclIndices = (G.immediateNimberIndices : Set ℕ) ∪ G.protectedNimberIndices := rfl

theorem IsManoeuvrable.finite_nimberExclIndices {G : AffineForm} (hG : G.IsManoeuvrable) :
    G.nimberExclIndices.Finite :=
  G.immediateNimberIndices.finite_toSet.union hG.finite_protectedNimberIndices

/-- Helper for the mex theorem (both Lemma 27 `man` and Theorem 34 `gmr`): for any quiet
$G \in \mathbb{Im}^\infty$ whose excluded nimber set $\mathcal{G}(S_G \cup P_G)$ is not all of
$\mathbb{N}$, setting $n = \mathrm{mex}(\mathcal{G}(S_G \cup P_G))$ yields $G + *n \in \mathscr{P}$,
hence $G =_{\mathbb{Im}^\infty} *n$. -/
private lemma impartialEquiv_nimber_mex_of_not_univ {G : AffineForm}
    (hG : G.IsAffineImpartial) (hnq : ¬ G.IsLeftCheck)
    (hex : ∃ n, n ∉ G.nimberExclIndices) :
    ImpartialEquiv G (nimber (mexSet G.nimberExclIndices)) := by
  classical
  set n := mexSet G.nimberExclIndices
  have hn_not_mem : n ∉ G.nimberExclIndices := by
    change mexSet G.nimberExclIndices ∉ G.nimberExclIndices
    rw [mexSet]; split_ifs
    exact Nat.find_spec hex
  have hlt_mem : ∀ k < n, k ∈ G.nimberExclIndices := fun k hk => by
    change k < mexSet G.nimberExclIndices at hk
    rw [mexSet] at hk; split_ifs at hk
    by_contra hnot; exact Nat.lt_le_asymm hk (Nat.find_min' hex hnot)
  have hn_not_imm : n ∉ G.immediateNimberIndices := fun h => hn_not_mem (.inl h)
  have hn_not_prot : n ∉ G.protectedNimberIndices := fun h => hn_not_mem (.inr h)
  rw [nimber_impartialEquiv_iff hG]
  have hlf : (G + nimber n).leftWinsFirst = false := by
    refine (leftWinsFirst_eq_false_iff_of_isFiniteForm
      (hG.isFiniteForm.add (isFiniteForm_nimber n))).mpr fun w hw => ?_
    rw [leftOptions_add_of_isFiniteForm hG.isFiniteForm (isFiniteForm_nimber n)] at hw
    simp only [Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ⟨gL, hgL, rfl⟩ | ⟨k, hk, rfl⟩
    · by_cases hpos : gL = posInf
      · subst hpos; exact absurd ((isLeftCheck_def G).mpr hgL) hnq
      · by_cases hneg : gL = negInf
        · subst hneg; rw [negInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber n)).1]; simp
        · have hgL_fin : gL.IsFiniteForm := (isFiniteForm_def gL).mpr ⟨hpos, hneg⟩
          by_cases hgLq : gL.IsQuiet
          · have hgL_imp : gL.IsAffineImpartial := hG.of_isOption (Or.inl hgL) hgLq
            have hne_prev : (gL + nimber n).outcome ≠ .previous := fun hp =>
              hn_not_imm (mem_immediateNimberIndices.mpr ⟨gL, hgL, hgL_imp, hp⟩)
            have hsym := hgL_imp.1.add (isSymmetric_nimber n)
            rcases hsym.outcome_next_or_previous with hnext | hprev
            · rw [outcome_eq_iff] at hnext; simpa using hnext.2
            · exact (hne_prev hprev).elim
          · by_cases hgL_rc : gL.IsRightCheck
            · refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
                (hgL_fin.add (isFiniteForm_nimber n))).mpr ⟨negInf + nimber n, ?_, ?_⟩
              · rw [rightOptions_add_of_isFiniteForm hgL_fin (isFiniteForm_nimber n)]
                exact Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ ((isRightCheck_def gL).mp hgL_rc))
              · rw [negInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber n)).1]; simp
            · have hgL_lc : gL.IsLeftCheck := by
                by_contra hnlc
                exact hgLq ((isQuiet_def gL).mpr ⟨⟨hpos, hnlc⟩, ⟨hneg, hgL_rc⟩⟩)
              have hne_left : (gL + nimber n).outcome ≠ .left := fun hl =>
                hn_not_prot ((mem_protectedNimberIndices_iff_of_not_isLeftCheck hnq).mpr
                  ⟨gL, hgL, hgL_lc, hl⟩)
              have hwlf : (gL + nimber n).leftWinsFirst = true :=
                (leftWinsFirst_eq_true_iff_of_isFiniteForm
                  (hgL_fin.add (isFiniteForm_nimber n))).mpr ⟨posInf + nimber n, by
                    rw [leftOptions_add_of_isFiniteForm hgL_fin (isFiniteForm_nimber n)]
                    exact Finset.mem_union_left _
                      (Finset.mem_image_of_mem _ ((isLeftCheck_def gL).mp hgL_lc)),
                    by rw [posInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber n)).2]; simp⟩
              cases ho : (gL + nimber n).outcome with
              | left => exact (hne_left ho).elim
              | next => rw [outcome_eq_iff] at ho; simpa using ho.2
              | previous => rw [outcome_eq_iff] at ho; rw [hwlf] at ho; cases ho.1
              | right => rw [outcome_eq_iff] at ho; rw [hwlf] at ho; cases ho.1
    · rcases eq_or_ne n 0 with hn0 | hn_ne
      · rw [hn0, nimber_zero, leftOptions_zeroForm, Finset.mem_singleton] at hk; subst hk
        rw [add_negInf ((isFiniteForm_def G).mp hG.isFiniteForm).1]; simp
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
        rw [hm_eq, leftOptions_nimber_succ, Finset.mem_image] at hk
        obtain ⟨i, hi, rfl⟩ := hk
        have hilt : i < n := by have := Finset.mem_range.mp hi; omega
        rcases hlt_mem i hilt with himm | hprot
        · obtain ⟨gL, hgL, hgL_imp, hgp⟩ := mem_immediateNimberIndices.mp himm
          refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
            (hG.isFiniteForm.add (isFiniteForm_nimber i))).mpr ⟨conj gL + nimber i, ?_, ?_⟩
          · rw [rightOptions_add_of_isFiniteForm hG.isFiniteForm (isFiniteForm_nimber i)]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (by rw [hG.1.2]; exact Finset.mem_image_of_mem _ hgL))
          · rw [hgL_imp.conj_eq, (outcome_eq_iff.mp hgp).1]; rfl
        · obtain ⟨gL, hgL, _, hleft⟩ :=
            (mem_protectedNimberIndices_iff_of_not_isLeftCheck hnq).mp hprot
          refine (leftWinsSecond_eq_false_iff_of_isFiniteForm
            (hG.isFiniteForm.add (isFiniteForm_nimber i))).mpr ⟨conj gL + nimber i, ?_, ?_⟩
          · rw [rightOptions_add_of_isFiniteForm hG.isFiniteForm (isFiniteForm_nimber i)]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (by rw [hG.1.2]; exact Finset.mem_image_of_mem _ hgL))
          · have hconj : (conj gL + nimber i).outcome = (gL + nimber i).outcome.swap := by
              have hc : conj (gL + nimber i) = conj gL + nimber i := by
                rw [conj_add, conj_nimber]
              rw [← hc, outcome_conj]
            rw [hleft] at hconj; rw [outcome_eq_iff] at hconj; exact hconj.1
  have hsym := (hG.1.add (isSymmetric_nimber n)).outcome_next_or_previous
  rcases hsym with hnext | hprev
  · rw [outcome_eq_iff] at hnext; rw [hnext.1] at hlf; cases hlf
  · exact hprev

/-- Lemma 27 (`man`): if $G \in \mathbb{Im}^\infty$ is manoeuvrable, then
$G =_{\mathbb{Im}^\infty} *n$ where $n = \mathrm{mex}(\mathcal{G}(S_G \cup P_G))$. -/
theorem IsManoeuvrable.impartialEquiv_nimber_mex {G : AffineForm} (hG : G.IsManoeuvrable) :
    ImpartialEquiv G (nimber (mexSet G.nimberExclIndices)) :=
  impartialEquiv_nimber_mex_of_not_univ hG.1 ((isQuiet_def G).mp hG.2.1).1.2
    (exists_not_mem_of_finite_set hG.finite_nimberExclIndices)

theorem IsManoeuvrable.isNimberEquivalent {G : AffineForm} (hG : G.IsManoeuvrable) :
    G.IsNimberEquivalent := ⟨hG.1, _, hG.impartialEquiv_nimber_mex⟩

private lemma not_leftWinsSecond_of_forcing_add_nonNimber {x B : AffineForm}
    (hx : RightCanForceNimberOrNegInf x) (hx_ne : x ≠ posInf)
    (hB : B.IsAffineImpartial) (hBq : B.IsQuiet) (hBn : ¬ B.IsNimberEquivalent) :
    (x + B).leftWinsSecond = false := by
  have hBq' := (isQuiet_def B).mp hBq
  induction hx with
  | immediate_negInf h =>
    subst h; rw [negInf_add ((isFiniteForm_def B).mp hB.isFiniteForm).1]; simp
  | @immediate_nimber x m hximp hxp =>
    have hne : (nimber m + B).outcome ≠ .previous := fun hp =>
      hBn ((isNimberEquivalent_iff_exists_previous hB).mpr ⟨m, by rwa [add_comm]⟩)
    have hout := (nimber_impartialEquiv_iff hximp m).mpr hxp B hB
    have hsym : (x + B).IsSymmetric := hximp.1.add hB.1
    rcases hsym.outcome_next_or_previous with hnext | hprev
    · rw [outcome_eq_iff] at hnext; simpa using hnext.2
    · exact absurd (hout ▸ hprev) hne
  | @check_negInf x hx_r =>
    have hx_fin : x.IsFiniteForm := (isFiniteForm_def x).mpr
      ⟨hx_ne, fun h => by subst h; simp at hx_r⟩
    refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hx_fin.add hB.isFiniteForm)).mpr
      ⟨negInf + B, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm hx_fin hB.isFiniteForm]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx_r)
    · rw [negInf_add ((isFiniteForm_def B).mp hB.isFiniteForm).1]; simp
  | @step x y hy hy_check hL ih =>
    have hx_fin : x.IsFiniteForm := (isFiniteForm_def x).mpr
      ⟨hx_ne, fun h => by subst h; simp at hy⟩
    have hy_rc : negInf ∈ y.rightOptions := (isRightCheck_def y).mp hy_check
    have hy_ne_neg : y ≠ negInf := fun h => by subst h; simp at hy_rc
    by_cases hy_pos : y = posInf
    · subst hy_pos; simp at hy_rc
    · have hy_fin : y.IsFiniteForm := (isFiniteForm_def y).mpr ⟨hy_pos, hy_ne_neg⟩
      refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hx_fin.add hB.isFiniteForm)).mpr
        ⟨y + B, ?_, ?_⟩
      · rw [rightOptions_add_of_isFiniteForm hx_fin hB.isFiniteForm]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
      · refine (leftWinsFirst_eq_false_iff_of_isFiniteForm (hy_fin.add hB.isFiniteForm)).mpr
          fun w hw => ?_
        rw [leftOptions_add_of_isFiniteForm hy_fin hB.isFiniteForm] at hw
        simp only [Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨z, hz, rfl⟩ | ⟨bL, hbL, rfl⟩
        · by_cases hz_pos : z = posInf
          · exfalso
            have hz_force := hL z hz
            rw [hz_pos] at hz_force
            cases hz_force with
            | immediate_negInf h => exact posInf_ne_negInf h
            | immediate_nimber h _ => exact ((isFiniteForm_def _).mp h.isFiniteForm).1 rfl
            | check_negInf h => simp at h
            | step hy' _ _ => simp at hy'
          · exact ih z hz hz_pos
        · have hbL_ne : bL ≠ posInf := fun h => hBq'.1.2 ((isLeftCheck_def B).mpr (h ▸ hbL))
          by_cases hbL_neg : bL = negInf
          · subst hbL_neg; rw [add_negInf hy_pos]; simp
          · have hbL_fin : bL.IsFiniteForm := (isFiniteForm_def bL).mpr ⟨hbL_ne, hbL_neg⟩
            refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hy_fin.add hbL_fin)).mpr
              ⟨negInf + bL, ?_, ?_⟩
            · rw [rightOptions_add_of_isFiniteForm hy_fin hbL_fin]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy_rc)
            · rw [negInf_add hbL_ne]; simp

private lemma not_rightCanForce_left {A B : AffineForm}
    (hAq : A.IsQuiet)
    (hB : B.IsAffineImpartial) (hBq : B.IsQuiet) (hBn : ¬ B.IsNimberEquivalent)
    (hAB : (A + B).outcome = .previous) : ¬ RightCanForceNimberOrNegInf A := by
  intro hforce
  have hAq' := (isQuiet_def A).mp hAq
  have hls := not_leftWinsSecond_of_forcing_add_nonNimber hforce hAq'.1.1 hB hBq hBn
  rw [outcome_eq_iff, Outcome.leftWinsSecond_previous] at hAB
  rw [hls] at hAB; cases hAB.2

private lemma exists_not_rightCanForce_mem_leftOptions {B : AffineForm}
    (hB : B.IsAffineImpartial) (hBq : B.IsQuiet) (hBn : ¬ B.IsNimberEquivalent) :
    ∃ b ∈ B.leftOptions, ¬ RightCanForceNimberOrNegInf b := by
  by_contra! hall
  exact hBn (IsManoeuvrable.isNimberEquivalent ⟨hB, hBq, hall⟩)

private lemma not_rightCanForce_props {x : AffineForm} (hx : ¬ RightCanForceNimberOrNegInf x) :
    x ≠ negInf ∧ ¬ x.IsRightCheck ∧
      (∀ m, ¬ (x.IsAffineImpartial ∧ (x + nimber m).outcome = .previous)) ∧
      ∀ y ∈ x.rightOptions, y.IsRightCheck →
        ∃ z ∈ y.leftOptions, ¬ RightCanForceNimberOrNegInf z := by
  refine ⟨fun h => hx (.immediate_negInf h),
    fun h => hx (.check_negInf ((isRightCheck_def x).mp h)),
    fun m ⟨hi, hp⟩ => hx (.immediate_nimber hi hp), fun y hy hyc => ?_⟩
  by_contra! hall; exact hx (.step hy hyc hall)

private lemma nonNimber_prev_descent {A B g h : AffineForm}
    (hA : A.IsAffineImpartial) (hB : B.IsAffineImpartial)
    (hg_fol : Follower g A) (hh_fol : StrictFollower h B)
    (hg_nf : ¬ RightCanForceNimberOrNegInf g) (hh_nf : ¬ RightCanForceNimberOrNegInf h)
    (hg_pos : g ≠ posInf) (hh_pos : h ≠ posInf)
    (hgh_loss : (g + h).leftWinsSecond = false)
    (ih : ∀ b < A.birthday + B.birthday,
      ∀ A' B' : AffineForm, A'.IsAffineImpartial → B'.IsAffineImpartial →
        ¬ A'.IsNimberEquivalent → ¬ B'.IsNimberEquivalent →
        A'.birthday + B'.birthday = b → (A' + B').outcome ≠ .previous) : False := by
  have ⟨hg_neg, hg_rc, hg_nn, hg_step⟩ := not_rightCanForce_props hg_nf
  have ⟨hh_neg, hh_rc, hh_nn, hh_step⟩ := not_rightCanForce_props hh_nf
  have hg_fin : g.IsFiniteForm := (isFiniteForm_def g).mpr ⟨hg_pos, hg_neg⟩
  have hh_fin : h.IsFiniteForm := (isFiniteForm_def h).mpr ⟨hh_pos, hh_neg⟩
  obtain ⟨w, hw, hwlf⟩ :=
    (leftWinsSecond_eq_false_iff_of_isFiniteForm (hg_fin.add hh_fin)).mp hgh_loss
  rw [rightOptions_add_of_isFiniteForm hg_fin hh_fin] at hw
  simp only [Finset.mem_union, Finset.mem_image] at hw
  rcases hw with ⟨gR, hgR, rfl⟩ | ⟨hR, hhR, rfl⟩
  · have hgR_ne_neg : gR ≠ negInf := fun heq => hg_rc ((isRightCheck_def g).mpr (heq ▸ hgR))
    have hgR_ne_pos : gR ≠ posInf := by
      intro heq; subst heq; rw [posInf_add hh_neg] at hwlf; simp at hwlf
    have hgR_fin : gR.IsFiniteForm := (isFiniteForm_def gR).mpr ⟨hgR_ne_pos, hgR_ne_neg⟩
    by_cases hgR_rc : gR.IsRightCheck
    · obtain ⟨gRL, hgRL, hgRL_nf⟩ := hg_step gR hgR hgR_rc
      have hgRL_ne_pos : gRL ≠ posInf := by
        intro heq; subst heq
        have hstep := (leftWinsFirst_eq_false_iff_of_isFiniteForm
          (hgR_fin.add hh_fin)).mp hwlf (posInf + h) (by
            rw [leftOptions_add_of_isFiniteForm hgR_fin hh_fin]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgRL))
        rw [posInf_add hh_neg] at hstep; simp at hstep
      have hsub_loss : (gRL + h).leftWinsSecond = false := by
        have h1 := (leftWinsFirst_eq_false_iff_of_isFiniteForm (hgR_fin.add hh_fin)).mp hwlf
          (gRL + h) (by
            rw [leftOptions_add_of_isFiniteForm hgR_fin hh_fin]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgRL))
        simpa using h1
      have : gRL.rank < g.rank :=
        lt_trans (rank_lt_of_mem_leftOptions hgRL) (rank_lt_of_mem_rightOptions hgR)
      exact nonNimber_prev_descent hA hB
        (Relation.ReflTransGen.trans
          (Relation.ReflTransGen.head (Or.inl hgRL) (Relation.ReflTransGen.single (Or.inr hgR)))
          hg_fol)
        hh_fol hgRL_nf hh_nf hgRL_ne_pos hh_pos hsub_loss ih
    · have hgR_lc : ¬ gR.IsLeftCheck := fun hlc => by
        have h1 := (leftWinsFirst_eq_false_iff_of_isFiniteForm (hgR_fin.add hh_fin)).mp hwlf
          (posInf + h) (by
            rw [leftOptions_add_of_isFiniteForm hgR_fin hh_fin]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((isLeftCheck_def gR).mp hlc)))
        rw [posInf_add hh_neg] at h1; simp at h1
      have hh_lc : ¬ h.IsLeftCheck := fun hlc => by
        have h1 := (leftWinsFirst_eq_false_iff_of_isFiniteForm (hgR_fin.add hh_fin)).mp hwlf
          (gR + posInf) (by
            rw [leftOptions_add_of_isFiniteForm hgR_fin hh_fin]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((isLeftCheck_def h).mp hlc)))
        rw [add_posInf hgR_ne_neg] at h1; simp at h1
      have hgRq : gR.IsQuiet := (isQuiet_def gR).mpr ⟨⟨hgR_ne_pos, hgR_lc⟩, ⟨hgR_ne_neg, hgR_rc⟩⟩
      have hhq : h.IsQuiet := (isQuiet_def h).mpr ⟨⟨hh_pos, hh_lc⟩, ⟨hh_neg, hh_rc⟩⟩
      have hgR_fol : StrictFollower gR A := by
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hg_fol with rfl | hst
        · exact .single (Or.inr hgR)
        · exact Relation.TransGen.trans (.single (Or.inr hgR)) hst
      have hgR_imp : gR.IsAffineImpartial :=
        hA.of_follower (Relation.reflTransGen_iff_eq_or_transGen.mpr (.inr hgR_fol)) hgRq
      have hh_imp : h.IsAffineImpartial :=
        hB.of_follower (Relation.reflTransGen_iff_eq_or_transGen.mpr (.inr hh_fol)) hhq
      have hprev : (gR + h).outcome = .previous := by
        have hsym := (hgR_imp.1.add hh_imp.1).outcome_next_or_previous
        rcases hsym with hnext | hprev
        · rw [outcome_eq_iff] at hnext; rw [hnext.1] at hwlf; cases hwlf
        · exact hprev
      have hh_nim : ¬ h.IsNimberEquivalent := fun ⟨_, m, hm⟩ =>
        hh_nn m ⟨hh_imp, (nimber_impartialEquiv_iff hh_imp m).mp hm⟩
      have hgR_nim : ¬ gR.IsNimberEquivalent := fun ⟨_, m, hm⟩ => by
        have hout := hm h hh_imp
        rw [hprev] at hout
        exact hh_nim ⟨hh_imp, m,
          (nimber_impartialEquiv_iff hh_imp m).mpr (by rw [add_comm]; exact hout.symm)⟩
      have hb_lt : gR.birthday + h.birthday < A.birthday + B.birthday :=
        Nat.add_lt_add (birthday_lt_of_strictFollower hgR_fin hgR_fol)
          (birthday_lt_of_strictFollower hh_fin hh_fol)
      exact ih _ hb_lt gR h hgR_imp hh_imp hgR_nim hh_nim rfl hprev
  · have hhR_ne_neg : hR ≠ negInf := fun heq => hh_rc ((isRightCheck_def h).mpr (heq ▸ hhR))
    have hhR_ne_pos : hR ≠ posInf := by
      intro heq; subst heq; rw [add_posInf hg_neg] at hwlf; simp at hwlf
    have hhR_fin : hR.IsFiniteForm := (isFiniteForm_def hR).mpr ⟨hhR_ne_pos, hhR_ne_neg⟩
    by_cases hhR_rc : hR.IsRightCheck
    · obtain ⟨hRL, hhRL, hhRL_nf⟩ := hh_step hR hhR hhR_rc
      have hhRL_ne_pos : hRL ≠ posInf := by
        intro heq; subst heq
        have hstep := (leftWinsFirst_eq_false_iff_of_isFiniteForm
          (hg_fin.add hhR_fin)).mp hwlf (g + posInf) (by
            rw [leftOptions_add_of_isFiniteForm hg_fin hhR_fin]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hhRL))
        rw [add_posInf hg_neg] at hstep; simp at hstep
      have hsub_loss : (g + hRL).leftWinsSecond = false := by
        have h1 := (leftWinsFirst_eq_false_iff_of_isFiniteForm (hg_fin.add hhR_fin)).mp hwlf
          (g + hRL) (by
            rw [leftOptions_add_of_isFiniteForm hg_fin hhR_fin]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hhRL))
        simpa using h1
      have : hRL.rank < h.rank :=
        lt_trans (rank_lt_of_mem_leftOptions hhRL) (rank_lt_of_mem_rightOptions hhR)
      exact nonNimber_prev_descent hA hB hg_fol
        (Relation.TransGen.trans (Relation.TransGen.tail (.single (Or.inl hhRL)) (Or.inr hhR))
          hh_fol)
        hg_nf hhRL_nf hg_pos hhRL_ne_pos hsub_loss ih
    · have hg_lc : ¬ g.IsLeftCheck := fun hlc => by
        have h1 := (leftWinsFirst_eq_false_iff_of_isFiniteForm (hg_fin.add hhR_fin)).mp hwlf
          (posInf + hR) (by
            rw [leftOptions_add_of_isFiniteForm hg_fin hhR_fin]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((isLeftCheck_def g).mp hlc)))
        rw [posInf_add hhR_ne_neg] at h1; simp at h1
      have hhR_lc : ¬ hR.IsLeftCheck := fun hlc => by
        have h1 := (leftWinsFirst_eq_false_iff_of_isFiniteForm (hg_fin.add hhR_fin)).mp hwlf
          (g + posInf) (by
            rw [leftOptions_add_of_isFiniteForm hg_fin hhR_fin]
            exact Finset.mem_union_right _
              (Finset.mem_image_of_mem _ ((isLeftCheck_def hR).mp hlc)))
        rw [add_posInf hg_neg] at h1; simp at h1
      have hgq : g.IsQuiet := (isQuiet_def g).mpr ⟨⟨hg_pos, hg_lc⟩, ⟨hg_neg, hg_rc⟩⟩
      have hhRq : hR.IsQuiet := (isQuiet_def hR).mpr ⟨⟨hhR_ne_pos, hhR_lc⟩, ⟨hhR_ne_neg, hhR_rc⟩⟩
      have hhR_fol : StrictFollower hR B := Relation.TransGen.trans (.single (Or.inr hhR)) hh_fol
      have hg_imp : g.IsAffineImpartial := hA.of_follower hg_fol hgq
      have hhR_imp : hR.IsAffineImpartial :=
        hB.of_follower (Relation.reflTransGen_iff_eq_or_transGen.mpr (.inr hhR_fol)) hhRq
      have hprev : (g + hR).outcome = .previous := by
        have hsym := (hg_imp.1.add hhR_imp.1).outcome_next_or_previous
        rcases hsym with hnext | hprev
        · rw [outcome_eq_iff] at hnext; rw [hnext.1] at hwlf; cases hwlf
        · exact hprev
      have hg_nim : ¬ g.IsNimberEquivalent := fun ⟨_, m, hm⟩ =>
        hg_nn m ⟨hg_imp, (nimber_impartialEquiv_iff hg_imp m).mp hm⟩
      have hhR_nim : ¬ hR.IsNimberEquivalent := fun ⟨_, m, hm⟩ => by
        have hout := hm g hg_imp
        rw [add_comm hR g, hprev] at hout
        exact hg_nim ⟨hg_imp, m,
          (nimber_impartialEquiv_iff hg_imp m).mpr (by rw [add_comm]; exact hout.symm)⟩
      have hg_ble : g.birthday ≤ A.birthday := birthday_le_of_follower hg_fol
      have hhR_blt : hR.birthday < B.birthday := birthday_lt_of_strictFollower hhR_fin hhR_fol
      exact ih _ (by omega) g hR hg_imp hhR_imp hg_nim hhR_nim rfl hprev
termination_by g.rank + h.rank

/-- Lemma 28 (`tl`): if $G, H \in \mathbb{Im}^\infty \setminus \mathbb{nim}$ are not nimber
equivalent, then $G + H \in \mathscr{N}$. -/
theorem nonNimber_add_outcome_next {G H : AffineForm}
    (hG : G.IsAffineImpartial) (hH : H.IsAffineImpartial)
    (hGn : ¬ G.IsNimberEquivalent) (hHn : ¬ H.IsNimberEquivalent) :
    (G + H).outcome = .next := by
  by_contra hne
  have hsum_sym : (G + H).IsSymmetric := hG.1.add hH.1
  have hsum_prev : (G + H).outcome = .previous :=
    (hsum_sym.outcome_next_or_previous).resolve_left hne
  let P : ℕ → Prop := fun b =>
    ∀ A B : AffineForm, A.IsAffineImpartial → B.IsAffineImpartial →
      ¬ A.IsNimberEquivalent → ¬ B.IsNimberEquivalent →
      A.birthday + B.birthday = b → (A + B).outcome ≠ .previous
  have hmain : ∀ b, P b := by
    intro b; induction b using Nat.strong_induction_on with
    | ind b ih =>
      intro A B hA hB hAn hBn hb hAB
      rw [← hb] at ih
      have hAq : A.IsQuiet := by
        by_contra hnq
        rw [add_comm, outcome_add_next_of_not_isQuiet hB.isFiniteForm hA hnq] at hAB
        cases hAB
      have hBq : B.IsQuiet := by
        by_contra hnq
        rw [outcome_add_next_of_not_isQuiet hA.isFiniteForm hB hnq] at hAB
        cases hAB
      have hAq' := (isQuiet_def A).mp hAq
      have hBq' := (isQuiet_def B).mp hBq
      have hA_nf : ¬ RightCanForceNimberOrNegInf A :=
        not_rightCanForce_left hAq hB hBq hBn hAB
      obtain ⟨bL, hbL, hbL_nf⟩ := exists_not_rightCanForce_mem_leftOptions hB hBq hBn
      have hbL_pos : bL ≠ posInf := fun h => hBq'.1.2 ((isLeftCheck_def B).mpr (h ▸ hbL))
      have hbL_loss : (A + bL).leftWinsSecond = false := by
        rw [outcome_eq_iff, Outcome.leftWinsFirst_previous] at hAB
        have hlf := (leftWinsFirst_eq_false_iff_of_isFiniteForm
          (hA.isFiniteForm.add hB.isFiniteForm)).mp hAB.1 (A + bL) (by
            rw [leftOptions_add_of_isFiniteForm hA.isFiniteForm hB.isFiniteForm]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbL))
        simpa using hlf
      exact nonNimber_prev_descent hA hB .refl (.single (Or.inl hbL))
        hA_nf hbL_nf hAq'.1.1 hbL_pos hbL_loss ih
  exact hmain (G.birthday + H.birthday) G H hG hH hGn hHn rfl hsum_prev

/-- An affine impartial form $G$ is impartial-loony if for every $X \in \mathbb{Im}^\infty$,
$o(G + X) = \mathscr{N}$. -/
theorem IsAffineImpartial.add_outcome_next_of_not_isNimberEquivalent {G X : AffineForm}
    (hG : G.IsAffineImpartial) (hGn : ¬ G.IsNimberEquivalent) (hX : X.IsAffineImpartial) :
    (G + X).outcome = .next := by
  by_cases hXnim : X.IsNimberEquivalent
  · obtain ⟨_, n, hXn⟩ := hXnim
    have h1 := hXn G hG
    rw [add_comm X G] at h1
    rw [h1]
    have hne : (G + nimber n).outcome ≠ .previous := fun hp =>
      hGn ((isNimberEquivalent_iff_exists_previous hG).mpr ⟨n, hp⟩)
    rw [add_comm]
    exact ((hG.1.add (isSymmetric_nimber n)).outcome_next_or_previous).resolve_right hne
  · exact nonNimber_add_outcome_next hG hX hGn hXnim

/-- Theorem 29 (`gsg`, Affine Impartial Values): every affine impartial form $G \in
\mathbb{Im}^\infty$ is equivalent modulo $=_{\mathbb{Im}^\infty}$ to either a nimber $*n$ or to
$\moon = \{\infty \mid \overline{\infty}\}$. -/
theorem affineImpartial_values {G : AffineForm} (hG : G.IsAffineImpartial) :
    (∃ n : ℕ, ImpartialEquiv G (nimber n)) ∨ ImpartialEquiv G moonForm := by
  by_cases hnim : G.IsNimberEquivalent
  · exact .inl hnim.2
  · refine .inr fun X hX => ?_
    have hGX := hG.add_outcome_next_of_not_isNimberEquivalent hnim hX
    have hMX : (moonForm + X).outcome = .next := by
      by_cases hXq : X.IsQuiet
      · exact isLoony_moonForm X hXq hX.1.outcome_next_or_previous
      · exact outcome_add_next_of_not_isQuiet isFiniteForm_moonForm hX hXq
    rw [hGX, hMX]

/-- Theorem 31 (`absorbing`): $\moon$ is absorbing modulo $\mathbb{Im}^\infty$:
$\moon + Y =_{\mathbb{Im}^\infty} \moon$ for all $Y \in \mathbb{Im}^\infty$. -/
theorem moon_absorbing {Y : AffineForm} (hY : Y.IsAffineImpartial) :
    ImpartialEquiv (moonForm + Y) moonForm := by
  intro X hX
  rw [add_assoc_any_left moonForm hY.isFiniteForm hX.isFiniteForm]
  have hYX : (Y + X).IsAffineImpartial := hY.add hX
  have h1 : (moonForm + (Y + X)).outcome = .next := by
    by_cases hq : (Y + X).IsQuiet
    · exact isLoony_moonForm (Y + X) hq hYX.1.outcome_next_or_previous
    · exact outcome_add_next_of_not_isQuiet isFiniteForm_moonForm hYX hq
  have h2 : (moonForm + X).outcome = .next := by
    by_cases hq : X.IsQuiet
    · exact isLoony_moonForm X hq hX.1.outcome_next_or_previous
    · exact outcome_add_next_of_not_isQuiet isFiniteForm_moonForm hX hq
  rw [h1, h2]

/-- Corollary 32: $\moon$ is idempotent modulo $\mathbb{Im}^\infty$:
$\moon + \moon =_{\mathbb{Im}^\infty} \moon$. -/
theorem moon_idempotent : ImpartialEquiv (moonForm + moonForm) moonForm :=
  moon_absorbing isAffineImpartial_moonForm

/-- Generalized Sprague-Grundy value (Definition 33): `some n` for $*n$ when
$G \in \mathbb{nim}$, and `none` ($\infty$) when $G =_{\mathbb{Im}^\infty} \moon$. -/
noncomputable def spragueGrundy (G : AffineForm) : Option ℕ :=
  by classical exact
    if h : ∃ n : ℕ, ImpartialEquiv G (nimber n) then some (Classical.choose h) else none

theorem spragueGrundy_eq_some_iff {G : AffineForm} (_hG : G.IsAffineImpartial) {n : ℕ} :
    G.spragueGrundy = some n ↔ ImpartialEquiv G (nimber n) := by
  classical
  constructor
  · intro h
    rw [spragueGrundy] at h; split_ifs at h with hex
    · injection h with h'; subst h'; exact Classical.choose_spec hex
  · intro heq
    have hex : ∃ m : ℕ, ImpartialEquiv G (nimber m) := ⟨n, heq⟩
    rw [spragueGrundy]; split_ifs
    congr 1
    have hc := Classical.choose_spec hex
    have hsame := (hc.symm.trans heq) (nimber n) (isAffineImpartial_nimber n)
    rw [outcome_nimber_add_nimber] at hsame
    by_contra hne
    rw [outcome_nimber_add_nimber_of_ne hne] at hsame; cases hsame

theorem spragueGrundy_eq_none_iff {G : AffineForm} (hG : G.IsAffineImpartial) :
    G.spragueGrundy = none ↔ ImpartialEquiv G moonForm := by
  classical
  constructor
  · intro h
    rw [spragueGrundy] at h; split_ifs at h with hex
    exact (affineImpartial_values hG).resolve_left hex
  · intro heq
    have hnot : ¬ ∃ n, ImpartialEquiv G (nimber n) := by
      rintro ⟨n, hn⟩
      have hcontra := (heq.symm.trans hn) (nimber n) (isAffineImpartial_nimber n)
      rw [outcome_nimber_add_nimber] at hcontra
      have hmn := isLoony_moonForm (nimber n) (isConwayForm_nimber n).isQuiet
        (isSymmetric_nimber n).outcome_next_or_previous
      rw [hmn] at hcontra; cases hcontra
    rw [spragueGrundy]; split_ifs; rfl

/-- Theorem 34 (`gmr`, Affine Impartial Minimum Excluded Rule, moon branch): if $G \in
\mathbb{Im}^\infty$ and $\mathcal{G}(S_G \cup P_G) = \mathbb{N}$, then
$G =_{\mathbb{Im}^\infty} \moon$ (and $\mathcal{G}(G) = \infty$). -/
theorem mexRule_moon {G : AffineForm} (hG : G.IsAffineImpartial)
    (huniv : G.nimberExclIndices = Set.univ) :
    ImpartialEquiv G moonForm ∧ G.spragueGrundy = none := by
  have hnot : ¬ G.IsNimberEquivalent := by
    rintro ⟨_, n, hn⟩
    have hn_mem : n ∈ G.nimberExclIndices := huniv ▸ Set.mem_univ n
    rcases hn_mem with himm | hprot
    · obtain ⟨gL, hgL, _, hgp⟩ := mem_immediateNimberIndices.mp himm
      have hp := (nimber_impartialEquiv_iff hG n).mp hn
      rw [outcome_eq_iff, Outcome.leftWinsFirst_previous] at hp
      have hl := (leftWinsFirst_eq_false_iff_of_isFiniteForm
        (hG.isFiniteForm.add (isFiniteForm_nimber n))).mp hp.1 (gL + nimber n) (by
          rw [leftOptions_add_of_isFiniteForm hG.isFiniteForm (isFiniteForm_nimber n)]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgL))
      rw [(outcome_eq_iff.mp hgp).2] at hl; cases hl
    · have hp := (nimber_impartialEquiv_iff hG n).mp hn
      rw [outcome_eq_iff, Outcome.leftWinsFirst_previous] at hp
      by_cases hlc : posInf ∈ G.leftOptions
      · have hl := (leftWinsFirst_eq_false_iff_of_isFiniteForm
          (hG.isFiniteForm.add (isFiniteForm_nimber n))).mp hp.1 (posInf + nimber n) (by
            rw [leftOptions_add_of_isFiniteForm hG.isFiniteForm (isFiniteForm_nimber n)]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hlc))
        rw [posInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber n)).2] at hl; simp at hl
      · have hnlc : ¬ G.IsLeftCheck := fun hc => hlc ((isLeftCheck_def G).mp hc)
        obtain ⟨gL, hgL, _, hleft⟩ :=
          (mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc).mp hprot
        have hl := (leftWinsFirst_eq_false_iff_of_isFiniteForm
          (hG.isFiniteForm.add (isFiniteForm_nimber n))).mp hp.1 (gL + nimber n) (by
            rw [leftOptions_add_of_isFiniteForm hG.isFiniteForm (isFiniteForm_nimber n)]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgL))
        rw [(outcome_eq_iff.mp hleft).2] at hl; cases hl
  have heq := (affineImpartial_values hG).resolve_left fun ⟨n, hn⟩ => hnot ⟨hG, n, hn⟩
  exact ⟨heq, (spragueGrundy_eq_none_iff hG).mpr heq⟩

/-- Theorem 34 (`gmr`, Affine Impartial Minimum Excluded Rule, nimber branch): if $G \in
\mathbb{Im}^\infty$ and $\mathcal{G}(S_G \cup P_G) \neq \mathbb{N}$, then
$G =_{\mathbb{Im}^\infty} *(\mathrm{mex}(\mathcal{G}(S_G \cup P_G)))$. -/
theorem mexRule_nimber {G : AffineForm} (hG : G.IsAffineImpartial)
    (hne : G.nimberExclIndices ≠ Set.univ) :
    ImpartialEquiv G (nimber (mexSet G.nimberExclIndices)) ∧
      G.spragueGrundy = some (mexSet G.nimberExclIndices) := by
  have hex : ∃ n, n ∉ G.nimberExclIndices := by
    by_contra! hall; exact hne (Set.eq_univ_iff_forall.mpr hall)
  have hnq : ¬ G.IsLeftCheck := fun hlc => by
    apply hne; ext n; simp [nimberExclIndices, mem_protectedNimberIndices_of_isLeftCheck hlc]
  have heq := impartialEquiv_nimber_mex_of_not_univ hG hnq hex
  exact ⟨heq, (spragueGrundy_eq_some_iff hG).mpr heq⟩

/-- Corollary 35: if all immediate options of $G \in \mathbb{Im}^\infty$ are quiet, then
$G$ is a nimber, specifically $G =_{\mathbb{Im}^\infty} *(\mathrm{mex}(\mathcal{G}(S_G)))$. -/
theorem impartialEquiv_nimber_of_quiet_options {G : AffineForm} (hG : G.IsAffineImpartial)
    (hq : ∀ x ∈ G.leftOptions, x.IsQuiet) :
    G.protectedNimberIndices = ∅ ∧
      ImpartialEquiv G (nimber (mexSet (G.immediateNimberIndices : Set ℕ))) := by
  have hnlc : ¬ G.IsLeftCheck := fun hlc =>
    ((isQuiet_def posInf).mp (hq posInf ((isLeftCheck_def G).mp hlc))).1.1 rfl
  have hP : G.protectedNimberIndices = ∅ := by
    ext n; rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
    simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro gL hgL hgc _
    exact ((isQuiet_def gL).mp (hq gL hgL)).1.2 hgc
  have hExcl : G.nimberExclIndices = (G.immediateNimberIndices : Set ℕ) := by
    rw [nimberExclIndices, hP, Set.union_empty]
  have hne : G.nimberExclIndices ≠ Set.univ := fun huniv => by
    obtain ⟨n, hn⟩ := exists_not_mem_of_finite_set G.immediateNimberIndices.finite_toSet
    rw [hExcl] at huniv
    exact hn (huniv ▸ Set.mem_univ n)
  have hmex := (mexRule_nimber hG hne).1
  rw [hExcl] at hmex
  exact ⟨hP, hmex⟩

theorem starForm_eq_nimber_one : starForm = nimber 1 := by
  rw [← mk_leftOptions_rightOptions isFiniteForm_starForm,
    ← mk_leftOptions_rightOptions (isFiniteForm_nimber 1), mk_eq_mk,
    leftOptions_starForm, rightOptions_starForm, leftOptions_nimber_succ,
    rightOptions_nimber_succ]
  simp

end AffineForm

end Papers.arxiv_2101_11699

