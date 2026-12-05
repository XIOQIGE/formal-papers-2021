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

public import Mathlib.Algebra.Order.Monoid.Defs
public import Papers.arxiv_2101_11699.AffineForms

/-!
# Order, Conway Forms, Invertibility, and Game Comparison

Formalization of the order-theoretic and algebraic half of Section 2 ("Affine literal forms and
order") of Urban Larsson, Richard J. Nowakowski, and Carlos P. Santos, *Impartial games with
entailing moves*, arXiv:2101.11699 (v1), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.11699».AffineForm.GameGE`, `GameEquiv`, `GameGT`, `GameFuzzy`, and
  `Papers.«arxiv-2101.11699».FiniteAffineGame`: the outcome-induced preorder, game equivalence,
  strict order, incomparability, and the partially ordered commutative monoid of finite affine
  games modulo equivalence.
- `Papers.«arxiv-2101.11699».AffineForm.IsLeftCheck`, `IsRightCheck`, `IsCheck`, `IsQuiet`,
  `IsConwayForm`, `IsConwayGame`, and `IsInvertible`: checks, quiet forms, Conway forms and
  games, and invertible finite games.
- `Papers.«arxiv-2101.11699».AffineForm.gameGE_zeroForm_iff`, `gameGT_zeroForm_iff`,
  `gameEquiv_zeroForm_iff`, `gameFuzzy_zeroForm_iff`, `zeroForm_gameGT_iff`: Fundamental Theorem
  of Affine Normal Play and Order-Outcome Bijection.
- `Papers.«arxiv-2101.11699».AffineForm.IsConwayGame.add_conj_gameEquiv_zero`,
  `gameGE_add_iff_of_isInvertible`, `gameGE_iff_of_add_gameEquiv_zero`,
  `IsConwayGame.gameGE_iff_outcome_add_conj`, `IsConwayGame.gameEquiv_iff_outcome_add_conj`:
  Conway game invertibility, invertible cancellation, and comparison theorems.

## Source correspondence

- Section 2 (`sec:formsorder`), Definitions 2, 4–6 (`order`, `def:quiet`, `def:conw`),
  Example 7, Theorems 3, 8, 10, 12, 13 (`inflarge`, `thm:ftnp`, `th:conjConway`,
  `th:invcomparison`, `th:compConway`), Corollary 9 (`thm:ftnp2`), and Lemma 11
  (`th:compinvertible`) of `arXiv:2101.11699v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11699

namespace AffineForm

/-! ### Order and equivalence (`GameGE`, `GameEquiv`, `GameGT`, `GameFuzzy`) -/

/-- Outcome-induced game preorder $G \succcurlyeq H$: for all finite forms $X$,
$o(G + X) \geqslant o(H + X)$. -/
@[expose] def GameGE (G H : AffineForm) : Prop :=
  ∀ X, X.IsFiniteForm → (H + X).outcome ≤ (G + X).outcome

theorem gameGE_def (G H : AffineForm) :
    GameGE G H ↔ ∀ X, X.IsFiniteForm → (H + X).outcome ≤ (G + X).outcome := Iff.rfl

/-- Game equality $G = H$ in $\mathbb{Np}^\infty$: $G \succcurlyeq H$ and $H \succcurlyeq G$. -/
@[expose] def GameEquiv (G H : AffineForm) : Prop := GameGE G H ∧ GameGE H G
theorem gameEquiv_def (G H : AffineForm) : GameEquiv G H ↔ GameGE G H ∧ GameGE H G := Iff.rfl

/-- Strict game inequality $G \succ H$: $G \succcurlyeq H$ and not $H \succcurlyeq G$. -/
def GameGT (G H : AffineForm) : Prop := GameGE G H ∧ ¬ GameGE H G
theorem gameGT_def (G H : AffineForm) : GameGT G H ↔ GameGE G H ∧ ¬ GameGE H G := Iff.rfl

/-- Game incomparability $G \parallel H$: neither $G \succcurlyeq H$ nor $H \succcurlyeq G$. -/
def GameFuzzy (G H : AffineForm) : Prop := ¬ GameGE G H ∧ ¬ GameGE H G
theorem gameFuzzy_def (G H : AffineForm) : GameFuzzy G H ↔ ¬ GameGE G H ∧ ¬ GameGE H G := Iff.rfl

@[refl] theorem GameGE.refl (G : AffineForm) : GameGE G G := fun _ _ => le_rfl
theorem GameGE.trans {G H K : AffineForm} (h₁ : GameGE G H) (h₂ : GameGE H K) : GameGE G K :=
  fun X hX => le_trans (h₂ X hX) (h₁ X hX)
theorem GameGE.outcome_le {G H : AffineForm} (h : GameGE G H) : H.outcome ≤ G.outcome := by
  simpa using h zeroForm isFiniteForm_zeroForm

@[refl] theorem GameEquiv.refl (G : AffineForm) : GameEquiv G G := ⟨.refl G, .refl G⟩
@[symm] theorem GameEquiv.symm {G H : AffineForm} (h : GameEquiv G H) : GameEquiv H G :=
  ⟨h.2, h.1⟩
theorem GameEquiv.trans {G H K : AffineForm} (h₁ : GameEquiv G H) (h₂ : GameEquiv H K) :
    GameEquiv G K := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
theorem equivalence_gameEquiv : Equivalence GameEquiv :=
  ⟨GameEquiv.refl, GameEquiv.symm, GameEquiv.trans⟩

theorem gameEquiv_iff_forall_outcome_eq {G H : AffineForm} :
    GameEquiv G H ↔ ∀ X, X.IsFiniteForm → (G + X).outcome = (H + X).outcome :=
  ⟨fun ⟨h₁, h₂⟩ X hX => le_antisymm (h₂ X hX) (h₁ X hX),
   fun h => ⟨fun X hX => (h X hX).ge, fun X hX => (h X hX).le⟩⟩

theorem GameEquiv.outcome_eq {G H : AffineForm} (h : GameEquiv G H) : G.outcome = H.outcome :=
  le_antisymm h.2.outcome_le h.1.outcome_le

theorem GameGE.congr {G₁ G₂ H₁ H₂ : AffineForm}
    (hG : GameEquiv G₁ G₂) (hH : GameEquiv H₁ H₂) : GameGE G₁ H₁ ↔ GameGE G₂ H₂ :=
  ⟨fun h => hG.2.trans (h.trans hH.1), fun h => hG.1.trans (h.trans hH.2)⟩

/-- $\infty$ dominates every form $G \in \mathbb{Np}^\infty$. -/
theorem posInf_gameGE (G : AffineForm) : GameGE posInf G := fun X hX => by
  rw [posInf_add ((isFiniteForm_def X).mp hX).2, outcome_posInf]; exact le_top

/-- Every form $G \in \mathbb{Np}^\infty$ dominates $\overline{\infty}$. -/
theorem gameGE_negInf (G : AffineForm) : GameGE G negInf := fun X hX => by
  rw [negInf_add ((isFiniteForm_def X).mp hX).1, outcome_negInf]; exact bot_le

theorem GameGE.add_right {G H J : AffineForm} (hJ : J.IsFiniteForm) (h : GameGE G H) :
    GameGE (G + J) (H + J) := fun X hX => by
  rw [add_assoc_any_left G hJ hX, add_assoc_any_left H hJ hX]; exact h (J + X) (hJ.add hX)

theorem GameGE.add_left {G H J : AffineForm} (hJ : J.IsFiniteForm) (h : GameGE G H) :
    GameGE (J + G) (J + H) := by rw [add_comm J G, add_comm J H]; exact h.add_right hJ

theorem GameEquiv.add_right {G H J : AffineForm} (hJ : J.IsFiniteForm) (h : GameEquiv G H) :
    GameEquiv (G + J) (H + J) := ⟨h.1.add_right hJ, h.2.add_right hJ⟩

theorem GameEquiv.add_left {G H J : AffineForm} (hJ : J.IsFiniteForm) (h : GameEquiv G H) :
    GameEquiv (J + G) (J + H) := ⟨h.1.add_left hJ, h.2.add_left hJ⟩

theorem GameEquiv.add {G₁ G₂ H₁ H₂ : AffineForm}
    (hG₁ : G₁.IsFiniteForm) (hH₂ : H₂.IsFiniteForm)
    (hG : GameEquiv G₁ G₂) (hH : GameEquiv H₁ H₂) : GameEquiv (G₁ + H₁) (G₂ + H₂) :=
  (hH.add_left hG₁).trans (hG.add_right hH₂)

theorem gameEquiv_add_zeroForm (G : AffineForm) : GameEquiv (G + zeroForm) G := by
  refine gameEquiv_iff_forall_outcome_eq.mpr fun X hX => ?_
  rw [add_assoc_any_left G isFiniteForm_zeroForm hX, add_comm zeroForm X,
    ← add_assoc_any_left G hX isFiniteForm_zeroForm, outcome_add_zeroForm]

theorem gameEquiv_zeroForm_add (G : AffineForm) : GameEquiv (zeroForm + G) G := by
  rw [add_comm]; exact gameEquiv_add_zeroForm G

@[simp] theorem gameGE_conj_iff {G H : AffineForm} : GameGE (conj G) (conj H) ↔ GameGE H G := by
  refine ⟨fun h X hX => ?_, fun h X hX => ?_⟩
  · have hc := h (conj X) (isFiniteForm_conj.mpr hX)
    rw [← conj_add, ← conj_add, outcome_conj, outcome_conj, Outcome.swap_le_swap_iff] at hc
    exact hc
  · have hc := h (conj X) (isFiniteForm_conj.mpr hX)
    have hG : conj G + X = conj (G + conj X) := by rw [conj_add, conj_conj]
    have hH : conj H + X = conj (H + conj X) := by rw [conj_add, conj_conj]
    rw [hG, hH, outcome_conj, outcome_conj, Outcome.swap_le_swap_iff]
    exact hc

@[simp] theorem gameEquiv_conj_iff {G H : AffineForm} :
    GameEquiv (conj G) (conj H) ↔ GameEquiv G H := by simp [GameEquiv, and_comm]

theorem GameEquiv.conj {G H : AffineForm} (h : GameEquiv G H) : GameEquiv (conj G) (conj H) :=
  gameEquiv_conj_iff.mpr h

/-! ### Checks, quiet forms, and Conway forms -/

/-- `G` is a Left-check if $\infty \in G^{\mathcal{L}}$. -/
@[expose] def IsLeftCheck (G : AffineForm) : Prop := posInf ∈ G.leftOptions
/-- `G` is a Right-check if $\overline{\infty} \in G^{\mathcal{R}}$. -/
@[expose] def IsRightCheck (G : AffineForm) : Prop := negInf ∈ G.rightOptions
/-- `G` is a check if it is a Left-check or a Right-check. -/
@[expose] def IsCheck (G : AffineForm) : Prop := G.IsLeftCheck ∨ G.IsRightCheck
/-- `G` is Left-quiet if $G \neq \infty$ and `G` is not a Left-check. -/
@[expose] def IsLeftQuiet (G : AffineForm) : Prop := G ≠ posInf ∧ ¬ G.IsLeftCheck
/-- `G` is Right-quiet if $G \neq \overline{\infty}$ and `G` is not a Right-check. -/
@[expose] def IsRightQuiet (G : AffineForm) : Prop := G ≠ negInf ∧ ¬ G.IsRightCheck
/-- `G` is quiet if it is both Left-quiet and Right-quiet. -/
@[expose] def IsQuiet (G : AffineForm) : Prop := G.IsLeftQuiet ∧ G.IsRightQuiet

theorem isLeftCheck_def (G : AffineForm) : G.IsLeftCheck ↔ posInf ∈ G.leftOptions := Iff.rfl
theorem isRightCheck_def (G : AffineForm) : G.IsRightCheck ↔ negInf ∈ G.rightOptions := Iff.rfl
theorem isCheck_def (G : AffineForm) : G.IsCheck ↔ G.IsLeftCheck ∨ G.IsRightCheck := Iff.rfl
theorem isQuiet_def (G : AffineForm) :
    G.IsQuiet ↔ (G ≠ posInf ∧ ¬ G.IsLeftCheck) ∧ (G ≠ negInf ∧ ¬ G.IsRightCheck) := Iff.rfl

instance (G : AffineForm) : Decidable G.IsLeftCheck :=
  inferInstanceAs (Decidable (posInf ∈ G.leftOptions))
instance (G : AffineForm) : Decidable G.IsRightCheck :=
  inferInstanceAs (Decidable (negInf ∈ G.rightOptions))
instance (G : AffineForm) : Decidable G.IsCheck :=
  inferInstanceAs (Decidable (G.IsLeftCheck ∨ G.IsRightCheck))
instance (G : AffineForm) : Decidable G.IsLeftQuiet :=
  inferInstanceAs (Decidable (G ≠ posInf ∧ ¬ G.IsLeftCheck))
instance (G : AffineForm) : Decidable G.IsRightQuiet :=
  inferInstanceAs (Decidable (G ≠ negInf ∧ ¬ G.IsRightCheck))
instance (G : AffineForm) : Decidable G.IsQuiet :=
  inferInstanceAs (Decidable (G.IsLeftQuiet ∧ G.IsRightQuiet))

@[simp] theorem isLeftCheck_conj_iff {G : AffineForm} :
    (conj G).IsLeftCheck ↔ G.IsRightCheck := by
  simp [IsLeftCheck, IsRightCheck, conj_eq_posInf_iff]
@[simp] theorem isRightCheck_conj_iff {G : AffineForm} :
    (conj G).IsRightCheck ↔ G.IsLeftCheck := by
  simp [IsRightCheck, IsLeftCheck, conj_eq_negInf_iff]
@[simp] theorem isCheck_conj_iff {G : AffineForm} : (conj G).IsCheck ↔ G.IsCheck := by
  simp [IsCheck, or_comm]
@[simp] theorem not_isCheck_posInf : ¬ posInf.IsCheck := by
  simp [IsCheck, IsLeftCheck, IsRightCheck]
@[simp] theorem not_isCheck_negInf : ¬ negInf.IsCheck := by
  simp [IsCheck, IsLeftCheck, IsRightCheck]
@[simp] theorem not_isCheck_zeroForm : ¬ zeroForm.IsCheck := by
  simp [IsCheck, IsLeftCheck, IsRightCheck]
@[simp] theorem isCheck_moonForm : moonForm.IsCheck :=
  .inl (by simp [IsLeftCheck])

/-- `G` is a Conway form ($G \in \mathbb{Np}^{\mathrm{C}}$) if $G$ is finite and has no checks
among its followers. -/
def IsConwayForm (G : AffineForm) : Prop :=
  G.IsFiniteForm ∧ ∀ F, Follower F G → ¬ F.IsCheck

theorem isConwayForm_def (G : AffineForm) :
    G.IsConwayForm ↔ G.IsFiniteForm ∧ ∀ F, Follower F G → ¬ F.IsCheck := Iff.rfl

instance (G : AffineForm) : Decidable G.IsConwayForm :=
  decidable_of_iff (G.IsFiniteForm ∧ ∀ F ∈ G.followersFinset, ¬ F.IsCheck) <| by
    simp [IsConwayForm]

/-- `G` is a Conway game if it is game-equivalent to a Conway form. -/
def IsConwayGame (G : AffineForm) : Prop := ∃ G', G'.IsConwayForm ∧ GameEquiv G G'
theorem isConwayGame_def (G : AffineForm) :
    G.IsConwayGame ↔ ∃ G', G'.IsConwayForm ∧ GameEquiv G G' := Iff.rfl
theorem IsConwayForm.isConwayGame {G : AffineForm} (h : G.IsConwayForm) : G.IsConwayGame :=
  ⟨G, h, .refl G⟩
theorem IsConwayForm.isQuiet {G : AffineForm} (h : G.IsConwayForm) : G.IsQuiet :=
  ⟨⟨((isFiniteForm_def G).mp h.1).1, fun hc => h.2 G Relation.ReflTransGen.refl (.inl hc)⟩,
   ⟨((isFiniteForm_def G).mp h.1).2, fun hc => h.2 G Relation.ReflTransGen.refl (.inr hc)⟩⟩

theorem IsConwayForm.of_mem_leftOptions {G x : AffineForm}
    (hG : G.IsConwayForm) (hx : x ∈ G.leftOptions) (hx_ne : x ≠ negInf) : x.IsConwayForm :=
  ⟨(isFiniteForm_def x).mpr
      ⟨fun h => by subst h; exact hG.2 G Relation.ReflTransGen.refl (.inl hx), hx_ne⟩,
   fun F hF => hG.2 F (hF.tail (Or.inl hx))⟩

theorem IsConwayForm.of_mem_rightOptions {G y : AffineForm}
    (hG : G.IsConwayForm) (hy : y ∈ G.rightOptions) (hy_ne : y ≠ posInf) : y.IsConwayForm :=
  ⟨(isFiniteForm_def y).mpr
      ⟨hy_ne, fun h => by subst h; exact hG.2 G Relation.ReflTransGen.refl (.inr hy)⟩,
   fun F hF => hG.2 F (hF.tail (Or.inr hy))⟩

@[simp] theorem isConwayForm_conj_iff {G : AffineForm} :
    (conj G).IsConwayForm ↔ G.IsConwayForm := by
  refine ⟨fun h => ⟨isFiniteForm_conj.mp h.1, fun F hF hc => ?_⟩,
          fun h => ⟨isFiniteForm_conj.mpr h.1, fun F hF hc => ?_⟩⟩
  · exact h.2 (conj F) (follower_conj_iff.mpr hF) (isCheck_conj_iff.mpr hc)
  · exact h.2 (conj F) (by simpa using follower_conj_iff.mpr hF) (isCheck_conj_iff.mpr hc)

theorem isConwayForm_zeroForm : zeroForm.IsConwayForm := by
  refine ⟨isFiniteForm_zeroForm, fun F hF => ?_⟩
  rw [follower_zeroForm_iff] at hF
  rcases hF with rfl | rfl | rfl
  · exact not_isCheck_zeroForm
  · exact not_isCheck_negInf
  · exact not_isCheck_posInf

theorem isConwayForm_starForm : starForm.IsConwayForm := by
  refine ⟨isFiniteForm_starForm, fun F hF => ?_⟩
  rw [follower_starForm_iff] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · simp only [IsCheck, IsLeftCheck, IsRightCheck, leftOptions_starForm, rightOptions_starForm,
      Finset.mem_singleton]
    rintro (h | h) <;>
      [exact ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).1 h.symm;
       exact ((isFiniteForm_def zeroForm).mp isFiniteForm_zeroForm).2 h.symm]
  · exact not_isCheck_zeroForm
  · exact not_isCheck_negInf
  · exact not_isCheck_posInf

/-! ### Fundamental Theorem of Affine Normal Play and Order-Outcome Bijection -/

private theorem ftnp_wins {G : AffineForm} (hG : G.IsFiniteForm)
    (hls : G.leftWinsSecond = true) (X : AffineForm) (hX : X.IsFiniteForm) :
    (X.leftWinsFirst = true → (G + X).leftWinsFirst = true) ∧
    (X.leftWinsSecond = true → (G + X).leftWinsSecond = true) := by
  have hGX := hG.add hX; constructor
  · intro hXf
    obtain ⟨xL, hxL, hxLs⟩ := (leftWinsFirst_eq_true_iff_of_isFiniteForm hX).mp hXf
    refine (leftWinsFirst_eq_true_iff_of_isFiniteForm hGX).mpr ⟨G + xL, ?_, ?_⟩
    · rw [leftOptions_add_of_isFiniteForm hG hX]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxL)
    · by_cases h₁ : xL = posInf
      · subst h₁; rw [add_posInf ((isFiniteForm_def G).mp hG).2]; simp
      · by_cases h₂ : xL = negInf
        · subst h₂; simp at hxLs
        · have : G.rank + xL.rank < G.rank + X.rank :=
            Nat.add_lt_add_left (rank_lt_of_mem_leftOptions hxL) G.rank
          exact (ftnp_wins hG hls xL ((isFiniteForm_def xL).mpr ⟨h₁, h₂⟩)).2 hxLs
  · intro hXs
    refine (leftWinsSecond_eq_true_iff_of_isFiniteForm hGX).mpr fun w hw => ?_
    rw [rightOptions_add_of_isFiniteForm hG hX] at hw
    simp only [Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ⟨gR, hgR, rfl⟩ | ⟨xR, hxR, rfl⟩
    · have hgRf := (leftWinsSecond_eq_true_iff_of_isFiniteForm hG).mp hls gR hgR
      by_cases h₁ : gR = posInf
      · subst h₁; rw [posInf_add ((isFiniteForm_def X).mp hX).2]; simp
      · by_cases h₂ : gR = negInf
        · subst h₂; simp at hgRf
        · have hgRf_fin : gR.IsFiniteForm := (isFiniteForm_def gR).mpr ⟨h₁, h₂⟩
          obtain ⟨gRL, hgRL, hgRLs⟩ :=
            (leftWinsFirst_eq_true_iff_of_isFiniteForm hgRf_fin).mp hgRf
          refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hgRf_fin.add hX)).mpr
            ⟨gRL + X, ?_, ?_⟩
          · rw [leftOptions_add_of_isFiniteForm hgRf_fin hX]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgRL)
          · by_cases h₃ : gRL = posInf
            · subst h₃; rw [posInf_add ((isFiniteForm_def X).mp hX).2]; simp
            · by_cases h₄ : gRL = negInf
              · subst h₄; simp at hgRLs
              · have := rank_lt_of_mem_leftOptions hgRL; have := rank_lt_of_mem_rightOptions hgR
                have : gRL.rank + X.rank < G.rank + X.rank := by omega
                exact (ftnp_wins ((isFiniteForm_def gRL).mpr ⟨h₃, h₄⟩) hgRLs X hX).2 hXs
    · have hxRf := (leftWinsSecond_eq_true_iff_of_isFiniteForm hX).mp hXs xR hxR
      by_cases h₁ : xR = posInf
      · subst h₁; rw [add_posInf ((isFiniteForm_def G).mp hG).2]; simp
      · by_cases h₂ : xR = negInf
        · subst h₂; simp at hxRf
        · have : G.rank + xR.rank < G.rank + X.rank :=
            Nat.add_lt_add_left (rank_lt_of_mem_rightOptions hxR) G.rank
          exact (ftnp_wins hG hls xR ((isFiniteForm_def xR).mpr ⟨h₁, h₂⟩)).1 hxRf
termination_by G.rank + X.rank

/-- Fundamental Theorem of Affine Normal Play: $G \succcurlyeq 0$ iff
$o(G) \in \{\mathscr{L}, \mathscr{P}\}$. -/
theorem gameGE_zeroForm_iff {G : AffineForm} :
    GameGE G zeroForm ↔ G.outcome = .left ∨ G.outcome = .previous := by
  rw [← Outcome.previous_le_iff]
  refine ⟨fun h => outcome_zeroForm ▸ h.outcome_le, fun h => ?_⟩
  by_cases hp : G = posInf
  · exact hp ▸ posInf_gameGE zeroForm
  · have hls : G.leftWinsSecond = true := by
      have := Outcome.previous_le_iff_leftWinsSecond.mp h; simpa using this
    have hn : G ≠ negInf := fun hneg => by subst hneg; simp at hls
    intro X hX; rw [outcome_zeroForm_add, outcome_le_outcome_iff]
    exact ftnp_wins ((isFiniteForm_def G).mpr ⟨hp, hn⟩) hls X hX

/-- Dual Fundamental Theorem of Affine Normal Play: $0 \succcurlyeq G$ iff
$o(G) \in \{\mathscr{R}, \mathscr{P}\}$. -/
theorem zeroForm_gameGE_iff {G : AffineForm} :
    GameGE zeroForm G ↔ G.outcome = .right ∨ G.outcome = .previous := by
  rw [← gameGE_conj_iff, conj_zeroForm, gameGE_zeroForm_iff, outcome_conj]
  cases G.outcome <;> decide

/-- Order-Outcome Bijection (positive case): $G \succ 0$ iff $o(G) = \mathscr{L}$. -/
theorem gameGT_zeroForm_iff {G : AffineForm} : GameGT G zeroForm ↔ G.outcome = .left := by
  rw [GameGT, gameGE_zeroForm_iff, zeroForm_gameGE_iff]; cases G.outcome <;> decide

/-- Order-Outcome Bijection (zero case): $G = 0$ iff $o(G) = \mathscr{P}$. -/
theorem gameEquiv_zeroForm_iff {G : AffineForm} : GameEquiv G zeroForm ↔ G.outcome = .previous := by
  rw [GameEquiv, gameGE_zeroForm_iff, zeroForm_gameGE_iff]; cases G.outcome <;> decide

/-- Order-Outcome Bijection (fuzzy case): $G \parallel 0$ iff $o(G) = \mathscr{N}$. -/
theorem gameFuzzy_zeroForm_iff {G : AffineForm} : GameFuzzy G zeroForm ↔ G.outcome = .next := by
  rw [GameFuzzy, gameGE_zeroForm_iff, zeroForm_gameGE_iff]; cases G.outcome <;> decide

/-- Order-Outcome Bijection (negative case): $0 \succ G$ iff $o(G) = \mathscr{R}$. -/
theorem zeroForm_gameGT_iff {G : AffineForm} : GameGT zeroForm G ↔ G.outcome = .right := by
  rw [GameGT, zeroForm_gameGE_iff, gameGE_zeroForm_iff]; cases G.outcome <;> decide

/-! ### Invertibility, Conway game inverses, and game comparison -/

/-- A form $G \in \mathbb{Np}^\infty$ is invertible if $G$ is finite and admits a finite additive
inverse $H$ with $G + H = 0$ modulo game equivalence. -/
def IsInvertible (G : AffineForm) : Prop :=
  G.IsFiniteForm ∧ ∃ H, H.IsFiniteForm ∧ GameEquiv (G + H) zeroForm

theorem isInvertible_def (G : AffineForm) :
    G.IsInvertible ↔ G.IsFiniteForm ∧ ∃ H, H.IsFiniteForm ∧ GameEquiv (G + H) zeroForm := Iff.rfl

@[simp] theorem not_isInvertible_posInf : ¬ posInf.IsInvertible := fun h =>
  not_isFiniteForm_posInf h.1
@[simp] theorem not_isInvertible_negInf : ¬ negInf.IsInvertible := fun h =>
  not_isFiniteForm_negInf h.1

theorem not_gameEquiv_add_zeroForm_of_posInf {X : AffineForm} (h : Addable posInf X) :
    ¬ GameEquiv (posInf + X) zeroForm := by
  rw [posInf_add (addable_posInf_left_iff.mp h), gameEquiv_zeroForm_iff, outcome_posInf]
  decide

theorem not_gameEquiv_add_zeroForm_of_negInf {X : AffineForm} (h : Addable negInf X) :
    ¬ GameEquiv (negInf + X) zeroForm := by
  rw [negInf_add (addable_negInf_left_iff.mp h), gameEquiv_zeroForm_iff, outcome_negInf]
  decide

/-- Explicit non-invertible finite form $G = \{\infty \mid 0\}$, witnessing that finite affine
games modulo equivalence form a commutative monoid rather than a group. -/
theorem not_isInvertible_mkPair_posInf_zeroForm : ¬ (mkPair posInf zeroForm).IsInvertible := by
  rintro ⟨_, X, hX, heq⟩
  have hG := isFiniteForm_mkPair posInf zeroForm
  have hlf : (mkPair posInf zeroForm + X).leftWinsFirst = true := by
    refine (leftWinsFirst_eq_true_iff_of_isFiniteForm (hG.add hX)).mpr ⟨posInf + X, ?_, ?_⟩
    · rw [leftOptions_add_of_isFiniteForm hG hX, leftOptions_mkPair]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
    · rw [posInf_add ((isFiniteForm_def X).mp hX).2]; simp
  have hout := (outcome_eq_iff.mp (gameEquiv_zeroForm_iff.mp heq)).1
  rw [hlf, Outcome.leftWinsFirst_previous] at hout; cases hout

/-- Every Conway form $G \in \mathbb{Np}^{\mathrm{C}}$ satisfies $G + \overline{G} = 0$. -/
theorem IsConwayForm.add_conj_gameEquiv_zero {G : AffineForm} (hG : G.IsConwayForm) :
    GameEquiv (G + conj G) zeroForm := by
  rw [gameEquiv_zeroForm_iff, outcome_eq_iff]
  simp only [Outcome.leftWinsFirst_previous, Outcome.leftWinsSecond_previous]
  have hcG := isFiniteForm_conj.mpr hG.1; have hsum := hG.1.add hcG
  have hhlf : (G + conj G).leftWinsFirst = false := by
    refine (leftWinsFirst_eq_false_iff_of_isFiniteForm hsum).mpr fun z hz => ?_
    rw [leftOptions_add_of_isFiniteForm hG.1 hcG, leftOptions_conj] at hz
    simp only [Finset.mem_union, Finset.mem_image] at hz
    rcases hz with ⟨gL, hgL, rfl⟩ | ⟨_, ⟨gR, hgR, rfl⟩, rfl⟩
    · by_cases hneg : gL = negInf
      · subst hneg; rw [negInf_add ((isFiniteForm_def _).mp hcG).1]; simp
      · have hcf := hG.of_mem_leftOptions hgL hneg
        refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hcf.1.add hcG)).mpr
          ⟨gL + conj gL, ?_, ?_⟩
        · rw [rightOptions_add_of_isFiniteForm hcf.1 hcG, rightOptions_conj]
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hgL))
        · have : gL.rank < G.rank := rank_lt_of_mem_leftOptions hgL
          simpa using (outcome_eq_iff.mp (gameEquiv_zeroForm_iff.mp hcf.add_conj_gameEquiv_zero)).1
    · by_cases hpos : gR = posInf
      · subst hpos; rw [conj_posInf, add_negInf ((isFiniteForm_def G).mp hG.1).1]; simp
      · have hcf := hG.of_mem_rightOptions hgR hpos
        have hcgR := isFiniteForm_conj.mpr hcf.1
        refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hG.1.add hcgR)).mpr
          ⟨gR + conj gR, ?_, ?_⟩
        · rw [rightOptions_add_of_isFiniteForm hG.1 hcgR]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgR)
        · have : gR.rank < G.rank := rank_lt_of_mem_rightOptions hgR
          simpa using (outcome_eq_iff.mp (gameEquiv_zeroForm_iff.mp hcf.add_conj_gameEquiv_zero)).1
  refine ⟨hhlf, ?_⟩
  have hconj_eq : conj (G + conj G) = G + conj G := by rw [conj_add, conj_conj, add_comm]
  have hls := leftWinsSecond_conj (G + conj G); rw [hconj_eq, hhlf] at hls; simpa using hls
termination_by G.rank

theorem GameEquiv.isFiniteForm_of_isConwayForm {G G' : AffineForm}
    (hG' : G'.IsConwayForm) (heq : GameEquiv G G') : G.IsFiniteForm := by
  refine (isFiniteForm_def G).mpr ⟨?_, ?_⟩ <;> rintro rfl
  · have hsum := (heq.add_right (isFiniteForm_conj.mpr hG'.1)).trans hG'.add_conj_gameEquiv_zero
    rw [posInf_add ((isFiniteForm_def _).mp (isFiniteForm_conj.mpr hG'.1)).2,
      gameEquiv_zeroForm_iff, outcome_posInf] at hsum
    cases hsum
  · have hsum := (heq.add_right (isFiniteForm_conj.mpr hG'.1)).trans hG'.add_conj_gameEquiv_zero
    rw [negInf_add ((isFiniteForm_def _).mp (isFiniteForm_conj.mpr hG'.1)).1,
      gameEquiv_zeroForm_iff, outcome_negInf] at hsum
    cases hsum

/-- Every Conway game $G \in \mathbb{Np}^\infty$ satisfies $G + \overline{G} = 0$. -/
theorem IsConwayGame.add_conj_gameEquiv_zero {G : AffineForm} (hG : G.IsConwayGame) :
    GameEquiv (G + conj G) zeroForm := by
  obtain ⟨G', hG', heq⟩ := hG
  have hGf := heq.isFiniteForm_of_isConwayForm hG'
  exact (heq.add hGf (isFiniteForm_conj.mpr hG'.1) heq.conj).trans hG'.add_conj_gameEquiv_zero

/-- Every Conway game $G \in \mathbb{Np}^\infty$ is invertible with additive inverse
$\overline{G}$. -/
theorem IsConwayGame.isInvertible {G : AffineForm} (hG : G.IsConwayGame) : G.IsInvertible := by
  obtain ⟨G', hG', heq⟩ := hG
  have hGf := heq.isFiniteForm_of_isConwayForm hG'
  exact ⟨hGf, conj G, isFiniteForm_conj.mpr hGf,
    IsConwayGame.add_conj_gameEquiv_zero ⟨G', hG', heq⟩⟩

/-- Invertible cancellation for the game preorder: if $J$ is invertible, then
$G \succcurlyeq H \iff G + J \succcurlyeq H + J$. -/
theorem gameGE_add_iff_of_isInvertible {G H J : AffineForm} (hJ : J.IsInvertible) :
    GameGE G H ↔ GameGE (G + J) (H + J) := by
  obtain ⟨hJf, K, hKf, hJK⟩ := hJ
  refine ⟨fun h => h.add_right hJf, fun h X hX => ?_⟩
  have hstep := h (K + X) (hKf.add hX)
  rw [add_assoc_any_left G hJf (hKf.add hX), ← add_assoc hJf hKf hX,
      add_assoc_any_left H hJf (hKf.add hX), ← add_assoc hJf hKf hX] at hstep
  have hzero : ∀ A : AffineForm, (A + (J + K + X)).outcome = (A + X).outcome := fun A => by
    by_cases h₁ : A = posInf
    · subst h₁
      rw [posInf_add ((isFiniteForm_def _).mp ((hJf.add hKf).add hX)).2,
        posInf_add ((isFiniteForm_def X).mp hX).2]
    · by_cases h₂ : A = negInf
      · subst h₂
        rw [negInf_add ((isFiniteForm_def _).mp ((hJf.add hKf).add hX)).1,
          negInf_add ((isFiniteForm_def X).mp hX).1]
      · have hAf : A.IsFiniteForm := (isFiniteForm_def A).mpr ⟨h₁, h₂⟩
        calc
          (A + (J + K + X)).outcome = (J + K + (A + X)).outcome := by
            rw [← add_assoc hAf (hJf.add hKf) hX, add_comm A (J + K),
                add_assoc (hJf.add hKf) hAf hX]
          _ = (zeroForm + (A + X)).outcome :=
            gameEquiv_iff_forall_outcome_eq.mp hJK (A + X) (hAf.add hX)
          _ = (A + X).outcome := outcome_zeroForm_add _
  rwa [hzero G, hzero H] at hstep

/-- Uniqueness of additive inverses up to game equivalence. -/
theorem inverse_unique_of_add_gameEquiv_zero {G K₁ K₂ : AffineForm}
    (hG : G.IsFiniteForm) (hK₁ : K₁.IsFiniteForm) (_hK₂ : K₂.IsFiniteForm)
    (h₁ : GameEquiv (G + K₁) zeroForm) (h₂ : GameEquiv (G + K₂) zeroForm) :
    GameEquiv K₁ K₂ := by
  have hinv : G.IsInvertible := ⟨hG, K₁, hK₁, h₁⟩
  have heq : GameEquiv (K₁ + G) (K₂ + G) := by
    rw [add_comm K₁ G, add_comm K₂ G]; exact h₁.trans h₂.symm
  exact ⟨(gameGE_add_iff_of_isInvertible hinv).mpr heq.1,
         (gameGE_add_iff_of_isInvertible hinv).mpr heq.2⟩

/-- Comparison with an invertible game $H$ (with finite inverse $K$, $H + K = 0$):
$G \succcurlyeq H \iff o(G + K) \in \{\mathscr{L}, \mathscr{P}\}$. -/
theorem gameGE_iff_of_add_gameEquiv_zero {G H K : AffineForm}
    (hH : H.IsFiniteForm) (hK : K.IsFiniteForm) (hHK : GameEquiv (H + K) zeroForm) :
    GameGE G H ↔ (G + K).outcome = .left ∨ (G + K).outcome = .previous := by
  have hinv : K.IsInvertible := ⟨hK, H, hH, by rwa [add_comm]⟩
  rw [gameGE_add_iff_of_isInvertible hinv, GameGE.congr (.refl _) hHK, gameGE_zeroForm_iff]

/-- Equality comparison with an invertible game $H$ (with finite inverse $K$, $H + K = 0$):
$G = H \iff o(G + K) = \mathscr{P}$. -/
theorem gameEquiv_iff_of_add_gameEquiv_zero {G H K : AffineForm}
    (hH : H.IsFiniteForm) (hK : K.IsFiniteForm) (hHK : GameEquiv (H + K) zeroForm) :
    GameEquiv G H ↔ (G + K).outcome = .previous := by
  have hinv : K.IsInvertible := ⟨hK, H, hH, by rwa [add_comm]⟩
  rw [GameEquiv, gameGE_add_iff_of_isInvertible (G := G) (H := H) hinv,
      gameGE_add_iff_of_isInvertible (G := H) (H := G) hinv,
      GameGE.congr (.refl _) hHK, GameGE.congr hHK (.refl _), ← gameEquiv_def,
      gameEquiv_zeroForm_iff]

/-- Comparison with a Conway game $H$: $G \succcurlyeq H \iff
o(G + \overline{H}) \in \{\mathscr{L}, \mathscr{P}\}$. -/
theorem IsConwayGame.gameGE_iff_outcome_add_conj {G H : AffineForm} (hH : H.IsConwayGame) :
    GameGE G H ↔ (G + conj H).outcome = .left ∨ (G + conj H).outcome = .previous := by
  obtain ⟨H', hH', heq⟩ := hH
  have hHf := heq.isFiniteForm_of_isConwayForm hH'
  exact gameGE_iff_of_add_gameEquiv_zero hHf (isFiniteForm_conj.mpr hHf)
    (IsConwayGame.add_conj_gameEquiv_zero ⟨H', hH', heq⟩)

/-- Equality with a Conway game $H$: $G = H \iff o(G + \overline{H}) = \mathscr{P}$. -/
theorem IsConwayGame.gameEquiv_iff_outcome_add_conj {G H : AffineForm} (hH : H.IsConwayGame) :
    GameEquiv G H ↔ (G + conj H).outcome = .previous := by
  obtain ⟨H', hH', heq⟩ := hH
  have hHf := heq.isFiniteForm_of_isConwayForm hH'
  exact gameEquiv_iff_of_add_gameEquiv_zero hHf (isFiniteForm_conj.mpr hHf)
    (IsConwayGame.add_conj_gameEquiv_zero ⟨H', hH', heq⟩)

/-- The form $G' = \{\{\infty \mid *\} \mid \{* \mid \overline{\infty}\}\}$ contains check
followers (so it is not a Conway form), yet is game-equivalent to $* = \{0 \mid 0\}$ and is
therefore a Conway game. -/
def checkStarForm : AffineForm :=
  mkPair (mkPair posInf starForm) (mkPair starForm negInf)

theorem not_isConwayForm_checkStarForm : ¬ checkStarForm.IsConwayForm := fun h =>
  h.2 (mkPair posInf starForm)
    (Relation.ReflTransGen.single (Or.inl (by simp [checkStarForm])))
    (.inl (by simp [IsLeftCheck]))

theorem gameEquiv_checkStarForm_starForm : GameEquiv checkStarForm starForm := by
  rw [IsConwayGame.gameEquiv_iff_outcome_add_conj isConwayForm_starForm.isConwayGame,
      conj_starForm, outcome_eq_iff]
  simp only [Outcome.leftWinsFirst_previous, Outcome.leftWinsSecond_previous]
  have hC : checkStarForm.IsFiniteForm := isFiniteForm_mkPair _ _
  have hS : starForm.IsFiniteForm := isFiniteForm_starForm
  have hL_CS : (mkPair posInf starForm + starForm).leftWinsSecond = false := by
    refine (leftWinsSecond_eq_false_iff_of_isFiniteForm ((isFiniteForm_mkPair _ _).add hS)).mpr
      ⟨starForm + starForm, ?_, ?_⟩
    · rw [rightOptions_add_of_isFiniteForm (isFiniteForm_mkPair _ _) hS, rightOptions_mkPair]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
    · have hp := isConwayForm_starForm.add_conj_gameEquiv_zero
      rw [conj_starForm, gameEquiv_zeroForm_iff, outcome_eq_iff] at hp; simpa using hp.1
  have hhlf : (checkStarForm + starForm).leftWinsFirst = false := by
    refine (leftWinsFirst_eq_false_iff_of_isFiniteForm (hC.add hS)).mpr fun z hz => ?_
    rw [leftOptions_add_of_isFiniteForm hC hS, checkStarForm, leftOptions_mkPair,
        leftOptions_starForm] at hz
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hz
    rcases hz with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact hL_CS
    · refine (leftWinsSecond_eq_false_iff_of_isFiniteForm (hC.add isFiniteForm_zeroForm)).mpr
        ⟨mkPair starForm negInf + zeroForm, ?_, ?_⟩
      · rw [rightOptions_add_of_isFiniteForm hC isFiniteForm_zeroForm, checkStarForm,
            rightOptions_mkPair]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
      · rw [leftWinsFirst_add_zeroForm]
        refine (leftWinsFirst_eq_false_iff_of_isFiniteForm (isFiniteForm_mkPair _ _)).mpr
          fun w hw => ?_
        rw [leftOptions_mkPair, Finset.mem_singleton] at hw; subst hw; simp
  refine ⟨hhlf, ?_⟩
  have hconj : conj (checkStarForm + starForm) = checkStarForm + starForm := by
    rw [conj_add, conj_starForm]; simp [checkStarForm]
  have hls := leftWinsSecond_conj (checkStarForm + starForm)
  rw [hconj, hhlf] at hls; simpa using hls

theorem isConwayGame_checkStarForm : checkStarForm.IsConwayGame :=
  ⟨starForm, isConwayForm_starForm, gameEquiv_checkStarForm_starForm⟩

end AffineForm

/-! ### Partially ordered commutative monoid of finite affine games (`FiniteAffineGame`) -/

/-- Setoid of game equivalence on finite affine literal forms
$\mathbb{Np}^\infty \setminus \{\infty, \overline{\infty}\}$. -/
@[expose] def finiteAffineFormSetoid : Setoid { G : AffineForm // G.IsFiniteForm } where
  r a b := AffineForm.GameEquiv a.1 b.1
  iseqv :=
    ⟨fun a => .refl a.1, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Equivalence classes of finite affine games modulo `AffineForm.GameEquiv`, forming a
partially ordered commutative monoid under disjunctive sum. -/
abbrev FiniteAffineGame : Type := Quotient finiteAffineFormSetoid

namespace FiniteAffineGame

/-- Quotient class of a finite affine literal form. -/
@[expose] def ofForm (G : AffineForm) (hG : G.IsFiniteForm) : FiniteAffineGame :=
  Quotient.mk finiteAffineFormSetoid ⟨G, hG⟩

instance : Zero FiniteAffineGame := ⟨ofForm AffineForm.zeroForm AffineForm.isFiniteForm_zeroForm⟩

instance : Add FiniteAffineGame where
  add := Quotient.map₂ (fun a b => ⟨a.1 + b.1, a.2.add b.2⟩)
    (fun a₁ _ ha _ b₂ hb => ha.add a₁.2 b₂.2 hb)

instance : PartialOrder FiniteAffineGame where
  le := Quotient.lift₂
    (fun (a b : { G : AffineForm // G.IsFiniteForm }) => AffineForm.GameGE b.1 a.1)
    (fun _ _ _ _ ha hb => propext (AffineForm.GameGE.congr hb ha))
  le_refl x := Quotient.inductionOn x fun a => AffineForm.GameGE.refl a.1
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ =>
    AffineForm.GameGE.trans h₂ h₁
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ => Quotient.sound ⟨h₂, h₁⟩

instance : AddCommMonoid FiniteAffineGame where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c =>
    Quotient.sound (show AffineForm.GameEquiv ((a.1 + b.1) + c.1) (a.1 + (b.1 + c.1)) by
      rw [AffineForm.add_assoc a.2 b.2 c.2])
  zero_add x := Quotient.inductionOn x fun a =>
    Quotient.sound (AffineForm.gameEquiv_zeroForm_add a.1)
  add_zero x := Quotient.inductionOn x fun a =>
    Quotient.sound (AffineForm.gameEquiv_add_zeroForm a.1)
  add_comm x y := Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (show AffineForm.GameEquiv (a.1 + b.1) (b.1 + a.1) by
      rw [AffineForm.add_comm])
  nsmul := nsmulRec

instance : IsOrderedAddMonoid FiniteAffineGame where
  add_le_add_left x y hle z :=
    Quotient.inductionOn₃ x y z (fun _ _ c (h : AffineForm.GameGE _ _) =>
      AffineForm.GameGE.add_right c.2 h) hle

@[simp] theorem ofForm_eq_ofForm {G H : AffineForm}
    {hG : G.IsFiniteForm} {hH : H.IsFiniteForm} :
    ofForm G hG = ofForm H hH ↔ AffineForm.GameEquiv G H := Quotient.eq

@[simp] theorem ofForm_le_ofForm {G H : AffineForm}
    {hG : G.IsFiniteForm} {hH : H.IsFiniteForm} :
    ofForm G hG ≤ ofForm H hH ↔ AffineForm.GameGE H G := Iff.rfl

@[simp] theorem ofForm_add (G H : AffineForm) (hG : G.IsFiniteForm) (hH : H.IsFiniteForm) :
    ofForm G hG + ofForm H hH = ofForm (G + H) (hG.add hH) := Quotient.map₂_mk _ _ _ _

end FiniteAffineGame

end Papers.arxiv_2101_11699
