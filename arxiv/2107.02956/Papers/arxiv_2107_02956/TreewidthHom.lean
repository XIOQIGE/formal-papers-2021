module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02956.TreewidthFtree
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Treewidth Homomorphism Indistinguishability (`le:homTreewidth` and Claim 10)

Completes the reverse direction `(2) → (1)` of Claim 10 (`main.tex:1125-1152`) and deduces
Claim 10 (`homCount_treewidth_iff_star_ftree`) and Lemma `le:homTreewidth`
(`wlEquiv_iff_homCount_treewidth`, `main.tex:358-365`): when `1 ≤ k` and every relation in `σ` has
arity at most `k`, two finite `σ`-structures `A` and `B` satisfy `WLEquiv k A B` if and only if
they have identical homomorphism counts from every finite `σ`-structure of treewidth `< k`.

## Main results

* `homCount_treewidth_iff_star_ftree`: Claim 10 (`main.tex:1074-1080`).
* `wlEquiv_iff_homCount_treewidth`: Lemma `le:homTreewidth` (`main.tex:358-365`).
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Deterministic enumerations of nonempty bags of size `≤ k` -/

private def cardFin {γ : Type*} {k : ℕ} (S : Finset γ) (hpos : 0 < S.card) (hle : S.card ≤ k) :
    Fin k :=
  ⟨S.card - 1, by omega⟩

private lemma cardFin_val_add_one {γ : Type*} {k : ℕ} (S : Finset γ)
    (hpos : 0 < S.card) (hle : S.card ≤ k) :
    (cardFin S hpos hle).val + 1 = S.card := by
  dsimp [cardFin]; omega

private noncomputable def enumSet {γ : Type*} {k : ℕ} (S : Finset γ)
    (hpos : 0 < S.card) (hle : S.card ≤ k) :
    Fin ((cardFin S hpos hle).val + 1) → γ :=
  fun i ↦ (S.equivFin.symm (Fin.cast (cardFin_val_add_one S hpos hle) i)).1

private lemma enumSet_mem {γ : Type*} {k : ℕ} (S : Finset γ)
    (hpos : 0 < S.card) (hle : S.card ≤ k) (i : Fin ((cardFin S hpos hle).val + 1)) :
    enumSet S hpos hle i ∈ S :=
  (S.equivFin.symm _).2

private noncomputable def posInSet {γ : Type*} {k : ℕ} (S : Finset γ)
    (hpos : 0 < S.card) (hle : S.card ≤ k) (q : γ) (hq : q ∈ S) :
    Fin ((cardFin S hpos hle).val + 1) :=
  Fin.cast (cardFin_val_add_one S hpos hle).symm (S.equivFin ⟨q, hq⟩)

private lemma enumSet_posInSet {γ : Type*} {k : ℕ} (S : Finset γ)
    (hpos : 0 < S.card) (hle : S.card ≤ k) (q : γ) (hq : q ∈ S) :
    enumSet S hpos hle (posInSet S hpos hle q hq) = q := by
  dsimp only [enumSet, posInSet]
  rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]

private lemma posInSet_enumSet {γ : Type*} {k : ℕ} (S : Finset γ)
    (hpos : 0 < S.card) (hle : S.card ≤ k) (i : Fin ((cardFin S hpos hle).val + 1)) :
    posInSet S hpos hle (enumSet S hpos hle i) (enumSet_mem S hpos hle i) = i := by
  dsimp only [enumSet, posInSet]
  have h : (⟨(S.equivFin.symm (Fin.cast (cardFin_val_add_one S hpos hle) i)).1,
      (S.equivFin.symm (Fin.cast (cardFin_val_add_one S hpos hle) i)).2⟩ : S) =
      S.equivFin.symm (Fin.cast (cardFin_val_add_one S hpos hle) i) := rfl
  rw [h, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]

private noncomputable def subSetIdx {γ : Type*} {k : ℕ} {S₁ S₂ : Finset γ}
    (hpos₁ : 0 < S₁.card) (hle₁ : S₁.card ≤ k)
    (hpos₂ : 0 < S₂.card) (hle₂ : S₂.card ≤ k) (hsub : S₂ ⊆ S₁) :
    Fin ((cardFin S₂ hpos₂ hle₂).val + 1) → Fin ((cardFin S₁ hpos₁ hle₁).val + 1) :=
  fun r ↦ posInSet S₁ hpos₁ hle₁ (enumSet S₂ hpos₂ hle₂ r) (hsub (enumSet_mem S₂ hpos₂ hle₂ r))

private lemma enumSet_comp_subSetIdx {γ : Type*} {k : ℕ} {S₁ S₂ : Finset γ}
    (hpos₁ : 0 < S₁.card) (hle₁ : S₁.card ≤ k)
    (hpos₂ : 0 < S₂.card) (hle₂ : S₂.card ≤ k) (hsub : S₂ ⊆ S₁) :
    enumSet S₁ hpos₁ hle₁ ∘ subSetIdx hpos₁ hle₁ hpos₂ hle₂ hsub = enumSet S₂ hpos₂ hle₂ :=
  funext fun _ ↦ enumSet_posInSet S₁ hpos₁ hle₁ _ _

/-! ### Construction of `T` from a nonempty-bag, nonempty-intersection tree decomposition -/

/-- Bundles a finite structure `Q` together with a tree decomposition whose bags are nonempty of
size `≤ k` and whose adjacent bags intersect nontrivially. -/
private structure NiceTD (σ : RelSig.{u}) (k : ℕ) (γ V : Type*)
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V] where
  Q : RelStruct σ γ
  G : SimpleGraph V
  bag : V → Finset γ
  htd : IsTreeDecomposition Q G (fun v ↦ (bag v : Set γ))
  hpos : ∀ v : V, 0 < (bag v).card
  hle : ∀ v : V, (bag v).card ≤ k
  hedge : ∀ {u v : V}, G.Adj u v → (bag u ∩ bag v).Nonempty

private abbrev NiceTD.Vert {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) :=
  ((V ⊕ D.G.edgeSet) ⊕ Constraint D.Q) ⊕ Constraint D.Q

private def NiceTD.edgeBag {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (e : D.G.edgeSet) : Finset γ :=
  Sym2.lift ⟨fun u v ↦ D.bag u ∩ D.bag v, fun u v ↦ Finset.inter_comm (D.bag u) (D.bag v)⟩ e.1

private lemma NiceTD.edgeBag_pos {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (e : D.G.edgeSet) : 0 < (D.edgeBag e).card := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v => exact Finset.card_pos.2 (D.hedge he₀)

private lemma NiceTD.edgeBag_sub {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (e : D.G.edgeSet) (v : V) (hv : v ∈ e.1) : D.edgeBag e ⊆ D.bag v := by
  rcases e with ⟨e₀, _⟩
  induction e₀ using Sym2.ind with
  | _ u w =>
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right

private lemma NiceTD.edgeBag_le {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (e : D.G.edgeSet) : (D.edgeBag e).card ≤ k := by
  rcases e with ⟨e₀, _⟩
  induction e₀ using Sym2.ind with
  | _ u v => exact (Finset.card_le_card Finset.inter_subset_left).trans (D.hle u)

private noncomputable def NiceTD.vc {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (c : Constraint D.Q) : V :=
  (D.htd.cover_constraint c).choose

private lemma NiceTD.hvc {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (c : Constraint D.Q) : c.varFinset ⊆ D.bag (D.vc c) := fun q hq ↦ by
  obtain ⟨i, hi⟩ := (Constraint.mem_varFinset_iff c q).1 hq
  exact (D.htd.cover_constraint c).choose_spec ⟨i, hi⟩

private lemma NiceTD.cbag_pos {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (c : Constraint D.Q) : 0 < c.varFinset.card :=
  Finset.card_pos.2 ⟨c.tuple ⟨0, σ.arity_pos c.sym⟩,
    c.tuple_mem_varFinset ⟨0, σ.arity_pos c.sym⟩⟩

private lemma NiceTD.cbag_le {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k) (c : Constraint D.Q) :
    c.varFinset.card ≤ k := by
  classical
  have hcard : c.varFinset.card ≤ σ.arity c.sym := by
    have : c.varFinset = Finset.univ.image c.tuple := by
      ext q; simp [Constraint.mem_varFinset_iff]
    rw [this]; exact Finset.card_image_le.trans (by simp)
  exact hcard.trans (hr c.sym)

private abbrev NiceTD.bagJ {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (v : V) : Fin k :=
  cardFin (D.bag v) (D.hpos v) (D.hle v)

private abbrev NiceTD.edgeJ {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (e : D.G.edgeSet) : Fin k :=
  cardFin (D.edgeBag e) (D.edgeBag_pos e) (D.edgeBag_le e)

private noncomputable abbrev NiceTD.cbagJ {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k) (c : Constraint D.Q) : Fin k :=
  cardFin c.varFinset (D.cbag_pos c) (D.cbag_le hr c)

private noncomputable def NiceTD.edgeIdx {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (v : V) (e : D.G.edgeSet) (hv : v ∈ e.1) :
    Fin ((D.edgeJ e).val + 1) → Fin ((D.bagJ v).val + 1) :=
  subSetIdx (D.hpos v) (D.hle v) (D.edgeBag_pos e) (D.edgeBag_le e) (D.edgeBag_sub e v hv)

private noncomputable def NiceTD.cbagIdx {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k) (c : Constraint D.Q) :
    Fin ((D.cbagJ hr c).val + 1) → Fin ((D.bagJ (D.vc c)).val + 1) :=
  subSetIdx (D.hpos (D.vc c)) (D.hle (D.vc c)) (D.cbag_pos c) (D.cbag_le hr c) (D.hvc c)

private noncomputable def NiceTD.relIdx {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k) (c : Constraint D.Q)
    (r : Fin ((D.cbagJ hr c).val + 1)) : Fin (σ.arity c.sym) :=
  ((Constraint.mem_varFinset_iff c (enumSet c.varFinset (D.cbag_pos c) (D.cbag_le hr c) r)).1
    (enumSet_mem c.varFinset (D.cbag_pos c) (D.cbag_le hr c) r)).choose

private lemma NiceTD.tuple_relIdx {σ : RelSig.{u}} {k : ℕ} {γ V : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k) (c : Constraint D.Q)
    (r : Fin ((D.cbagJ hr c).val + 1)) :
    c.tuple (D.relIdx hr c r) = enumSet c.varFinset (D.cbag_pos c) (D.cbag_le hr c) r :=
  ((Constraint.mem_varFinset_iff c _).1 (enumSet_mem _ _ _ r)).choose_spec

/-- The `starSig σ k`-structure `D.toStarTree` constructed from a nice tree decomposition `D`. -/
private noncomputable def NiceTD.toStarTree {σ : RelSig.{u}} [Fintype σ.Rel] {k : ℕ}
    {γ V : Type*} [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k) :
    RelStruct (starSig σ k) D.Vert where
  rel Rs := by
    classical
    match Rs with
    | .tupEq j S =>
      exact @Finset.filter (Fin 1 → D.Vert)
        (fun t ↦ S = ∅ ∧ ∃ v : V, D.bagJ v = j ∧ t 0 = .inl (.inl (.inl v)))
        (Classical.decPred _) Finset.univ
    | .tupProj j₁ j₂ idx =>
      exact @Finset.filter (Fin 2 → D.Vert)
        (fun t ↦
          (∃ (v : V) (e : D.G.edgeSet) (hve : v ∈ e.1),
            t 0 = .inl (.inl (.inl v)) ∧ t 1 = .inl (.inl (.inr e)) ∧
            (⟨(j₁, j₂), idx⟩ : Σ p : Fin k × Fin k, Fin (p.2.val + 1) → Fin (p.1.val + 1)) =
              ⟨(D.bagJ v, D.edgeJ e), D.edgeIdx v e hve⟩) ∨
          (∃ c : Constraint D.Q,
            t 0 = .inl (.inl (.inl (D.vc c))) ∧ t 1 = .inl (.inr c) ∧
            (⟨(j₁, j₂), idx⟩ : Σ p : Fin k × Fin k, Fin (p.2.val + 1) → Fin (p.1.val + 1)) =
              ⟨(D.bagJ (D.vc c), D.cbagJ hr c), D.cbagIdx hr c⟩))
        (Classical.decPred _) Finset.univ
    | .relEq R₀ S =>
      exact @Finset.filter (Fin 1 → D.Vert)
        (fun t ↦ ∃ (c : Constraint D.Q) (hR : c.sym = R₀),
          t 0 = .inr c ∧ ∀ i ∈ S, ∀ i' ∈ S,
            c.tuple (Fin.cast (congrArg σ.arity hR.symm) i) =
            c.tuple (Fin.cast (congrArg σ.arity hR.symm) i'))
        (Classical.decPred _) Finset.univ
    | .relProj R₀ j idx =>
      exact @Finset.filter (Fin 2 → D.Vert)
        (fun t ↦ ∃ (c : Constraint D.Q) (_ : c.sym = R₀),
          t 0 = .inr c ∧ t 1 = .inl (.inr c) ∧
          (⟨(R₀, j), idx⟩ : Σ p : σ.Rel × Fin k, Fin (p.2.val + 1) → Fin (σ.arity p.1)) =
            ⟨(c.sym, D.cbagJ hr c), D.relIdx hr c⟩)
        (Classical.decPred _) Finset.univ

private lemma NiceTD.mem_toStarTree_tupEq {σ : RelSig.{u}} [Fintype σ.Rel] {k : ℕ}
    {γ V : Type*} [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (j : Fin k) (S : Finset (Fin (j.val + 1))) (t : Fin 1 → D.Vert) :
    t ∈ (D.toStarTree hr).rel (.tupEq j S) ↔
      S = ∅ ∧ ∃ v : V, D.bagJ v = j ∧ t 0 = .inl (.inl (.inl v)) := by
  classical
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ t))

private lemma NiceTD.mem_toStarTree_tupProj {σ : RelSig.{u}} [Fintype σ.Rel] {k : ℕ}
    {γ V : Type*} [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (j₁ j₂ : Fin k) (idx : Fin (j₂.val + 1) → Fin (j₁.val + 1)) (t : Fin 2 → D.Vert) :
    t ∈ (D.toStarTree hr).rel (.tupProj j₁ j₂ idx) ↔
      (∃ (v : V) (e : D.G.edgeSet) (hve : v ∈ e.1),
        t 0 = .inl (.inl (.inl v)) ∧ t 1 = .inl (.inl (.inr e)) ∧
        (⟨(j₁, j₂), idx⟩ : Σ p : Fin k × Fin k, Fin (p.2.val + 1) → Fin (p.1.val + 1)) =
          ⟨(D.bagJ v, D.edgeJ e), D.edgeIdx v e hve⟩) ∨
      (∃ c : Constraint D.Q,
        t 0 = .inl (.inl (.inl (D.vc c))) ∧ t 1 = .inl (.inr c) ∧
        (⟨(j₁, j₂), idx⟩ : Σ p : Fin k × Fin k, Fin (p.2.val + 1) → Fin (p.1.val + 1)) =
          ⟨(D.bagJ (D.vc c), D.cbagJ hr c), D.cbagIdx hr c⟩) := by
  classical
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ t))

private lemma NiceTD.mem_toStarTree_relEq {σ : RelSig.{u}} [Fintype σ.Rel] {k : ℕ}
    {γ V : Type*} [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (R₀ : σ.Rel) (S : Finset (Fin (σ.arity R₀))) (t : Fin 1 → D.Vert) :
    t ∈ (D.toStarTree hr).rel (.relEq R₀ S) ↔
      ∃ (c : Constraint D.Q) (hR : c.sym = R₀),
        t 0 = .inr c ∧ ∀ i ∈ S, ∀ i' ∈ S,
          c.tuple (Fin.cast (congrArg σ.arity hR.symm) i) =
          c.tuple (Fin.cast (congrArg σ.arity hR.symm) i') := by
  classical
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ t))

private lemma NiceTD.mem_toStarTree_relProj {σ : RelSig.{u}} [Fintype σ.Rel] {k : ℕ}
    {γ V : Type*} [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (R₀ : σ.Rel) (j : Fin k) (idx : Fin (j.val + 1) → Fin (σ.arity R₀)) (t : Fin 2 → D.Vert) :
    t ∈ (D.toStarTree hr).rel (.relProj R₀ j idx) ↔
      ∃ (c : Constraint D.Q) (_ : c.sym = R₀),
        t 0 = .inr c ∧ t 1 = .inl (.inr c) ∧
        (⟨(R₀, j), idx⟩ : Σ p : σ.Rel × Fin k, Fin (p.2.val + 1) → Fin (σ.arity p.1)) =
          ⟨(c.sym, D.cbagJ hr c), D.relIdx hr c⟩ := by
  classical
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ t))

private lemma NiceTD.toStarTree_isFTree {σ : RelSig.{u}} [Fintype σ.Rel] {k : ℕ}
    {γ V : Type*} [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k) :
    IsFTree (D.toStarTree hr) := by
  classical
  let T := D.toStarTree hr
  let H₁ := subdivideGraph D.G
  let H₂ := attachLeavesGraph H₁ (fun c : Constraint D.Q ↦ Sum.inl (D.vc c))
  let H₃ := attachLeavesGraph H₂ (fun c : Constraint D.Q ↦ Sum.inr c)
  have hH₃ : H₃.IsTree :=
    isTree_attachLeaves (isTree_attachLeaves (isTree_subdivide D.htd.isTree) _) _
  let H₄ := subdivideGraph H₃
  let UnaryC := {c : Constraint T // (starSig σ k).arity c.sym = 1}
  let H₅ := attachLeavesGraph H₄ (fun u : UnaryC ↦
    Sum.inl (u.1.tuple ⟨0, (starSig σ k).arity_pos u.1.sym⟩))
  have hH₅ : H₅.IsTree := isTree_attachLeaves (isTree_subdivide hH₃) _
  let BinC := {c : Constraint T // (starSig σ k).arity c.sym = 2}
  have hbin_edge : ∀ b : BinC, H₃.Adj (b.1.tuple (Fin.cast b.2.symm (0 : Fin 2)))
      (b.1.tuple (Fin.cast b.2.symm (1 : Fin 2))) := fun ⟨⟨Rs, ⟨t, ht⟩⟩, h2⟩ ↦ by
    dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at h2 ⊢
    cases Rs with
    | tupEq _ _ =>
      dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
        starSig_arity_relEq, starSig_arity_relProj] at h2
      omega
    | relEq _ _ =>
      dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
        starSig_arity_relEq, starSig_arity_relProj] at h2
      omega
    | tupProj j₁ j₂ idx =>
      dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
        starSig_arity_relEq, starSig_arity_relProj] at t ht ⊢
      rcases (D.mem_toStarTree_tupProj hr j₁ j₂ idx t).1 ht with
        ⟨v, e, hve, ht0, ht1, _⟩ | ⟨c, ht0, ht1, _⟩
      · change H₃.Adj (t 0) (t 1); rw [ht0, ht1]
        exact attachLeavesGraph_adj_inl_inl.2 (attachLeavesGraph_adj_inl_inl.2
          (subdivideGraph_adj_inl_inr.2 hve))
      · change H₃.Adj (t 0) (t 1); rw [ht0, ht1]
        exact attachLeavesGraph_adj_inl_inl.2 (attachLeavesGraph_adj_inl_inr.2 rfl)
    | relProj R₀ j idx =>
      dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
        starSig_arity_relEq, starSig_arity_relProj] at t ht ⊢
      obtain ⟨c, _, ht0, ht1, _⟩ := (D.mem_toStarTree_relProj hr R₀ j idx t).1 ht
      change H₃.Adj (t 0) (t 1); rw [ht0, ht1]
      exact attachLeavesGraph_adj_inr_inl.2 rfl
  let binToEdge : BinC → H₃.edgeSet := fun b ↦
    ⟨s(b.1.tuple (Fin.cast b.2.symm (0 : Fin 2)),
      b.1.tuple (Fin.cast b.2.symm (1 : Fin 2))), hbin_edge b⟩
  have hbinToEdge_bij : Function.Bijective binToEdge := by
    constructor
    · rintro ⟨⟨R₁, ⟨t₁, ht₁⟩⟩, h2₁⟩ ⟨⟨R₂, ⟨t₂, ht₂⟩⟩, h2₂⟩ heq
      have hsym2 : s(t₁ (Fin.cast h2₁.symm (0 : Fin 2)),
          t₁ (Fin.cast h2₁.symm (1 : Fin 2))) =
          s(t₂ (Fin.cast h2₂.symm (0 : Fin 2)),
          t₂ (Fin.cast h2₂.symm (1 : Fin 2))) := congrArg Subtype.val heq
      have htuple2 : ∀ {R : (starSig σ k).Rel} {u₁ u₂ : Fin ((starSig σ k).arity R) → D.Vert}
          (hR : (starSig σ k).arity R = 2),
          u₁ (Fin.cast hR.symm 0) = u₂ (Fin.cast hR.symm 0) →
          u₁ (Fin.cast hR.symm 1) = u₂ (Fin.cast hR.symm 1) → u₁ = u₂ := by
        intro R u₁ u₂ hR h0 h1; funext i
        rcases (by omega : i.val = 0 ∨ i.val = 1) with hv | hv
        · convert h0 using 2 <;> exact Fin.ext hv
        · convert h1 using 2 <;> exact Fin.ext hv
      dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at h2₁ h2₂ hsym2 ⊢
      cases R₁ with
      | tupEq _ _ =>
        dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj] at h2₁
        omega
      | relEq _ _ =>
        dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj] at h2₁
        omega
      | tupProj j₁ j₂ idx₁ =>
        dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj] at t₁ ht₁ hsym2 ⊢
        cases R₂ with
        | tupEq _ _ =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at h2₂
          omega
        | relEq _ _ =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at h2₂
          omega
        | relProj R₀ j idx₂ =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at t₂ ht₂ hsym2 ⊢
          obtain ⟨c₂, _, h20, h21, _⟩ := (D.mem_toStarTree_relProj hr R₀ j idx₂ t₂).1 ht₂
          change s(t₁ 0, t₁ 1) = s(t₂ 0, t₂ 1) at hsym2; rw [h20, h21] at hsym2
          rcases (D.mem_toStarTree_tupProj hr j₁ j₂ idx₁ t₁).1 ht₁ with
            ⟨_, _, _, h10, h11, _⟩ | ⟨_, h10, h11, _⟩
          · rw [h10, h11] at hsym2; rcases Sym2.eq_iff.1 hsym2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
          · rw [h10, h11] at hsym2; rcases Sym2.eq_iff.1 hsym2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
        | tupProj j₁' j₂' idx₂ =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at t₂ ht₂ hsym2 ⊢
          change s(t₁ 0, t₁ 1) = s(t₂ 0, t₂ 1) at hsym2
          rcases (D.mem_toStarTree_tupProj hr j₁ j₂ idx₁ t₁).1 ht₁ with
            ⟨v₁, e₁, hv₁, h10, h11, hsig₁⟩ | ⟨c₁, h10, h11, hsig₁⟩ <;>
          rcases (D.mem_toStarTree_tupProj hr j₁' j₂' idx₂ t₂).1 ht₂ with
            ⟨v₂, e₂, hv₂, h20, h21, hsig₂⟩ | ⟨c₂, h20, h21, hsig₂⟩
          · rw [h10, h11, h20, h21] at hsym2
            rcases Sym2.eq_iff.1 hsym2 with ⟨hv, he⟩ | ⟨h, _⟩
            · have hv' : v₁ = v₂ := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hv))
              have he' : e₁ = e₂ := Sum.inr.inj (Sum.inl.inj (Sum.inl.inj he))
              subst hv'; subst he'
              have hs := hsig₁.trans hsig₂.symm
              have hj1 : j₁ = j₁' := congrArg Prod.fst (Sigma.mk.inj hs).1
              have hj2 : j₂ = j₂' := congrArg Prod.snd (Sigma.mk.inj hs).1
              subst hj1; subst hj2
              have hidx : idx₁ = idx₂ := eq_of_heq (Sigma.mk.inj hs).2
              subst hidx
              exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext
                (htuple2 rfl (h10.trans h20.symm) (h11.trans h21.symm)))))
            · cases h
          · rw [h10, h11, h20, h21] at hsym2
            rcases Sym2.eq_iff.1 hsym2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · rw [h10, h11, h20, h21] at hsym2
            rcases Sym2.eq_iff.1 hsym2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · rw [h10, h11, h20, h21] at hsym2
            rcases Sym2.eq_iff.1 hsym2 with ⟨_, hc⟩ | ⟨h, _⟩
            · have hc' : c₁ = c₂ := Sum.inr.inj (Sum.inl.inj hc)
              subst hc'
              have hs := hsig₁.trans hsig₂.symm
              have hj1 : j₁ = j₁' := congrArg Prod.fst (Sigma.mk.inj hs).1
              have hj2 : j₂ = j₂' := congrArg Prod.snd (Sigma.mk.inj hs).1
              subst hj1; subst hj2
              have hidx : idx₁ = idx₂ := eq_of_heq (Sigma.mk.inj hs).2
              subst hidx
              exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext
                (htuple2 rfl (h10.trans h20.symm) (h11.trans h21.symm)))))
            · cases h
      | relProj R₁' j₁ idx₁ =>
        dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj] at t₁ ht₁ hsym2 ⊢
        cases R₂ with
        | tupEq _ _ =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at h2₂
          omega
        | relEq _ _ =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at h2₂
          omega
        | tupProj j₁' j₂' idx₂ =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at t₂ ht₂ hsym2 ⊢
          obtain ⟨_, _, h10, h11, _⟩ := (D.mem_toStarTree_relProj hr R₁' j₁ idx₁ t₁).1 ht₁
          change s(t₁ 0, t₁ 1) = s(t₂ 0, t₂ 1) at hsym2; rw [h10, h11] at hsym2
          rcases (D.mem_toStarTree_tupProj hr j₁' j₂' idx₂ t₂).1 ht₂ with
            ⟨_, _, _, h20, h21, _⟩ | ⟨_, h20, h21, _⟩
          · rw [h20, h21] at hsym2; rcases Sym2.eq_iff.1 hsym2 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · rw [h20, h21] at hsym2; rcases Sym2.eq_iff.1 hsym2 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        | relProj R₂' j₂ idx₂ =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at t₂ ht₂ hsym2 ⊢
          obtain ⟨c₁, _, h10, h11, hsig₁⟩ := (D.mem_toStarTree_relProj hr R₁' j₁ idx₁ t₁).1 ht₁
          obtain ⟨c₂, _, h20, h21, hsig₂⟩ := (D.mem_toStarTree_relProj hr R₂' j₂ idx₂ t₂).1 ht₂
          change s(t₁ 0, t₁ 1) = s(t₂ 0, t₂ 1) at hsym2; rw [h10, h11, h20, h21] at hsym2
          rcases Sym2.eq_iff.1 hsym2 with ⟨hc, _⟩ | ⟨h, _⟩
          · have hc' : c₁ = c₂ := Sum.inr.inj hc
            subst hc'
            have hs := hsig₁.trans hsig₂.symm
            have hReq : R₁' = R₂' := congrArg Prod.fst (Sigma.mk.inj hs).1
            have hjeq : j₁ = j₂ := congrArg Prod.snd (Sigma.mk.inj hs).1
            subst hReq; subst hjeq
            have hidx : idx₁ = idx₂ := eq_of_heq (Sigma.mk.inj hs).2
            subst hidx
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext
              (htuple2 rfl (h10.trans h20.symm) (h11.trans h21.symm)))))
          · cases h
    · rintro ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ x y =>
        cases x with
        | inr c₁ =>
          cases y with
          | inr _ => exact (not_attachLeavesGraph_adj_inr_inr he₀).elim
          | inl y₁ =>
            have he1 : Sum.inr c₁ = y₁ := attachLeavesGraph_adj_inr_inl.1 he₀
            cases y₁ with
            | inl _ => cases he1
            | inr c₂ =>
              have hcc : c₂ = c₁ := (Sum.inr.inj he1).symm; subst hcc
              let t : Fin 2 → D.Vert := ![.inr c₂, .inl (.inr c₂)]
              have ht : t ∈ T.rel (.relProj c₂.sym (D.cbagJ hr c₂) (D.relIdx hr c₂)) :=
                (D.mem_toStarTree_relProj hr _ _ _ t).2 ⟨c₂, rfl, rfl, rfl, rfl⟩
              exact ⟨⟨Constraint.mk (.relProj c₂.sym (D.cbagJ hr c₂) (D.relIdx hr c₂)) t ht, rfl⟩,
                Subtype.ext rfl⟩
        | inl x₁ =>
          cases y with
          | inr c₁ =>
            have he1 : Sum.inr c₁ = x₁ := attachLeavesGraph_adj_inl_inr.1 he₀
            cases x₁ with
            | inl _ => cases he1
            | inr c₂ =>
              have hcc : c₂ = c₁ := (Sum.inr.inj he1).symm; subst hcc
              let t : Fin 2 → D.Vert := ![.inr c₂, .inl (.inr c₂)]
              have ht : t ∈ T.rel (.relProj c₂.sym (D.cbagJ hr c₂) (D.relIdx hr c₂)) :=
                (D.mem_toStarTree_relProj hr _ _ _ t).2 ⟨c₂, rfl, rfl, rfl, rfl⟩
              exact ⟨⟨Constraint.mk (.relProj c₂.sym (D.cbagJ hr c₂) (D.relIdx hr c₂)) t ht, rfl⟩,
                Subtype.ext Sym2.eq_swap⟩
          | inl y₁ =>
            have he2 : H₂.Adj x₁ y₁ := attachLeavesGraph_adj_inl_inl.1 he₀
            cases x₁ with
            | inr c₁ =>
              cases y₁ with
              | inr _ => exact (not_attachLeavesGraph_adj_inr_inr he2).elim
              | inl y₂ =>
                have he3 := attachLeavesGraph_adj_inr_inl.1 he2
                cases y₂ with
                | inr _ => cases he3
                | inl v =>
                  have hvv : D.vc c₁ = v := Sum.inl.inj he3; subst hvv
                  let t : Fin 2 → D.Vert := ![.inl (.inl (.inl (D.vc c₁))), .inl (.inr c₁)]
                  have ht : t ∈ T.rel (.tupProj (D.bagJ (D.vc c₁)) (D.cbagJ hr c₁)
                      (D.cbagIdx hr c₁)) :=
                    (D.mem_toStarTree_tupProj hr _ _ _ t).2 (Or.inr ⟨c₁, rfl, rfl, rfl⟩)
                  exact ⟨⟨Constraint.mk (.tupProj (D.bagJ (D.vc c₁)) (D.cbagJ hr c₁)
                    (D.cbagIdx hr c₁)) t ht, rfl⟩, Subtype.ext Sym2.eq_swap⟩
            | inl x₂ =>
              cases y₁ with
              | inr c₁ =>
                have he3 := attachLeavesGraph_adj_inl_inr.1 he2
                cases x₂ with
                | inr _ => cases he3
                | inl v =>
                  have hvv : D.vc c₁ = v := Sum.inl.inj he3; subst hvv
                  let t : Fin 2 → D.Vert := ![.inl (.inl (.inl (D.vc c₁))), .inl (.inr c₁)]
                  have ht : t ∈ T.rel (.tupProj (D.bagJ (D.vc c₁)) (D.cbagJ hr c₁)
                      (D.cbagIdx hr c₁)) :=
                    (D.mem_toStarTree_tupProj hr _ _ _ t).2 (Or.inr ⟨c₁, rfl, rfl, rfl⟩)
                  exact ⟨⟨Constraint.mk (.tupProj (D.bagJ (D.vc c₁)) (D.cbagJ hr c₁)
                    (D.cbagIdx hr c₁)) t ht, rfl⟩, Subtype.ext rfl⟩
              | inl y₂ =>
                have he3 : H₁.Adj x₂ y₂ := attachLeavesGraph_adj_inl_inl.1 he2
                cases x₂ with
                | inl v =>
                  cases y₂ with
                  | inl _ => exact (not_subdivideGraph_adj_inl_inl he3).elim
                  | inr e =>
                    have hve : v ∈ e.1 := subdivideGraph_adj_inl_inr.1 he3
                    let t : Fin 2 → D.Vert := ![.inl (.inl (.inl v)), .inl (.inl (.inr e))]
                    have ht : t ∈ T.rel (.tupProj (D.bagJ v) (D.edgeJ e) (D.edgeIdx v e hve)) :=
                      (D.mem_toStarTree_tupProj hr _ _ _ t).2 (Or.inl ⟨v, e, hve, rfl, rfl, rfl⟩)
                    exact ⟨⟨Constraint.mk (.tupProj (D.bagJ v) (D.edgeJ e) (D.edgeIdx v e hve))
                      t ht, rfl⟩, Subtype.ext rfl⟩
                | inr e =>
                  cases y₂ with
                  | inr _ => exact (not_subdivideGraph_adj_inr_inr he3).elim
                  | inl v =>
                    have hve : v ∈ e.1 := subdivideGraph_adj_inr_inl.1 he3
                    let t : Fin 2 → D.Vert := ![.inl (.inl (.inl v)), .inl (.inl (.inr e))]
                    have ht : t ∈ T.rel (.tupProj (D.bagJ v) (D.edgeJ e) (D.edgeIdx v e hve)) :=
                      (D.mem_toStarTree_tupProj hr _ _ _ t).2 (Or.inl ⟨v, e, hve, rfl, rfl, rfl⟩)
                    exact ⟨⟨Constraint.mk (.tupProj (D.bagJ v) (D.edgeJ e) (D.edgeIdx v e hve))
                      t ht, rfl⟩, Subtype.ext Sym2.eq_swap⟩
  let eBin : BinC ≃ H₃.edgeSet := Equiv.ofBijective binToEdge hbinToEdge_bij
  have harity_cases : ∀ R : (starSig σ k).Rel,
      (starSig σ k).arity R = 1 ∨ (starSig σ k).arity R = 2 := fun R ↦ by cases R <;>
        simp [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj]
  let eC : Constraint T ≃ H₃.edgeSet ⊕ UnaryC :=
    { toFun := fun c ↦ if h : (starSig σ k).arity c.sym = 1 then .inr ⟨c, h⟩
        else .inl (eBin ⟨c, (harity_cases c.sym).resolve_left h⟩)
      invFun := fun x ↦ match x with | .inl e => (eBin.symm e).1 | .inr u => u.1
      left_inv := fun c ↦ by
        dsimp only; split_ifs with h
        · rfl
        · exact congrArg Subtype.val (eBin.symm_apply_apply _)
      right_inv := fun x ↦ by
        cases x with
        | inl e =>
          have h2 := (eBin.symm e).2
          have hne : (starSig σ k).arity (eBin.symm e).1.sym ≠ 1 := by omega
          simp only [hne, ↓reduceDIte]; congr 1; exact eBin.apply_symm_apply e
        | inr u => simp only [u.2, ↓reduceDIte]; rfl }
  let isoFG : H₅ ≃g factorGraph T :=
    { toEquiv :=
        { toFun := fun y ↦ match y with
            | .inl (.inl v) => .inl v
            | .inl (.inr e) => .inr (eC.symm (.inl e))
            | .inr u => .inr (eC.symm (.inr u))
          invFun := fun x ↦ match x with
            | .inl v => .inl (.inl v)
            | .inr c => match eC c with | .inl e => .inl (.inr e) | .inr u => .inr u
          left_inv := fun y ↦ by
            rcases y with (v | e) | u
            · rfl
            · dsimp only; rw [eC.apply_symm_apply]
            · dsimp only; rw [eC.apply_symm_apply]
          right_inv := fun x ↦ by
            cases x with
            | inl v => rfl
            | inr c =>
              cases h : eC c with
              | inl e => dsimp only; rw [h]; dsimp only; rw [← h, eC.symm_apply_apply]
              | inr u => dsimp only; rw [h]; dsimp only; rw [← h, eC.symm_apply_apply] }
      map_rel_iff' := by
        intro x y
        have hvc_iff : ∀ (v : D.Vert) (c : Constraint T),
            (factorGraph T).Adj (.inl v) (.inr c) ↔
              H₅.Adj (.inl (.inl v))
                (match eC c with | .inl e => .inl (.inr e) | .inr u => .inr u) := fun v c ↦ by
          rw [factorGraph_adj_inl_inr_iff]
          dsimp only [eC, Equiv.coe_fn_mk]
          split_ifs with h1
          · rw [attachLeavesGraph_adj_inl_inr]
            simp only [Sum.inl.injEq]
            refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨_, h⟩⟩
            have hi0 : i = ⟨0, (starSig σ k).arity_pos c.sym⟩ := Fin.ext (by omega)
            rwa [← hi0]
          · have h2 : (starSig σ k).arity c.sym = 2 := (harity_cases c.sym).resolve_left h1
            rw [attachLeavesGraph_adj_inl_inl, subdivideGraph_adj_inl_inr]
            change (∃ i, c.tuple i = v) ↔
              v ∈ s(c.tuple (Fin.cast h2.symm 0), c.tuple (Fin.cast h2.symm 1))
            rw [Sym2.mem_iff]
            refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨_, h0.symm⟩)
              (fun h1' ↦ ⟨_, h1'.symm⟩)⟩
            rcases (by omega : i.val = 0 ∨ i.val = 1) with hv | hv
            · left; convert hi.symm using 2; exact Fin.ext hv.symm
            · right; convert hi.symm using 2; exact Fin.ext hv.symm
        rcases x with (v₁ | e₁) | u₁ <;> rcases y with (v₂ | e₂) | u₂
        · exact iff_of_false (not_factorGraph_adj_inl_inl T v₁ v₂)
            (fun h ↦ not_subdivideGraph_adj_inl_inl (attachLeavesGraph_adj_inl_inl.1 h))
        · have := hvc_iff v₁ (eC.symm (.inl e₂))
          rwa [eC.apply_symm_apply] at this
        · have := hvc_iff v₁ (eC.symm (.inr u₂))
          rwa [eC.apply_symm_apply] at this
        · rw [(factorGraph T).adj_comm, H₅.adj_comm]
          have := hvc_iff v₂ (eC.symm (.inl e₁))
          rwa [eC.apply_symm_apply] at this
        · exact iff_of_false (not_factorGraph_adj_inr_inr T _ _)
            (fun h ↦ not_subdivideGraph_adj_inr_inr (attachLeavesGraph_adj_inl_inl.1 h))
        · exact iff_of_false (not_factorGraph_adj_inr_inr T _ _)
            (fun h ↦ by cases attachLeavesGraph_adj_inl_inr.1 h)
        · rw [(factorGraph T).adj_comm, H₅.adj_comm]
          have := hvc_iff v₂ (eC.symm (.inr u₁))
          rwa [eC.apply_symm_apply] at this
        · exact iff_of_false (not_factorGraph_adj_inr_inr T _ _)
            (fun h ↦ by cases attachLeavesGraph_adj_inr_inl.1 h)
        · exact iff_of_false (not_factorGraph_adj_inr_inr T _ _)
            not_attachLeavesGraph_adj_inr_inr }
  rw [isFTree_iff]
  exact isTree_of_iso isoFG hH₅

private lemma NiceTD.homCount_toStarTree {σ : RelSig.{u}} [Fintype σ.Rel] {k : ℕ}
    {γ V : Type*} [Fintype γ] [DecidableEq γ] [Fintype V] [DecidableEq V]
    (D : NiceTD σ k γ V) (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    {δ : Type*} [Fintype δ] (E : RelStruct σ δ) :
    homCount (D.toStarTree hr) (starStruct k E) = homCount D.Q E := by
  classical
  let T := D.toStarTree hr
  rw [homCount_eq_fintype_card, homCount_eq_fintype_card]
  refine Fintype.card_congr (Equiv.symm ?_)
  let toStarFun : RelHom D.Q E → D.Vert → StarElem E k := fun g x ↦ match x with
    | .inl (.inl (.inl v)) => .inl ⟨D.bagJ v, g ∘ enumSet (D.bag v) (D.hpos v) (D.hle v)⟩
    | .inl (.inl (.inr e)) =>
        .inl ⟨D.edgeJ e, g ∘ enumSet (D.edgeBag e) (D.edgeBag_pos e) (D.edgeBag_le e)⟩
    | .inl (.inr c) =>
        .inl ⟨D.cbagJ hr c, g ∘ enumSet c.varFinset (D.cbag_pos c) (D.cbag_le hr c)⟩
    | .inr c => .inr (g.mapConstraint c)
  let toStar : RelHom D.Q E → RelHom T (starStruct k E) := fun g ↦
    { toFun := toStarFun g
      map_rel' := fun Rs t ht ↦ by
        cases Rs with
        | tupEq j S =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at t ht ⊢
          obtain ⟨rfl, v, rfl, ht0⟩ := (D.mem_toStarTree_tupEq hr j S t).1 ht
          refine (mem_starStruct_tupEq_iff k E _ ∅ _).2
            ⟨g ∘ enumSet (D.bag v) (D.hpos v) (D.hle v), ?_,
             fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
          change toStarFun g (t 0) = _; rw [ht0]
        | tupProj j₁ j₂ idx =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at t ht ⊢
          rcases (D.mem_toStarTree_tupProj hr j₁ j₂ idx t).1 ht with
            ⟨v, e, hve, ht0, ht1, hsig⟩ | ⟨c, ht0, ht1, hsig⟩
          · have hj1 : j₁ = D.bagJ v := congrArg Prod.fst (Sigma.mk.inj hsig).1
            have hj2 : j₂ = D.edgeJ e := congrArg Prod.snd (Sigma.mk.inj hsig).1
            subst hj1; subst hj2
            have hidx : idx = D.edgeIdx v e hve := eq_of_heq (Sigma.mk.inj hsig).2
            subst hidx
            refine (mem_starStruct_tupProj_iff k E _ _ _ _).2
              ⟨g ∘ enumSet (D.bag v) (D.hpos v) (D.hle v), ?_, ?_⟩
            · change toStarFun g (t 0) = _; rw [ht0]
            · change toStarFun g (t 1) = _; rw [ht1]; dsimp only [toStarFun, NiceTD.edgeIdx]
              exact congrArg (fun f ↦ (Sum.inl ⟨D.edgeJ e, f⟩ : StarElem E k))
                (by rw [Function.comp_assoc, enumSet_comp_subSetIdx])
          · have hj1 : j₁ = D.bagJ (D.vc c) := congrArg Prod.fst (Sigma.mk.inj hsig).1
            have hj2 : j₂ = D.cbagJ hr c := congrArg Prod.snd (Sigma.mk.inj hsig).1
            subst hj1; subst hj2
            have hidx : idx = D.cbagIdx hr c := eq_of_heq (Sigma.mk.inj hsig).2
            subst hidx
            refine (mem_starStruct_tupProj_iff k E _ _ _ _).2
              ⟨g ∘ enumSet (D.bag (D.vc c)) (D.hpos _) (D.hle _), ?_, ?_⟩
            · change toStarFun g (t 0) = _; rw [ht0]
            · change toStarFun g (t 1) = _; rw [ht1]; dsimp only [toStarFun, NiceTD.cbagIdx]
              exact congrArg (fun f ↦ (Sum.inl ⟨D.cbagJ hr c, f⟩ : StarElem E k))
                (by rw [Function.comp_assoc, enumSet_comp_subSetIdx])
        | relEq R₀ S =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at t ht ⊢
          obtain ⟨c, hR, ht0, hS⟩ := (D.mem_toStarTree_relEq hr R₀ S t).1 ht
          rcases c with ⟨Rc, ⟨u, hu⟩⟩
          dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR hS ht0
          subst hR
          refine (mem_starStruct_relEq_iff k E Rc S _).2
            ⟨g ∘ u, g.map_rel hu, ?_, fun i hi i' hi' ↦ congrArg g (hS i hi i' hi')⟩
          change toStarFun g (t 0) = _; rw [ht0]; rfl
        | relProj R₀ j idx =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at t ht ⊢
          obtain ⟨c, hR, ht0, ht1, hsig⟩ := (D.mem_toStarTree_relProj hr R₀ j idx t).1 ht
          have hjeq : j = D.cbagJ hr c := congrArg Prod.snd (Sigma.mk.inj hsig).1
          subst hjeq
          rcases c with ⟨Rc, ⟨u, hu⟩⟩
          dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR ht0 ht1 hsig
          subst hR
          have hidx : idx = D.relIdx hr (Constraint.mk Rc u hu) := eq_of_heq (Sigma.mk.inj hsig).2
          subst hidx
          refine (mem_starStruct_relProj_iff k E Rc _ _ _).2
            ⟨g ∘ u, g.map_rel hu, ?_, ?_⟩
          · change toStarFun g (t 0) = _; rw [ht0]; rfl
          · change toStarFun g (t 1) = _; rw [ht1]; dsimp only [toStarFun]
            exact congrArg
              (fun f ↦ (Sum.inl ⟨D.cbagJ hr (Constraint.mk Rc u hu), f⟩ : StarElem E k))
              (funext fun r ↦ (congrArg g (D.tuple_relIdx hr (Constraint.mk Rc u hu) r)).symm) }
  have hf_bag : ∀ (f : RelHom T (starStruct k E)) (v : V),
      ∃ a : Fin ((D.bagJ v).val + 1) → δ, f (.inl (.inl (.inl v))) = .inl ⟨D.bagJ v, a⟩ := by
    intro f v
    let t : Fin 1 → D.Vert := ![.inl (.inl (.inl v))]
    have ht : t ∈ T.rel (.tupEq (D.bagJ v) ∅) :=
      (D.mem_toStarTree_tupEq hr _ _ t).2 ⟨rfl, v, rfl, rfl⟩
    obtain ⟨a, ha0, _⟩ := (mem_starStruct_tupEq_iff k E (D.bagJ v) ∅ _).1 (f.map_rel ht)
    exact ⟨a, ha0⟩
  let bagVal : ∀ (f : RelHom T (starStruct k E)) (v : V), Fin ((D.bagJ v).val + 1) → δ :=
    fun f v ↦ (hf_bag f v).choose
  have hbagVal_eq : ∀ (f : RelHom T (starStruct k E)) (v : V),
      f (.inl (.inl (.inl v))) = .inl ⟨D.bagJ v, bagVal f v⟩ := fun f v ↦ (hf_bag f v).choose_spec
  have hbag_adj_agree : ∀ (f : RelHom T (starStruct k E)) {u v : V} (hadj : D.G.Adj u v)
      (q : γ) (hu : q ∈ D.bag u) (hv : q ∈ D.bag v),
      bagVal f u (posInSet (D.bag u) (D.hpos u) (D.hle u) q hu) =
      bagVal f v (posInSet (D.bag v) (D.hpos v) (D.hle v) q hv) := by
    intro f u v hadj q hu hv
    let e : D.G.edgeSet := ⟨s(u, v), hadj⟩
    have hqe : q ∈ D.edgeBag e := Finset.mem_inter.2 ⟨hu, hv⟩
    have hproj : ∀ (w : V) (hw : w ∈ e.1),
        f (.inl (.inl (.inr e))) = .inl ⟨D.edgeJ e, bagVal f w ∘ D.edgeIdx w e hw⟩ := fun w hw ↦ by
      let t : Fin 2 → D.Vert := ![.inl (.inl (.inl w)), .inl (.inl (.inr e))]
      have ht : t ∈ T.rel (.tupProj (D.bagJ w) (D.edgeJ e) (D.edgeIdx w e hw)) :=
        (D.mem_toStarTree_tupProj hr _ _ _ t).2 (Or.inl ⟨w, e, hw, rfl, rfl, rfl⟩)
      obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff k E _ _ _ _).1 (f.map_rel ht)
      have ha : a = bagVal f w :=
        eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha0.symm.trans (hbagVal_eq f w)))).2
      subst ha; exact ha1
    have h1 := hproj u (Sym2.mem_mk_left u v)
    have h2 := hproj v (Sym2.mem_mk_right u v)
    have hfun : bagVal f u ∘ D.edgeIdx u e (Sym2.mem_mk_left u v) =
        bagVal f v ∘ D.edgeIdx v e (Sym2.mem_mk_right u v) :=
      eq_of_heq (Sigma.mk.inj (Sum.inl.inj (h1.symm.trans h2))).2
    have hr' := congrFun hfun (posInSet (D.edgeBag e) (D.edgeBag_pos e) (D.edgeBag_le e) q hqe)
    change bagVal f u (posInSet (D.bag u) (D.hpos u) (D.hle u)
        (enumSet (D.edgeBag e) _ _ (posInSet (D.edgeBag e) _ _ q hqe)) _) =
      bagVal f v (posInSet (D.bag v) (D.hpos v) (D.hle v)
        (enumSet (D.edgeBag e) _ _ (posInSet (D.edgeBag e) _ _ q hqe)) _) at hr'
    simpa only [enumSet_posInSet] using hr'
  have hbag_agree : ∀ (f : RelHom T (starStruct k E)) (u v : V)
      (q : γ) (hu : q ∈ D.bag u) (hv : q ∈ D.bag v),
      bagVal f u (posInSet (D.bag u) (D.hpos u) (D.hle u) q hu) =
      bagVal f v (posInSet (D.bag v) (D.hpos v) (D.hle v) q hv) := by
    intro f u v q hu hv
    obtain ⟨w⟩ := D.htd.isTree.connected u v
    let p := w.toPath
    have hmem : ∀ z ∈ p.1.support, q ∈ D.bag z := fun z hz ↦
      D.htd.running_intersection hu hv p.2 hz
    generalize hq_eq : p.1 = pw at hmem
    clear p w hq_eq
    induction pw with
    | nil => rfl
    | @cons x y z hadj rest ih =>
      have hx : q ∈ D.bag x := hmem x (List.mem_cons_self ..)
      have hy : q ∈ D.bag y := hmem y (List.mem_cons_of_mem _ rest.start_mem_support)
      exact (hbag_adj_agree f hadj q hx hy).trans
        (ih hy hv (fun t ht ↦ hmem t (List.mem_cons_of_mem _ ht)))
  have hcrel_eq : ∀ (f : RelHom T (starStruct k E)) (c : Constraint D.Q)
      (g : γ → δ) (hg : ∀ (v : V) (q : γ) (hq : q ∈ D.bag v),
        g q = bagVal f v (posInSet (D.bag v) (D.hpos v) (D.hle v) q hq)),
      ∃ hmem : g ∘ c.tuple ∈ E.rel c.sym,
        f (.inr c) = .inr (Constraint.mk c.sym (g ∘ c.tuple) hmem) := by
    intro f c g hg
    rcases c with ⟨R, ⟨u, hu⟩⟩
    let c' : Constraint D.Q := Constraint.mk R u hu
    let t1 : Fin 2 → D.Vert := ![.inr c', .inl (.inr c')]
    have ht1 : t1 ∈ T.rel (.relProj R (D.cbagJ hr c') (D.relIdx hr c')) :=
      (D.mem_toStarTree_relProj hr _ _ _ t1).2 ⟨c', rfl, rfl, rfl, rfl⟩
    obtain ⟨d, hd, hd0, hd1⟩ :=
      (mem_starStruct_relProj_iff k E R (D.cbagJ hr c') (D.relIdx hr c') _).1 (f.map_rel ht1)
    let t2 : Fin 2 → D.Vert := ![.inl (.inl (.inl (D.vc c'))), .inl (.inr c')]
    have ht2 : t2 ∈ T.rel (.tupProj (D.bagJ (D.vc c')) (D.cbagJ hr c') (D.cbagIdx hr c')) :=
      (D.mem_toStarTree_tupProj hr _ _ _ t2).2 (Or.inr ⟨c', rfl, rfl, rfl⟩)
    obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff k E _ _ _ _).1 (f.map_rel ht2)
    have ha : a = bagVal f (D.vc c') :=
      eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha0.symm.trans (hbagVal_eq f (D.vc c'))))).2
    subst ha
    have hcomp : d ∘ D.relIdx hr c' = bagVal f (D.vc c') ∘ D.cbagIdx hr c' :=
      eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hd1.symm.trans ha1))).2
    have hgu : g ∘ u = d := funext fun i ↦ by
      have hqi : u i ∈ c'.varFinset := c'.tuple_mem_varFinset i
      let r := posInSet c'.varFinset (D.cbag_pos c') (D.cbag_le hr c') (u i) hqi
      have hri : u (D.relIdx hr c' r) = u i := by
        change c'.tuple (D.relIdx hr c' r) = u i
        rw [D.tuple_relIdx hr c' r, enumSet_posInSet]
      let i' : Fin (σ.arity R) := D.relIdx hr c' r
      let S₃ : Finset (Fin (σ.arity R)) := {i, i'}
      let t3 : Fin 1 → D.Vert := ![.inr c']
      have ht3 : t3 ∈ T.rel (.relEq R S₃) :=
        (D.mem_toStarTree_relEq hr R S₃ t3).2 ⟨c', rfl, rfl, fun s hs s' hs' ↦ by
          simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hs hs'
          rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
          exacts [rfl, hri.symm, hri, rfl]⟩
      obtain ⟨d', hd', hd'0, hd'S⟩ :=
        (mem_starStruct_relEq_iff k E R S₃ _).1 (f.map_rel ht3)
      have hdd' : d' = d := congrArg Subtype.val
        (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hd'0.symm.trans hd0))).2)
      have hdi : d i = d i' := by
        rw [← hdd']
        exact hd'S i (Finset.mem_insert_self i _) i'
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self i'))
      rw [hdi]; change g (u i) = (d ∘ D.relIdx hr c') r; rw [hcomp]
      change g (u i) = bagVal f (D.vc c') (posInSet (D.bag (D.vc c')) _ _
        (enumSet c'.varFinset _ _ r) _)
      rw [hg (D.vc c') (u i) (D.hvc c' hqi)]; congr 1; simp only [r, enumSet_posInSet]
    refine ⟨hgu.symm ▸ hd, ?_⟩
    have hfc' : f (.inr c') = .inr (Constraint.mk R d hd) := hd0
    exact hfc'.trans (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext hgu.symm))))
  let fromStar : RelHom T (starStruct k E) → RelHom D.Q E := fun f ↦
    let g : γ → δ := fun q ↦
      let v := (D.htd.cover_elem q).choose
      bagVal f v (posInSet (D.bag v) (D.hpos v) (D.hle v) q (D.htd.cover_elem q).choose_spec)
    { toFun := g
      map_rel' := fun R u hu ↦ (hcrel_eq f (Constraint.mk R u hu) g (fun v q hq ↦
        hbag_agree f _ v q (D.htd.cover_elem q).choose_spec hq)).1 }
  refine
    { toFun := toStar
      invFun := fromStar
      left_inv := fun g ↦ by
        ext q
        let v := (D.htd.cover_elem q).choose
        have hqv : q ∈ D.bag v := (D.htd.cover_elem q).choose_spec
        have hbv : bagVal (toStar g) v = g ∘ enumSet (D.bag v) (D.hpos v) (D.hle v) :=
          (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hbagVal_eq (toStar g) v))).2).symm
        change bagVal (toStar g) v (posInSet (D.bag v) (D.hpos v) (D.hle v) q hqv) = g q
        rw [hbv]; exact congrArg g (enumSet_posInSet (D.bag v) (D.hpos v) (D.hle v) q hqv)
      right_inv := fun f ↦ by
        have hg_bag : ∀ (v : V) (q : γ) (hq : q ∈ D.bag v),
            fromStar f q = bagVal f v (posInSet (D.bag v) (D.hpos v) (D.hle v) q hq) := fun v q hq ↦
          hbag_agree f _ v q (D.htd.cover_elem q).choose_spec hq
        have hbag_fun : ∀ v : V,
            (fromStar f : γ → δ) ∘ enumSet (D.bag v) (D.hpos v) (D.hle v) = bagVal f v := fun v ↦
          funext fun i ↦ by
            change fromStar f (enumSet (D.bag v) (D.hpos v) (D.hle v) i) = bagVal f v i
            rw [hg_bag v _ (enumSet_mem _ _ _ i), posInSet_enumSet]
        ext x
        rcases x with ((v | e) | c) | c
        · change Sum.inl ⟨D.bagJ v, (fromStar f : γ → δ) ∘ enumSet (D.bag v) _ _⟩ =
            f (.inl (.inl (.inl v)))
          rw [hbag_fun v, hbagVal_eq f v]
        · rcases e with ⟨e₀, he₀⟩
          induction e₀ using Sym2.ind with
          | _ u w =>
            let e' : D.G.edgeSet := ⟨s(u, w), he₀⟩
            let t : Fin 2 → D.Vert := ![.inl (.inl (.inl u)), .inl (.inl (.inr e'))]
            have ht : t ∈ T.rel (.tupProj (D.bagJ u) (D.edgeJ e')
                (D.edgeIdx u e' (Sym2.mem_mk_left u w))) :=
              (D.mem_toStarTree_tupProj hr _ _ _ t).2
                (Or.inl ⟨u, e', Sym2.mem_mk_left u w, rfl, rfl, rfl⟩)
            obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff k E _ _ _ _).1 (f.map_rel ht)
            have ha : a = bagVal f u :=
              eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha0.symm.trans (hbagVal_eq f u)))).2
            subst ha
            have hf1 : f (.inl (.inl (.inr e'))) =
                .inl ⟨D.edgeJ e', bagVal f u ∘ D.edgeIdx u e' (Sym2.mem_mk_left u w)⟩ := ha1
            change Sum.inl ⟨D.edgeJ e', (fromStar f : γ → δ) ∘ enumSet (D.edgeBag e') _ _⟩ =
              f (.inl (.inl (.inr e')))
            rw [hf1]; congr 2
            rw [← enumSet_comp_subSetIdx (D.hpos u) (D.hle u) (D.edgeBag_pos e') (D.edgeBag_le e')
              (D.edgeBag_sub e' u (Sym2.mem_mk_left u w)), ← Function.comp_assoc, hbag_fun u]; rfl
        · let t : Fin 2 → D.Vert := ![.inl (.inl (.inl (D.vc c))), .inl (.inr c)]
          have ht : t ∈ T.rel (.tupProj (D.bagJ (D.vc c)) (D.cbagJ hr c) (D.cbagIdx hr c)) :=
            (D.mem_toStarTree_tupProj hr _ _ _ t).2 (Or.inr ⟨c, rfl, rfl, rfl⟩)
          obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff k E _ _ _ _).1 (f.map_rel ht)
          have ha : a = bagVal f (D.vc c) :=
            eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha0.symm.trans (hbagVal_eq f (D.vc c))))).2
          subst ha
          have hf1 : f (.inl (.inr c)) =
              .inl ⟨D.cbagJ hr c, bagVal f (D.vc c) ∘ D.cbagIdx hr c⟩ := ha1
          change Sum.inl ⟨D.cbagJ hr c, (fromStar f : γ → δ) ∘ enumSet c.varFinset _ _⟩ =
            f (.inl (.inr c))
          rw [hf1]; congr 2
          rw [← enumSet_comp_subSetIdx (D.hpos (D.vc c)) (D.hle (D.vc c)) (D.cbag_pos c)
            (D.cbag_le hr c) (D.hvc c), ← Function.comp_assoc, hbag_fun (D.vc c)]; rfl
        · obtain ⟨_, hfc⟩ := hcrel_eq f c (fromStar f) hg_bag
          change Sum.inr ((fromStar f).mapConstraint c) = f (.inr c)
          rw [hfc]; rfl }

private lemma homCount_eq_prod_components {σ : RelSig.{u}} {n m : ℕ}
    (Q : RelStruct σ (Fin n)) (G : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n))
    (htd : IsTreeDecomposition Q G (fun v ↦ (bag v : Set (Fin n))))
    (G' : SimpleGraph (Fin m))
    (compOf : Fin n → G'.ConnectedComponent)
    (hcomp_eq : ∀ (q : Fin n) (v : Fin m), q ∈ bag v → G'.connectedComponentMk v = compOf q)
    (QC : ∀ C : G'.ConnectedComponent, RelStruct σ {q : Fin n // compOf q = C})
    (hmem_QC : ∀ (C : G'.ConnectedComponent) (R : σ.Rel)
      (u : Fin (σ.arity R) → {q : Fin n // compOf q = C}),
      u ∈ (QC C).rel R ↔ (fun i ↦ (u i).1) ∈ Q.rel R)
    {δ : Type*} [Finite δ] (D : RelStruct σ δ) :
    homCount Q D = ∏ C : G'.ConnectedComponent, homCount (QC C) D := by
  cases nonempty_fintype δ
  classical
  simp_rw [homCount_eq_fintype_card]
  rw [← Fintype.card_pi]
  refine Fintype.card_congr
    { toFun := fun f C ↦
        { toFun := fun q ↦ f q.1
          map_rel' := fun R u hu ↦ f.map_rel ((hmem_QC C R u).1 hu) }
      invFun := fun g ↦
        { toFun := fun q ↦ g (compOf q) ⟨q, rfl⟩
          map_rel' := fun R u hu ↦ by
            let c : Constraint Q := Constraint.mk R u hu
            obtain ⟨v, hv⟩ := htd.cover_constraint c
            let C := G'.connectedComponentMk v
            have hall : ∀ i : Fin (σ.arity R), compOf (u i) = C := fun i ↦
              (hcomp_eq (u i) v (hv ⟨i, rfl⟩)).symm
            let uC : Fin (σ.arity R) → {q : Fin n // compOf q = C} := fun i ↦ ⟨u i, hall i⟩
            have hmap := (g C).map_rel ((hmem_QC C R uC).2 hu)
            have hfun : (fun i ↦ g (compOf (u i)) ⟨u i, rfl⟩) = fun i ↦ g C (uC i) :=
              funext fun i ↦ by
                have hEq : ∀ (C' : G'.ConnectedComponent) (h : compOf (u i) = C'),
                    g (compOf (u i)) ⟨u i, rfl⟩ = g C' ⟨u i, h⟩ := by
                  rintro C' rfl; rfl
                exact hEq C (hall i)
            change (fun i ↦ g (compOf (u i)) ⟨u i, rfl⟩) ∈ D.rel R
            rw [hfun]; exact hmap }
      left_inv := fun f ↦ by ext q; rfl
      right_inv := fun g ↦ by ext C ⟨q, hq⟩; subst hq; rfl }

/-- Reverse direction `(2) → (1)` of Claim 10 (`main.tex:1125-1152`). -/
private lemma star_ftree_to_treewidth_homCount {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β} {k : ℕ}
    (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (hT : ∀ (n : ℕ) (T : RelStruct (starSig σ k) (Fin n)), IsFTree T →
      homCount T (starStruct k A) = homCount T (starStruct k B))
    {n : ℕ} (Q : RelStruct σ (Fin n)) (hQ : HasTreewidthLt Q k) :
    homCount Q A = homCount Q B := by
  classical
  rw [hasTreewidthLt_iff] at hQ
  rcases hQ with ⟨m, G, bag, htd, hcard⟩
  let G' : SimpleGraph (Fin m) :=
    { Adj := fun u v ↦ G.Adj u v ∧ (bag u ∩ bag v).Nonempty
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Finset.inter_comm]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
  have hG'_le : G' ≤ G := fun _ _ h ↦ h.1
  let compOf : Fin n → G'.ConnectedComponent := fun q ↦
    G'.connectedComponentMk (htd.cover_elem q).choose
  have hcomp_eq : ∀ (q : Fin n) (v : Fin m), q ∈ bag v →
      G'.connectedComponentMk v = compOf q := by
    intro q v hqv
    have hwalk : ∀ {a b : Fin m} (pw : G.Walk a b),
        (∀ z ∈ pw.support, q ∈ bag z) → G'.Reachable a b := by
      intro a b pw
      induction pw with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj rest ih =>
        intro hm
        have hx : q ∈ bag x := hm x (List.mem_cons_self ..)
        have hy : q ∈ bag y := hm y (List.mem_cons_of_mem _ rest.start_mem_support)
        have hadj' : G'.Adj x y := ⟨hadj, ⟨q, Finset.mem_inter.2 ⟨hx, hy⟩⟩⟩
        exact (SimpleGraph.Adj.reachable hadj').trans
          (ih (fun t ht ↦ hm t (List.mem_cons_of_mem _ ht)))
    obtain ⟨w⟩ := htd.isTree.connected v (htd.cover_elem q).choose
    let p := w.toPath
    have hreach : G'.Reachable v (htd.cover_elem q).choose :=
      hwalk p.1 (fun z hz ↦ htd.running_intersection hqv (htd.cover_elem q).choose_spec p.2 hz)
    exact SimpleGraph.ConnectedComponent.eq.2 hreach
  let QC : ∀ C : G'.ConnectedComponent, RelStruct σ {q : Fin n // compOf q = C} := fun C ↦
    { rel := fun R ↦ @Finset.filter (Fin (σ.arity R) → {q : Fin n // compOf q = C})
        (fun u ↦ (fun i ↦ (u i).1) ∈ Q.rel R) (Classical.decPred _) Finset.univ }
  have hmem_QC : ∀ (C : G'.ConnectedComponent) (R : σ.Rel)
      (u : Fin (σ.arity R) → {q : Fin n // compOf q = C}),
      u ∈ (QC C).rel R ↔ (fun i ↦ (u i).1) ∈ Q.rel R := fun C R u ↦
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ u))
  rw [homCount_eq_prod_components Q G bag htd G' compOf hcomp_eq QC hmem_QC A,
    homCount_eq_prod_components Q G bag htd G' compOf hcomp_eq QC hmem_QC B]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  by_cases hCempty : IsEmpty {q : Fin n // compOf q = C}
  · rw [homCount_empty_univ (QC C) A, homCount_empty_univ (QC C) B]
  · rw [not_isEmpty_iff] at hCempty
    obtain ⟨⟨q₀, hq₀⟩⟩ := hCempty
    let VC := {v : Fin m // G'.connectedComponentMk v = C}
    let GC : SimpleGraph VC :=
      { Adj := fun u v ↦ G'.Adj u.1 v.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ G'.loopless.irrefl u.1 h⟩ }
    have hGC : GC.IsTree := by
      have hv₀ : G'.connectedComponentMk (htd.cover_elem q₀).choose = C := hq₀
      refine ⟨@SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_) ⟨⟨_, hv₀⟩⟩, fun v c hc ↦ ?_⟩
      · have hreach : G'.Reachable u.1 v.1 :=
          SimpleGraph.ConnectedComponent.eq.1 (u.2.trans v.2.symm)
        obtain ⟨w⟩ := hreach
        have hlift : ∀ {x y : Fin m} (wx : G'.Walk x y)
            (hx : G'.connectedComponentMk x = C) (hy : G'.connectedComponentMk y = C),
            GC.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y wx hx hy
          induction wx with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b z hadj rest ih =>
            have hb : G'.connectedComponentMk b = C :=
              (SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable hadj).symm).trans hx
            exact (SimpleGraph.Adj.reachable (G := GC) hadj).trans (ih hb hy)
        exact hlift w u.2 v.2
      · let cG : G.Walk v.1 v.1 := c.map { toFun := Subtype.val, map_rel' := fun h ↦ hG'_le h }
        exact htd.isTree.isAcyclic cG (hc.map Subtype.val_injective)
    have hbag_pos : ∀ v : VC, 0 < (bag v.1).card := fun v ↦ by
      let v₀ : VC := ⟨(htd.cover_elem q₀).choose, hq₀⟩
      by_cases heq : v.1 = v₀.1
      · rw [heq]; exact Finset.card_pos.2 ⟨q₀, (htd.cover_elem q₀).choose_spec⟩
      · obtain ⟨w⟩ := hGC.connected v v₀
        generalize hu : v₀ = u at w
        cases w with
        | nil => exact (heq (congrArg Subtype.val hu.symm)).elim
        | @cons _ u' _ hadj _ =>
          obtain ⟨q, hq⟩ := hadj.2
          exact Finset.card_pos.2 ⟨q, (Finset.mem_inter.1 hq).1⟩
    let bagC : VC → Finset {q : Fin n // compOf q = C} := fun v ↦
      Finset.univ.filter fun q ↦ q.1 ∈ bag v.1
    have hbagC_card : ∀ v : VC, (bagC v).card = (bag v.1).card := fun v ↦ by
      refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ (Finset.mem_filter.1 hq).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ?_)
      have hqc : compOf q = C := (hcomp_eq q v.1 hq).symm.trans v.2
      exact ⟨⟨q, hqc⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
    have htdC : IsTreeDecomposition (QC C) GC (fun v ↦ (bagC v : Set _)) := by
      refine ⟨hGC, fun ⟨q, hq⟩ ↦ ?_, fun c ↦ ?_, fun u v ⟨q, hq⟩ hu hv p hp w hw ↦ ?_⟩
      · exact ⟨⟨(htd.cover_elem q).choose, hq⟩,
          Finset.mem_coe.2
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, (htd.cover_elem q).choose_spec⟩)⟩
      · let cQ : Constraint Q :=
          Constraint.mk c.sym (fun i ↦ (c.tuple i).1) ((hmem_QC C c.sym c.tuple).1 c.2.2)
        obtain ⟨v, hv⟩ := htd.cover_constraint cQ
        have hvC : G'.connectedComponentMk v = C := by
          let i₀ : Fin (σ.arity c.sym) := ⟨0, σ.arity_pos c.sym⟩
          exact (hcomp_eq (c.tuple i₀).1 v (hv ⟨i₀, rfl⟩)).trans (c.tuple i₀).2
        refine ⟨⟨v, hvC⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv ⟨i, rfl⟩⟩)
      · have hu' : q ∈ (bag u.1 : Set (Fin n)) := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
        have hv' : q ∈ (bag v.1 : Set (Fin n)) := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
        let pG : G.Walk u.1 v.1 := p.map { toFun := Subtype.val, map_rel' := fun h ↦ hG'_le h }
        have hpG : pG.IsPath := hp.map Subtype.val_injective
        have hwG : w.1 ∈ pG.support := by
          rw [SimpleGraph.Walk.support_map]
          exact List.mem_map.2 ⟨w, hw, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, htd.running_intersection hu' hv' hpG hwG⟩)
    have hedgeC : ∀ {u v : VC}, GC.Adj u v → (bagC u ∩ bagC v).Nonempty := fun {u v} hadj ↦ by
      obtain ⟨q, hq⟩ := hadj.2
      obtain ⟨hqu, hqv⟩ := Finset.mem_inter.1 hq
      have hqc : compOf q = C := (hcomp_eq q u.1 hqu).symm.trans u.2
      exact ⟨⟨q, hqc⟩, Finset.mem_inter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hqu⟩,
         Finset.mem_filter.2 ⟨Finset.mem_univ _, hqv⟩⟩⟩
    let D : NiceTD σ k {q : Fin n // compOf q = C} VC :=
      { Q := QC C
        G := GC
        bag := bagC
        htd := htdC
        hpos := fun v ↦ by rw [hbagC_card v]; exact hbag_pos v
        hle := fun v ↦ by rw [hbagC_card v]; exact hcard v.1
        hedge := hedgeC }
    let T_raw := D.toStarTree hr
    let eFin : D.Vert ≃ Fin (Fintype.card D.Vert) := Fintype.equivFin D.Vert
    let T_fin := T_raw.comapEquiv eFin.symm
    let isoT : RelIso T_raw T_fin := (RelStruct.comapEquivIso T_raw eFin.symm).symm
    have hFT_fin : IsFTree T_fin := isFTree_of_relIso isoT (D.toStarTree_isFTree hr)
    let reflA : RelIso (starStruct k A) (starStruct k A) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := fun _ _ ↦ Iff.rfl }
    let reflB : RelIso (starStruct k B) (starStruct k B) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := fun _ _ ↦ Iff.rfl }
    rw [← D.homCount_toStarTree hr A, ← D.homCount_toStarTree hr B,
      homCount_congr isoT reflA, homCount_congr isoT reflB]
    exact hT _ T_fin hFT_fin

/-! ### Main results: Claim 10 and Lemma `le:homTreewidth` -/

/-- Claim 10 (`main.tex:1074-1080`): when `1 ≤ k` and every relation in `σ` has arity at most `k`,
two finite `σ`-structures `A` and `B` have equal homomorphism counts from all finite `σ`-structures
of treewidth `< k` if and only if `A*_k` and `B*_k` have equal homomorphism counts from all finite
`σ*_k`-ftrees. -/
theorem homCount_treewidth_iff_star_ftree {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (A : RelStruct σ α) (B : RelStruct σ β) :
    (∀ (n : ℕ) (Q : RelStruct σ (Fin n)), HasTreewidthLt Q k → homCount Q A = homCount Q B) ↔
      (∀ (n : ℕ) (T : RelStruct (starSig σ k) (Fin n)), IsFTree T →
        homCount T (starStruct k A) = homCount T (starStruct k B)) :=
  ⟨fun hQ _ T hT ↦ ftree_to_treewidth_homCount hk hr hQ T hT,
   fun hT _ Q hQ ↦ star_ftree_to_treewidth_homCount hr hT Q hQ⟩

/-- Lemma `le:homTreewidth` (`main.tex:358-365`): when `1 ≤ k` and every relation in `σ` has arity
at most `k`, two finite `σ`-structures `A` and `B` satisfy `WLEquiv k A B` if and only if
`homCount Q A = homCount Q B` for every finite `σ`-structure `Q` of treewidth strictly less than
`k`. -/
theorem wlEquiv_iff_homCount_treewidth {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (A : RelStruct σ α) (B : RelStruct σ β) :
    WLEquiv k A B ↔
      ∀ (n : ℕ) (Q : RelStruct σ (Fin n)), HasTreewidthLt Q k → homCount Q A = homCount Q B := by
  have hdig := theorem_digraph (starStruct k A) (starStruct k B)
  rw [wlEquiv_iff, hdig.2.1, hdig.2.2, homCount_treewidth_iff_star_ftree hk hr A B]

end Papers.arxiv_2107_02956
