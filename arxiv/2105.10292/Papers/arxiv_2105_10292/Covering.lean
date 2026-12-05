module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, Roderick Bloem,
   "Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines",
   arXiv:2105.10292, https://arxiv.org/abs/2105.10292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.HornSAT
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.Horn
public import Papers.arxiv_2105_10292.Machines
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange

/-!
# Compatibility, Closed Covers, and SAT/Horn-SAT Encodings for Observation Machines

This module formalizes Section 4.1 ("Reduction to a Covering Problem" and "Obtaining a Minimal
Replacement") and Appendices A, B, and C of Larrauri and Bloem, *Minimization and Synthesis of the
Tail in Sequential Compositions of Mealy Machines* (`arXiv:2105.10292`):

- State compatibility $\sim$, compatible sets, and incompatibility at depth $k$, together with
  **Lemma 1** (`\label{lem:compat_2}`, `main.tex:726-734`).
- Closed covers of compatibles and **Theorem 1** (`\label{thm:cover_reduction}`,
  `main.tex:756-809` and Appendix B `\label{ann:covering}`): equivalence between `n`-implementations
  and closed covers of compatibles of size at most `n`, plus the incompatibility-clique lower bound.
- **Appendix A** (`\label{ann:graph}`, `main.tex:1363-1395`): Horn CNF encoding of the
  incompatibility relation, verified via `Cslib.Complexity.HornSAT.isLeast_assignment`.
- **Appendix C** (`\label{ann:minim_cnf}`, `main.tex:1412-1449`): CNF encoding of closed covers of
  size at most `n`, together with symmetry-breaking unit clauses from a clique of reachable pairwise
  incompatible states.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_10292

open Cslib.Logic.PL Cslib.Complexity

namespace ObservationMachine

variable {Y Z S : Type*}

/-! ## Compatibility and Lemma 1 -/

/-- Two states `s₁, s₂` of an OM `M` are **compatible** ($s_1 \sim s_2$) if all runs from `s₁`
and `s₂` over any common input word `w` produce identical outputs (`main.tex:713-715`). -/
@[expose]
def Compatible (M : ObservationMachine Y Z S) (s₁ s₂ : S) : Prop :=
  ∀ w z₁ z₂ t₁ t₂, M.HasRunFrom s₁ w z₁ t₁ → M.HasRunFrom s₂ w z₂ t₂ → z₁ = z₂

/-- A state `s` is reachable from `M.init` if some run from `M.init` ends at `s`. -/
@[expose]
def Reachable (M : ObservationMachine Y Z S) (s : S) : Prop :=
  ∃ w z, M.HasRunFrom M.init w z s

/-- Compatibility is symmetric (`main.tex:716`). -/
theorem Compatible.symm {M : ObservationMachine Y Z S} {s₁ s₂ : S} (h : M.Compatible s₁ s₂) :
    M.Compatible s₂ s₁ :=
  fun w z₁ z₂ t₁ t₂ h₁ h₂ => (h w z₂ z₁ t₂ t₁ h₂ h₁).symm

/-- Every reachable state of a consistent OM is compatible with itself (`main.tex:716`). -/
theorem Compatible.refl_of_reachable {M : ObservationMachine Y Z S} (hM : M.IsConsistent)
    {s : S} (hs : M.Reachable s) : M.Compatible s s := by
  rcases hs with ⟨u, z₀, hreach⟩
  exact fun w _ _ _ _ h₁ h₂ => hM.unique_from_reachable hreach h₁ h₂

/-- Compatibility is preserved forward along transitions. -/
theorem Compatible.step {M : ObservationMachine Y Z S} {s₁ s₂ t₁ t₂ : S} {y : Y}
    (h : M.Compatible s₁ s₂) (h₁ : t₁ ∈ M.delta s₁ y) (h₂ : t₂ ∈ M.delta s₂ y) :
    M.Compatible t₁ t₂ := by
  intro w z₁ z₂ u₁ u₂ hr₁ hr₂
  obtain ⟨o₁, ho₁⟩ := M.out_isSome_of_mem_delta h₁
  obtain ⟨o₂, ho₂⟩ := M.out_isSome_of_mem_delta h₂
  have heq := h (y :: w) (o₁ :: z₁) (o₂ :: z₂) u₁ u₂
    (HasRunFrom.cons ho₁ h₁ hr₁) (HasRunFrom.cons ho₂ h₂ hr₂)
  exact (List.cons.inj heq).2

/-- Compatible states agree on single-letter defined outputs. -/
theorem Compatible.out_eq {M : ObservationMachine Y Z S} {s₁ s₂ : S} {y : Y} {z₁ z₂ : Z}
    (h : M.Compatible s₁ s₂) (h₁ : M.out s₁ y = some z₁) (h₂ : M.out s₂ y = some z₂) :
    z₁ = z₂ := by
  obtain ⟨t₁, ht₁⟩ := M.delta_nonempty s₁ y z₁ h₁
  obtain ⟨t₂, ht₂⟩ := M.delta_nonempty s₂ y z₂ h₂
  have heq := h [y] [z₁] [z₂] t₁ t₂
    (HasRunFrom.cons h₁ ht₁ (HasRunFrom.nil t₁))
    (HasRunFrom.cons h₂ ht₂ (HasRunFrom.nil t₂))
  exact (List.cons.inj heq).1

/-- A set of states `Q` is a **compatible** if all its states are pairwise compatible
(`main.tex:717-719`). -/
@[expose]
def IsCompatibleSet (M : ObservationMachine Y Z S) (Q : Set S) : Prop :=
  ∀ s₁ ∈ Q, ∀ s₂ ∈ Q, M.Compatible s₁ s₂

/-- `Q` admits a distinguishing input word of length `k`. -/
@[expose]
def HasDistinguishingWord (M : ObservationMachine Y Z S) (Q : Set S) (k : ℕ) : Prop :=
  ∃ s₁ ∈ Q, ∃ s₂ ∈ Q, ∃ w z₁ z₂ t₁ t₂,
    w.length = k ∧ M.HasRunFrom s₁ w z₁ t₁ ∧ M.HasRunFrom s₂ w z₂ t₂ ∧ z₁ ≠ z₂

/-- `Q` is **incompatible at depth `k`** if `k` is the length of a shortest distinguishing word for
two states in `Q` (`main.tex:719-724`). -/
@[expose]
def IncompatibleAtDepth (M : ObservationMachine Y Z S) (Q : Set S) (k : ℕ) : Prop :=
  M.HasDistinguishingWord Q k ∧ ∀ j < k, ¬ M.HasDistinguishingWord Q j

/-- No set of states has a distinguishing word of length `0`. -/
theorem not_hasDistinguishingWord_zero (M : ObservationMachine Y Z S) (Q : Set S) :
    ¬ M.HasDistinguishingWord Q 0 := by
  rintro ⟨_, _, _, _, w, z₁, z₂, _, _, hlen, h₁, h₂, hne⟩
  cases w with
  | nil =>
    cases h₁
    cases h₂
    exact hne rfl
  | cons _ _ => simp at hlen

/-- **Lemma 1, Part (1)** (`\label{lem:compat_2}`, `main.tex:726-731`): `Q` is incompatible at
depth `1` if and only if some `s₁, s₂ ∈ Q` have a defined input `y` with
$\lambda_M(s_1, y) \neq \lambda_M(s_2, y)$. -/
theorem incompatibleAtDepth_one_iff (M : ObservationMachine Y Z S) (Q : Set S) :
    M.IncompatibleAtDepth Q 1 ↔
      ∃ s₁ ∈ Q, ∃ s₂ ∈ Q, ∃ y z₁ z₂,
        M.out s₁ y = some z₁ ∧ M.out s₂ y = some z₂ ∧ z₁ ≠ z₂ := by
  constructor
  · rintro ⟨⟨s₁, hs₁, s₂, hs₂, w, z₁, z₂, t₁, t₂, hlen, hr₁, hr₂, hne⟩, _⟩
    cases w with
    | nil => simp at hlen
    | cons y ys =>
      cases ys with
      | nil =>
        cases hr₁ with
        | cons ho₁ _ hrest₁ =>
          cases hrest₁
          cases hr₂ with
          | cons ho₂ _ hrest₂ =>
            cases hrest₂
            exact ⟨s₁, hs₁, s₂, hs₂, y, _, _, ho₁, ho₂, fun h => hne (congrArg (fun z => [z]) h)⟩
      | cons _ _ => simp at hlen
  · rintro ⟨s₁, hs₁, s₂, hs₂, y, z₁, z₂, ho₁, ho₂, hne⟩
    refine ⟨?_, fun j hj => ?_⟩
    · obtain ⟨t₁, ht₁⟩ := M.delta_nonempty s₁ y z₁ ho₁
      obtain ⟨t₂, ht₂⟩ := M.delta_nonempty s₂ y z₂ ho₂
      refine ⟨s₁, hs₁, s₂, hs₂, [y], [z₁], [z₂], t₁, t₂, rfl,
        HasRunFrom.cons ho₁ ht₁ (HasRunFrom.nil t₁),
        HasRunFrom.cons ho₂ ht₂ (HasRunFrom.nil t₂), fun h => hne (List.cons.inj h).1⟩
    · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact M.not_hasDistinguishingWord_zero Q

/-- **Lemma 1, Part (2)** (`\label{lem:compat_2}`, `main.tex:732-734`): if `Q` is incompatible at
depth `i > 1`, then $\Delta_M(Q, y)$ is incompatible at depth `i - 1` for some `y ∈ Y`. -/
theorem incompatibleAtDepth_step (M : ObservationMachine Y Z S) (Q : Set S) {i : ℕ}
    (hi : 1 < i) (hQ : M.IncompatibleAtDepth Q i) :
    ∃ y : Y, M.IncompatibleAtDepth (M.deltaSet Q y) (i - 1) := by
  rcases hQ with ⟨⟨s₁, hs₁, s₂, hs₂, w, z₁, z₂, t₁, t₂, hlen, hr₁, hr₂, hne⟩, hmin⟩
  cases w with
  | nil =>
    simp only [List.length_nil] at hlen
    omega
  | cons y ys =>
    cases hr₁ with
    | @cons _ s₁' _ _ o₁ _ zs₁ ho₁ hstep₁ hrest₁ =>
      cases hr₂ with
      | @cons _ s₂' _ _ o₂ _ zs₂ ho₂ hstep₂ hrest₂ =>
        have ho_eq : o₁ = o₂ := by
          by_contra hne_o
          have h1 : M.HasDistinguishingWord Q 1 :=
            ⟨s₁, hs₁, s₂, hs₂, [y], [o₁], [o₂], s₁', s₂', rfl,
              HasRunFrom.cons ho₁ hstep₁ (HasRunFrom.nil s₁'),
              HasRunFrom.cons ho₂ hstep₂ (HasRunFrom.nil s₂'),
              fun h => hne_o (List.cons.inj h).1⟩
          exact hmin 1 hi h1
        have hne_zs : zs₁ ≠ zs₂ := fun h => hne (by rw [ho_eq, h])
        refine ⟨y, ?_, fun j hj => ?_⟩
        · refine ⟨s₁', Set.mem_biUnion hs₁ hstep₁, s₂', Set.mem_biUnion hs₂ hstep₂,
            ys, zs₁, zs₂, t₁, t₂, ?_, hrest₁, hrest₂, hne_zs⟩
          simp only [List.length_cons] at hlen
          omega
        · rintro ⟨u₁, hu₁, u₂, hu₂, v, w₁, w₂, e₁, e₂, hvlen, hv₁, hv₂, hvne⟩
          simp only [mem_deltaSet_iff] at hu₁ hu₂
          rcases hu₁ with ⟨p₁, hp₁, hpu₁⟩
          rcases hu₂ with ⟨p₂, hp₂, hpu₂⟩
          obtain ⟨q₁, hq₁⟩ := M.out_isSome_of_mem_delta hpu₁
          obtain ⟨q₂, hq₂⟩ := M.out_isSome_of_mem_delta hpu₂
          have hshort : M.HasDistinguishingWord Q (j + 1) :=
            ⟨p₁, hp₁, p₂, hp₂, y :: v, q₁ :: w₁, q₂ :: w₂, e₁, e₂, by simp [hvlen],
              HasRunFrom.cons hq₁ hpu₁ hv₁, HasRunFrom.cons hq₂ hpu₂ hv₂,
              fun h => hvne (List.cons.inj h).2⟩
          exact hmin (j + 1) (by omega) hshort

/-! ## Closed Covers of Compatibles and Theorem 1 -/

/-- A finite family `F` of sets of states is a **closed cover of compatibles over `M`** if every
`C ∈ F` is a compatible, some `C ∈ F` contains `M.init`, and `F` is closed under $\Delta_M(\cdot,
y)$ (`main.tex:746-750`). -/
@[expose]
def IsClosedCover (M : ObservationMachine Y Z S) (F : Finset (Set S)) : Prop :=
  (∀ C ∈ F, M.IsCompatibleSet C) ∧
  (∃ C ∈ F, M.init ∈ C) ∧
  (∀ C ∈ F, ∀ y : Y, ∃ C' ∈ F, M.deltaSet C y ⊆ C')

/-- Every reachable state of `M` belongs to at least one compatible in any closed cover `F`. -/
theorem IsClosedCover.covers_reachable {M : ObservationMachine Y Z S} {F : Finset (Set S)}
    (hF : M.IsClosedCover F) {s : S} (hs : M.Reachable s) : ∃ C ∈ F, s ∈ C := by
  rcases hs with ⟨w, z, hrun⟩
  suffices h : ∀ (u : S) (w : List Y) (z : List Z) (t : S),
      M.HasRunFrom u w z t → (∃ C ∈ F, u ∈ C) → ∃ C ∈ F, t ∈ C from
    h M.init w z s hrun hF.2.1
  intro u w z t hrun
  induction hrun with
  | nil _ => exact id
  | @cons a a' b y o ys zs _ hstep _ ih =>
    rintro ⟨C, hCF, haC⟩
    obtain ⟨C', hC'F, hsub⟩ := hF.2.2 C hCF y
    exact ih ⟨C', hC'F, hsub (Set.mem_biUnion haC hstep)⟩

/-- **Clique lower bound** (`main.tex:861-866`): any clique `Cl` of reachable pairwise-incompatible
states gives a lower bound `Cl.card ≤ F.card` on every closed cover of compatibles `F`. -/
theorem IsClosedCover.card_ge_of_clique {M : ObservationMachine Y Z S} {F : Finset (Set S)}
    (hF : M.IsClosedCover F) {Cl : Finset S}
    (hreach : ∀ s ∈ Cl, M.Reachable s)
    (hclique : (Cl : Set S).Pairwise (fun s₁ s₂ => ¬ M.Compatible s₁ s₂)) :
    Cl.card ≤ F.card := by
  classical
  have hex : ∀ s : Cl, ∃ C ∈ F, (s : S) ∈ C :=
    fun s => hF.covers_reachable (hreach s.1 s.2)
  let f : Cl → F := fun s => ⟨(hex s).choose, (hex s).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    by_contra hne
    have hne' : (s₁ : S) ≠ (s₂ : S) := fun h => hne (Subtype.ext h)
    have hmem₁ : (s₁ : S) ∈ (f s₁).1 := (hex s₁).choose_spec.2
    have hmem₂ : (s₂ : S) ∈ (f s₁).1 := heq ▸ (hex s₂).choose_spec.2
    have hcompat : M.Compatible s₁.1 s₂.1 := hF.1 (f s₁).1 (f s₁).2 s₁.1 hmem₁ s₂.1 hmem₂
    exact hclique s₁.2 s₂.2 hne' hcompat
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj

/-- **Theorem 1, Part (1)** (`\label{thm:cover_reduction}`, `main.tex:762-764`): given an
implementation `N` of `M`, there is a closed cover of compatibles `F` over `M` with
$|F| \le |S_N|$. -/
theorem exists_closedCover_of_implements {S_N : Type*} [Fintype S_N]
    (M : ObservationMachine Y Z S) (N : MealyMachine Y Z S_N) (himp : M.Implements N) :
    ∃ F : Finset (Set S), M.IsClosedCover F ∧ F.card ≤ Fintype.card S_N := by
  classical
  let Q : S_N → Set S := fun sN =>
    { sM | ∃ w z, N.evalDelta w = sN ∧ M.HasRunFrom M.init w z sM }
  let F : Finset (Set S) := Finset.univ.image Q
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro C hCF s₁ hs₁ s₂ hs₂ w z₁ z₂ t₁ t₂ hr₁ hr₂
    obtain ⟨sN, _, rfl⟩ := Finset.mem_image.mp hCF
    rcases hs₁ with ⟨u₁, o₁, hN₁, hM₁⟩
    rcases hs₂ with ⟨u₂, o₂, hN₂, hM₂⟩
    have h₁ := himp (u₁ ++ w) (o₁ ++ z₁) t₁ (hM₁.append hr₁)
    have h₂ := himp (u₂ ++ w) (o₂ ++ z₂) t₂ (hM₂.append hr₂)
    have hp₁ := himp u₁ o₁ s₁ hM₁
    have hp₂ := himp u₂ o₂ s₂ hM₂
    rw [N.evalLambda_append, hp₁, hN₁] at h₁
    rw [N.evalLambda_append, hp₂, hN₂] at h₂
    have hz₁ : N.evalLambdaFrom sN w = z₁ := List.append_cancel_left h₁
    have hz₂ : N.evalLambdaFrom sN w = z₂ := List.append_cancel_left h₂
    exact hz₁.symm.trans hz₂
  · refine ⟨Q N.init, Finset.mem_image.mpr ⟨N.init, Finset.mem_univ _, rfl⟩, ?_⟩
    exact ⟨[], [], rfl, HasRunFrom.nil M.init⟩
  · intro C hCF y
    obtain ⟨sN, _, rfl⟩ := Finset.mem_image.mp hCF
    refine ⟨Q (N.delta sN y), Finset.mem_image.mpr ⟨N.delta sN y, Finset.mem_univ _, rfl⟩, ?_⟩
    intro t ht
    simp only [mem_deltaSet_iff] at ht
    rcases ht with ⟨s, ⟨u, o, hNu, hMu⟩, hstep⟩
    obtain ⟨oy, hoy⟩ := M.out_isSome_of_mem_delta hstep
    refine ⟨u ++ [y], o ++ [oy], ?_, hMu.append (HasRunFrom.cons hoy hstep (HasRunFrom.nil t))⟩
    rw [N.evalDelta_append, hNu]
    rfl
  · exact Finset.card_image_le.trans (by simp)

/-- **Theorem 1, Part (2)** (`\label{thm:cover_reduction}`, `main.tex:764-766`, and Appendix B
`\label{ann:covering}`): given a closed cover of compatibles `F` over `M` (and nonempty output
alphabet `Z`), there is an implementation `N` of `M` with state space `F` (so $|S_N| = |F|$). -/
theorem exists_implements_of_closedCover [Nonempty Z]
    (M : ObservationMachine Y Z S) (F : Finset (Set S)) (hF : M.IsClosedCover F) :
    ∃ N : MealyMachine Y Z { C // C ∈ F }, M.Implements N := by
  classical
  let initC : { C // C ∈ F } := ⟨hF.2.1.choose, hF.2.1.choose_spec.1⟩
  let deltaF : { C // C ∈ F } → Y → { C // C ∈ F } := fun C y =>
    ⟨(hF.2.2 C.1 C.2 y).choose, (hF.2.2 C.1 C.2 y).choose_spec.1⟩
  let lambdaF : { C // C ∈ F } → Y → Z := fun C y =>
    if h : ∃ s ∈ C.1, ∃ z, M.out s y = some z then
      h.choose_spec.2.choose
    else
      Classical.arbitrary Z
  let N : MealyMachine Y Z { C // C ∈ F } := ⟨deltaF, lambdaF, initC⟩
  refine ⟨N, ?_⟩
  -- Appendix B: along any run, the OM state stays inside the cover state.
  have hinv : ∀ (w : List Y) (s t : S) (z : List Z) (C : { C // C ∈ F }),
      M.HasRunFrom s w z t → s ∈ C.1 → N.evalLambdaFrom C w = z := by
    intro w
    induction w with
    | nil =>
      intro s t z C hrun _
      cases hrun
      rfl
    | cons y ys ih =>
      intro s t z C hrun hsC
      cases hrun with
      | @cons _ s' _ _ oy _ zs hoy hstep hrest =>
        have hex : ∃ u ∈ C.1, ∃ o, M.out u y = some o := ⟨s, hsC, oy, hoy⟩
        have hlam : N.lambda C y = oy := by
          change lambdaF C y = oy
          simp only [lambdaF, hex, ↓reduceDIte]
          have huC : hex.choose ∈ C.1 := hex.choose_spec.1
          have hou : M.out hex.choose y = some hex.choose_spec.2.choose :=
            hex.choose_spec.2.choose_spec
          exact (hF.1 C.1 C.2 hex.choose huC s hsC).out_eq hou hoy
        have hs'C : s' ∈ (N.delta C y).1 :=
          (hF.2.2 C.1 C.2 y).choose_spec.2 (Set.mem_biUnion hsC hstep)
        rw [MealyMachine.evalLambdaFrom_cons, hlam, ih s' t zs (N.delta C y) hrest hs'C]
  intro w z t hrun
  exact hinv w M.init t z initC hrun hF.2.1.choose_spec.2

/-- Exact equivalence between `n`-implementability and existence of a closed cover of size `≤ n`
(combining both directions of **Theorem 1**). -/
theorem isNImplementable_iff_exists_closedCover [Nonempty Z]
    (M : ObservationMachine Y Z S) (n : ℕ) :
    M.IsNImplementable n ↔ ∃ F : Finset (Set S), M.IsClosedCover F ∧ F.card ≤ n := by
  constructor
  · rintro ⟨m, N, hm, himp⟩
    obtain ⟨F, hF, hcard⟩ := M.exists_closedCover_of_implements N himp
    exact ⟨F, hF, hcard.trans (by simpa using hm)⟩
  · rintro ⟨F, hF, hcard⟩
    obtain ⟨N, himp⟩ := M.exists_implements_of_closedCover F hF
    exact (M.isNImplementable_iff_exists_fintype n).mpr
      ⟨{ C // C ∈ F }, inferInstance, N, by simpa [Fintype.card_coe] using hcard, himp⟩

/-! ## Appendix A: Horn CNF Encoding for Incompatibility -/

/-- Canonicalize an unordered pair of `Fin m` states into `(min, max)` with `i ≤ j`. -/
@[expose]
def orderedPair {m : ℕ} (i j : Fin m) : Fin m × Fin m :=
  if i ≤ j then (i, j) else (j, i)

theorem orderedPair_comm {m : ℕ} (i j : Fin m) :
    orderedPair i j = orderedPair j i := by
  unfold orderedPair
  by_cases h : i ≤ j
  · by_cases h' : j ≤ i
    · have heq : i = j := le_antisymm h h'
      subst heq
      simp
    · simp [h, h']
  · have h' : j ≤ i := le_of_not_ge h
    simp [h, h']

theorem orderedPair_of_le {m : ℕ} {i j : Fin m} (h : i ≤ j) :
    orderedPair i j = (i, j) := by
  simp [orderedPair, h]

/-- The Horn CNF encoding of the incompatibility relation over `M` (`main.tex:1363-1395`,
Appendix A `\label{ann:graph}`). Variable `(i, j)` (with `i ≤ j`) stands for $i \not\sim j$. -/
noncomputable def incompatHornCNF {m : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) : CNF (Fin m × Fin m) := by
  classical
  exact (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter (fun j => decide (i ≤ j))).flatMap fun j =>
      if M.IncompatibleAtDepth {i, j} 1 then
        [[((i, j), true)]]
      else
        (Finset.univ : Finset Y).toList.flatMap fun y =>
          ((List.finRange m).filter (fun i' => decide (i' ∈ M.delta i y))).flatMap fun i' =>
            ((List.finRange m).filter (fun j' => decide (j' ∈ M.delta j y))).map fun j' =>
              Clause.imp [orderedPair i' j'] (i, j)

/-- Every clause of `incompatHornCNF M` is a Horn clause. -/
theorem incompatHornCNF_isHorn {m : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) : (incompatHornCNF M).IsHorn := by
  classical
  intro c hc
  unfold incompatHornCNF at hc
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hc
  rcases hc with ⟨i, j, _, hc⟩
  split_ifs at hc
  · simp only [List.mem_singleton] at hc
    subst hc
    simp [Clause.IsHorn]
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_toList, Finset.mem_univ, decide_eq_true_eq] at hc
    rcases hc with ⟨y, i', _, j', _, rfl⟩
    simp [Clause.IsHorn, Clause.imp, Clause.impLits, Std.Sat.Literal.negate]

/-- `incompatHornCNF M` is always satisfiable (the all-`true` assignment satisfies every Horn
implication and positive unit clause). -/
theorem incompatHornCNF_satisfiable {m : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) : (incompatHornCNF M).Satisfiable := by
  classical
  refine ⟨fun _ => true, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
  unfold incompatHornCNF at hc
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hc
  rcases hc with ⟨i, j, _, hc⟩
  split_ifs at hc
  · simp only [List.mem_singleton] at hc
    subst hc
    simp [Clause.eval_cons, Literal.eval_mk]
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_toList, Finset.mem_univ, decide_eq_true_eq] at hc
    rcases hc with ⟨y, i', _, j', _, rfl⟩
    simp [Clause.eval_imp]

/-- Correctness of the Appendix A Horn CNF encoding (`\label{ann:graph}`, `main.tex:1390-1394`):
for all `i ≤ j`, variable `(i, j)` is `true` in the pointwise-least satisfying assignment
(`HornSAT.assignment`) if and only if states `i` and `j` are incompatible ($i \not\sim j$). -/
theorem incompatHornCNF_leastModel_iff {m : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) {i j : Fin m} (hij : i ≤ j) :
    HornSAT.assignment (incompatHornCNF M) (i, j) = true ↔ ¬ M.Compatible i j := by
  classical
  have hHorn : (incompatHornCNF M).IsHorn := incompatHornCNF_isHorn M
  have hSat : (incompatHornCNF M).Satisfiable := incompatHornCNF_satisfiable M
  have hLeast := HornSAT.isLeast_assignment hHorn hSat
  constructor
  · -- Soundness: define `σ (a, b) := decide (¬ M.Compatible a b)` and show it is a model.
    intro htrue
    let σ : Fin m × Fin m → Bool := fun p => decide (¬ M.Compatible p.1 p.2)
    have hσ_eval : (incompatHornCNF M).eval σ = true := by
      refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_
      unfold incompatHornCNF at hc
      simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hc
      rcases hc with ⟨a, b, _, hc⟩
      split_ifs at hc with hdepth
      · simp only [List.mem_singleton] at hc
        subst hc
        have hnc : ¬ M.Compatible a b := by
          obtain ⟨s₁, hs₁, s₂, hs₂, y, z₁, z₂, ho₁, ho₂, hne⟩ :=
            (M.incompatibleAtDepth_one_iff {a, b}).mp hdepth
          intro hcompat
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs₁ hs₂
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
          · exact hne (Option.some.inj (ho₁.symm.trans ho₂))
          · exact hne (hcompat.out_eq ho₁ ho₂)
          · exact hne (hcompat.symm.out_eq ho₁ ho₂)
          · exact hne (Option.some.inj (ho₁.symm.trans ho₂))
        simp [Clause.eval_cons, Literal.eval_mk, σ, hnc]
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Finset.mem_toList, Finset.mem_univ, decide_eq_true_eq] at hc
        rcases hc with ⟨y, a', ha', b', hb', rfl⟩
        rw [Clause.eval_imp]
        intro hprem
        have hp' : σ (orderedPair a' b') = true := hprem (orderedPair a' b') (by simp)
        simp only [σ, decide_eq_true_eq] at hp' ⊢
        intro hcompat
        have hstep := hcompat.step ha' hb'
        unfold orderedPair at hp'
        split_ifs at hp'
        · exact hp' hstep
        · exact hp' hstep.symm
    have hle := hLeast.2 hσ_eval (i, j)
    rw [htrue] at hle
    have hσij : σ (i, j) = true := Bool.eq_true_of_true_le hle
    simpa [σ] using hσij
  · -- Completeness: by strong induction on distinguishing word length.
    intro hnc
    unfold Compatible at hnc
    push Not at hnc
    rcases hnc with ⟨w₀, z₁₀, z₂₀, t₁₀, t₂₀, hr₁₀, hr₂₀, hne₀⟩
    have hmain : ∀ k (a b : Fin m), a ≤ b →
        (∃ w z₁ z₂ t₁ t₂, w.length = k ∧
          M.HasRunFrom a w z₁ t₁ ∧ M.HasRunFrom b w z₂ t₂ ∧ z₁ ≠ z₂) →
        HornSAT.assignment (incompatHornCNF M) (a, b) = true := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro a b hab hd
        have heval : (incompatHornCNF M).eval (HornSAT.assignment (incompatHornCNF M)) = true :=
          hLeast.1
        by_cases h1 : M.IncompatibleAtDepth {a, b} 1
        · have hmem : [((a, b), true)] ∈ incompatHornCNF M := by
            unfold incompatHornCNF
            simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            exact ⟨a, b, hab, by simp [h1]⟩
          have hc := (CNF.eval_eq_true_iff _ _).mp heval _ hmem
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk] using hc
        · rcases hd with ⟨w, z₁, z₂, t₁, t₂, hlen, hr₁, hr₂, hne⟩
          cases w with
          | nil =>
            cases hr₁
            cases hr₂
            exact False.elim (hne rfl)
          | cons y ys =>
            cases hr₁ with
            | @cons _ a' _ _ o₁ _ zs₁ ho₁ hstep₁ hrest₁ =>
              cases hr₂ with
              | @cons _ b' _ _ o₂ _ zs₂ ho₂ hstep₂ hrest₂ =>
                have ho_eq : o₁ = o₂ := by
                  by_contra hneo
                  exact h1 ((M.incompatibleAtDepth_one_iff {a, b}).mpr
                    ⟨a, by simp, b, by simp, y, o₁, o₂, ho₁, ho₂, hneo⟩)
                have hne_zs : zs₁ ≠ zs₂ := fun h => hne (by rw [ho_eq, h])
                have hlt : ys.length < k := by simp only [List.length_cons] at hlen; omega
                have hmem : Clause.imp [orderedPair a' b'] (a, b) ∈ incompatHornCNF M := by
                  unfold incompatHornCNF
                  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
                    decide_eq_true_eq]
                  refine ⟨a, b, hab, ?_⟩
                  simp only [h1, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_filter,
                    List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_univ,
                    decide_eq_true_eq]
                  exact ⟨y, a', hstep₁, b', hstep₂, rfl⟩
                have hc := (Clause.eval_imp _ _ _).mp ((CNF.eval_eq_true_iff _ _).mp heval _ hmem)
                apply hc
                intro v hv
                simp only [List.mem_singleton] at hv
                subst hv
                unfold orderedPair
                split_ifs with hle'
                · exact ih ys.length hlt a' b' hle'
                    ⟨ys, zs₁, zs₂, t₁, t₂, rfl, hrest₁, hrest₂, hne_zs⟩
                · exact ih ys.length hlt b' a' (le_of_not_ge hle')
                    ⟨ys, zs₂, zs₁, t₂, t₁, rfl, hrest₂, hrest₁, hne_zs.symm⟩
    exact hmain w₀.length i j hij ⟨w₀, z₁₀, z₂₀, t₁₀, t₂₀, rfl, hr₁₀, hr₂₀, hne₀⟩

/-! ## Appendix C: CNF Encoding for OM Minimization -/

/-- Propositional variables for the Appendix C CNF encoding of closed covers of size `n`
(`main.tex:1428-1431`): `cover s i` represents $L_{s, i}$ ($s \in C(i)$) and `succ i j y`
represents $N_{i, j, y}$ ($j \in \mathrm{Succ}(i, y)$). -/
inductive CoverVar (m n : ℕ) (Y : Type*)
  | cover (s : Fin m) (i : Fin n)
  | succ (i j : Fin n) (y : Y)
  deriving DecidableEq

/-- The CNF encoding of finding a closed cover of at most `n` compatibles over `M`
(`main.tex:1415-1444`, Appendix C `\label{ann:minim_cnf}`). -/
noncomputable def closedCoverCNF {m : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) (n : ℕ) : CNF (CoverVar m n Y) := by
  classical
  let incompatClauses : CNF (CoverVar m n Y) :=
    (List.finRange n).flatMap fun i =>
      (List.finRange m).flatMap fun s₁ =>
        ((List.finRange m).filter (fun s₂ =>
          decide (s₁ ≤ s₂ ∧ ¬ M.Compatible s₁ s₂))).map fun s₂ =>
          [(CoverVar.cover s₁ i, false), (CoverVar.cover s₂ i, false)]
  let initClause : Clause (CoverVar m n Y) :=
    (List.finRange n).map fun i => (CoverVar.cover M.init i, true)
  let succNonemptyClauses : CNF (CoverVar m n Y) :=
    (List.finRange n).flatMap fun i =>
      (Finset.univ : Finset Y).toList.map fun y =>
        (List.finRange n).map fun j => (CoverVar.succ i j y, true)
  let closureClauses : CNF (CoverVar m n Y) :=
    (List.finRange m).flatMap fun s =>
      (Finset.univ : Finset Y).toList.flatMap fun y =>
        ((List.finRange m).filter (fun s' => decide (s' ∈ M.delta s y))).flatMap fun s' =>
          (List.finRange n).flatMap fun i =>
            (List.finRange n).map fun j =>
              [(CoverVar.succ i j y, false), (CoverVar.cover s i, false),
                (CoverVar.cover s' j, true)]
  exact incompatClauses ++ [initClause] ++ succNonemptyClauses ++ closureClauses

private theorem eval_closedCoverCNF_of_slot {m n : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) {F : Finset (Set (Fin m))}
    (hF : M.IsClosedCover F) (slot : Fin n → { C // C ∈ F })
    (hsurj : ∀ C ∈ F, ∃ i : Fin n, (slot i).1 = C) :
    ∃ σ : CoverVar m n Y → Bool,
      (∀ s i, σ (.cover s i) = true ↔ s ∈ (slot i).1) ∧
      (closedCoverCNF M n).eval σ = true := by
  classical
  obtain ⟨C₀, hC₀F, hinit⟩ := hF.2.1
  let succIdx : Fin n → Y → Fin n := fun i y =>
    (hsurj (hF.2.2 (slot i).1 (slot i).2 y).choose
      (hF.2.2 (slot i).1 (slot i).2 y).choose_spec.1).choose
  let σ : CoverVar m n Y → Bool
    | .cover s i => decide (s ∈ (slot i).1)
    | .succ i j y => decide (j = succIdx i y)
  refine ⟨σ, fun s i => by simp [σ], (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
  unfold closedCoverCNF at hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with ((hc | rfl) | hc) | hc
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hc
    rcases hc with ⟨i, s₁, s₂, ⟨_, hnc⟩, rfl⟩
    by_cases h1 : s₁ ∈ (slot i).1
    · have h2 : s₂ ∉ (slot i).1 := fun h2 => hnc (hF.1 (slot i).1 (slot i).2 s₁ h1 s₂ h2)
      simp [Clause.eval_cons, Literal.eval_mk, σ, h2]
    · simp [Clause.eval_cons, Literal.eval_mk, σ, h1]
  · obtain ⟨i₀, hi₀⟩ := hsurj C₀ hC₀F
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨(CoverVar.cover M.init i₀, true), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨i₀, List.mem_finRange _, rfl⟩
    · simp [σ, hi₀, hinit]
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, Finset.mem_toList,
      Finset.mem_univ, true_and] at hc
    rcases hc with ⟨i, y, rfl⟩
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨(CoverVar.succ i (succIdx i y) y, true), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨succIdx i y, List.mem_finRange _, rfl⟩
    · simp [σ]
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq] at hc
    rcases hc with ⟨s, y, s', hstep, i, j, rfl⟩
    by_cases hj : j = succIdx i y
    · subst hj
      by_cases hs : s ∈ (slot i).1
      · have hs' : s' ∈ (slot (succIdx i y)).1 := by
          have hspec := (hsurj (hF.2.2 (slot i).1 (slot i).2 y).choose
            (hF.2.2 (slot i).1 (slot i).2 y).choose_spec.1).choose_spec
          have hsub := (hF.2.2 (slot i).1 (slot i).2 y).choose_spec.2
          change s' ∈ (slot (succIdx i y)).1
          rw [hspec]
          exact hsub (Set.mem_biUnion hs hstep)
        simp [Clause.eval_cons, Literal.eval_mk, σ, hs']
      · simp [Clause.eval_cons, Literal.eval_mk, σ, hs]
    · simp [Clause.eval_cons, Literal.eval_mk, σ, hj]

/-- Correctness of the Appendix C CNF encoding (`\label{ann:minim_cnf}`, `main.tex:1415-1444`):
`closedCoverCNF M n` is satisfiable iff `M` admits a closed cover of compatibles of size `≤ n`. -/
theorem closedCoverCNF_satisfiable_iff {m : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) (n : ℕ) :
    (closedCoverCNF M n).Satisfiable ↔
      ∃ F : Finset (Set (Fin m)), M.IsClosedCover F ∧ F.card ≤ n := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    have hclauses : ∀ c ∈ closedCoverCNF M n, c.eval σ = true :=
      (CNF.eval_eq_true_iff _ _).mp hσ
    let C : Fin n → Set (Fin m) := fun i => { s | σ (.cover s i) = true }
    let F : Finset (Set (Fin m)) := Finset.univ.image C
    refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro S hSF s₁ hs₁ s₂ hs₂
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hSF
      by_contra hnc
      have hpair : ∀ a b : Fin m, a ≤ b → ¬ M.Compatible a b →
          σ (.cover a i) = true → σ (.cover b i) = true → False := by
        intro a b hab hnab ha hb
        have hmem : [(CoverVar.cover a i, false), (CoverVar.cover b i, false)] ∈
            closedCoverCNF M n := by
          unfold closedCoverCNF
          simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq]
          left; left; left
          exact ⟨i, a, b, ⟨hab, hnab⟩, rfl⟩
        have hc := hclauses _ hmem
        simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, ha, hb] at hc
      rcases le_total s₁ s₂ with hle | hle
      · exact hpair s₁ s₂ hle hnc hs₁ hs₂
      · exact hpair s₂ s₁ hle (fun h => hnc h.symm) hs₂ hs₁
    · have hmem : ((List.finRange n).map fun i => (CoverVar.cover M.init i, true)) ∈
          closedCoverCNF M n := by
        unfold closedCoverCNF
        simp only [List.mem_append, List.mem_singleton]
        left; left; right; trivial
      obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff _ _).mp (hclauses _ hmem)
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨C i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hσl⟩
    · intro S hSF y
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hSF
      have hmem : ((List.finRange n).map fun j => (CoverVar.succ i j y, true)) ∈
          closedCoverCNF M n := by
        unfold closedCoverCNF
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
          Finset.mem_toList, Finset.mem_univ, true_and]
        left; right
        exact ⟨i, y, rfl⟩
      obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff _ _).mp (hclauses _ hmem)
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      refine ⟨C j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      intro s' hs'
      simp only [mem_deltaSet_iff] at hs'
      rcases hs' with ⟨s, hs, hstep⟩
      have hcl : [(CoverVar.succ i j y, false), (CoverVar.cover s i, false),
          (CoverVar.cover s' j, true)] ∈ closedCoverCNF M n := by
        unfold closedCoverCNF
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
        right
        exact ⟨s, y, s', hstep, i, j, rfl⟩
      have hc := hclauses _ hcl
      have hs_eq : σ (.cover s i) = true := hs
      simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, hσl, hs_eq,
        Bool.or_false] at hc
      simpa [C] using hc
    · exact Finset.card_image_le.trans (by simp)
  · rintro ⟨F, hF, hcard⟩
    obtain ⟨C₀, hC₀F, _⟩ := hF.2.1
    let eF : Fin F.card ≃ { C // C ∈ F } := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    let slot : Fin n → { C // C ∈ F } := fun i =>
      if h : i.val < F.card then eF ⟨i.val, h⟩ else ⟨C₀, hC₀F⟩
    have hsurj : ∀ C ∈ F, ∃ i : Fin n, (slot i).1 = C := by
      intro C hCF
      let k : Fin F.card := eF.symm ⟨C, hCF⟩
      refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, ?_⟩
      simp [slot, k.isLt, k]
    obtain ⟨σ, _, hσ⟩ := eval_closedCoverCNF_of_slot M hF slot hsurj
    exact ⟨σ, hσ⟩

/-- Corollary: for nonempty output alphabet `Z`, `closedCoverCNF M n` is satisfiable iff `M` is
`n`-implementable (`main.tex:849-860`, Appendix C). -/
theorem closedCoverCNF_satisfiable_iff_isNImplementable {m : ℕ} [Fintype Y] [Nonempty Z]
    (M : ObservationMachine Y Z (Fin m)) (n : ℕ) :
    (closedCoverCNF M n).Satisfiable ↔ M.IsNImplementable n :=
  (closedCoverCNF_satisfiable_iff M n).trans (M.isNImplementable_iff_exists_closedCover n).symm

/-- Symmetry-breaking CNF encoding (`main.tex:861-863`, `1445-1448`): append unit clauses
$L_{s_k, k}$ pinning each state `s_k` of a clique `cl` of reachable pairwise-incompatible states
to slot `k`. -/
noncomputable def closedCoverCNFWithClique {m : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) (n : ℕ) (cl : List (Fin m)) (hcl : cl.length ≤ n) :
    CNF (CoverVar m n Y) :=
  closedCoverCNF M n ++
    (List.finRange cl.length).map fun k =>
      [(CoverVar.cover (cl[k.val]'(k.isLt)) ⟨k.val, lt_of_lt_of_le k.isLt hcl⟩, true)]

/-- Symmetry-breaking soundness (`main.tex:861-863`, `1445-1448`): for any clique `cl` of
reachable pairwise-incompatible states with `cl.length ≤ n`, adding the symmetry-breaking clauses
preserves satisfiability of `closedCoverCNF M n`. -/
theorem closedCoverCNFWithClique_satisfiable_iff {m : ℕ} [Fintype Y]
    (M : ObservationMachine Y Z (Fin m)) (n : ℕ) (cl : List (Fin m)) (hcl : cl.length ≤ n)
    (hreach : ∀ s ∈ cl, M.Reachable s)
    (hclique : cl.Pairwise (fun s₁ s₂ => ¬ M.Compatible s₁ s₂)) :
    (closedCoverCNFWithClique M n cl hcl).Satisfiable ↔ (closedCoverCNF M n).Satisfiable := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    unfold closedCoverCNFWithClique at hσ
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact ⟨σ, hσ.1⟩
  · intro hsat
    obtain ⟨F, hF, hcard⟩ := (closedCoverCNF_satisfiable_iff M n).mp hsat
    have hex : ∀ k : Fin cl.length, ∃ C ∈ F, cl[k.val] ∈ C :=
      fun k => hF.covers_reachable (hreach _ (List.getElem_mem k.isLt))
    let f : Fin cl.length → { C // C ∈ F } := fun k => ⟨(hex k).choose, (hex k).choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      by_contra hne
      have hmem₁ : cl[k₁.val] ∈ (f k₁).1 := (hex k₁).choose_spec.2
      have hmem₂ : cl[k₂.val] ∈ (f k₁).1 := heq ▸ (hex k₂).choose_spec.2
      have hcompat : M.Compatible cl[k₁.val] cl[k₂.val] :=
        hF.1 (f k₁).1 (f k₁).2 _ hmem₁ _ hmem₂
      have hlt_or : k₁.val < k₂.val ∨ k₂.val < k₁.val :=
        Nat.lt_or_gt.mp (fun h => hne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · exact (List.pairwise_iff_getElem.mp hclique k₁.val k₂.val k₁.isLt k₂.isLt hlt) hcompat
      · exact (List.pairwise_iff_getElem.mp hclique k₂.val k₁.val k₂.isLt k₁.isLt hlt)
          hcompat.symm
    obtain ⟨C₀, hC₀F, _⟩ := hF.2.1
    let used : Finset (Set (Fin m)) := Finset.univ.image (fun k => (f k).1)
    let rem : Finset (Set (Fin m)) := F \ used
    have hused_sub : used ⊆ F := by
      intro C hC
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC
      exact (f k).2
    have hused_card : used.card = cl.length := by
      rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => hf_inj (Subtype.ext h))]
      simp
    have hcard_split : cl.length + rem.card = F.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hused_sub
      have h2 : rem.card = (F \ used).card := rfl
      omega
    let eRem : Fin rem.card ≃ { C // C ∈ rem } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe rem)).symm
    let slot : Fin n → { C // C ∈ F } := fun i =>
      if h₁ : i.val < cl.length then
        f ⟨i.val, h₁⟩
      else if h₂ : i.val - cl.length < rem.card then
        let c := eRem ⟨i.val - cl.length, h₂⟩
        ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩
      else
        ⟨C₀, hC₀F⟩
    have hsurj : ∀ C ∈ F, ∃ i : Fin n, (slot i).1 = C := by
      intro C hCF
      by_cases hCused : C ∈ used
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hCused
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hcl⟩, ?_⟩
        simp [slot, k.isLt]
      · have hCrem : C ∈ rem := Finset.mem_sdiff.mpr ⟨hCF, hCused⟩
        let r : Fin rem.card := eRem.symm ⟨C, hCrem⟩
        have hlt : cl.length + r.val < n := by
          have hr := r.isLt
          omega
        refine ⟨⟨cl.length + r.val, hlt⟩, ?_⟩
        have hnotlt : ¬ (cl.length + r.val < cl.length) := by omega
        have hsub_lt : cl.length + r.val - cl.length < rem.card := by omega
        simp only [slot, hnotlt, ↓reduceDIte, hsub_lt]
        have hidx : (⟨cl.length + r.val - cl.length, hsub_lt⟩ : Fin rem.card) = r := by
          ext; simp
        rw [hidx]
        simp [r]
    obtain ⟨σ, hσcov, hσeval⟩ := eval_closedCoverCNF_of_slot M hF slot hsurj
    refine ⟨σ, ?_⟩
    unfold closedCoverCNFWithClique
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨hσeval, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    have hmem : cl[k.val] ∈ (slot ⟨k.val, lt_of_lt_of_le k.isLt hcl⟩).1 := by
      simp only [slot, k.isLt, ↓reduceDIte]
      exact (hex k).choose_spec.2
    simp [Clause.eval_cons, Literal.eval_mk, (hσcov _ _).mpr hmem]

end ObservationMachine

end Papers.arxiv_2105_10292
