module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.Section6BWDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Section 6 (Part 4e): `3`-Absorption Reductions for `Good` CSP Instances

This module implements the `VarTree` arc-consistency fixed-point and cycle-consistency repair
machinery for `Good` (`1`-minimal, cycle-consistent) CSP instances, proving:
- `shrink_domain_abs3` (Case 2): if some domain `D v₀` has a nontrivial `3`-absorbing subuniverse
  `B₀ ◁_3 D v₀`, then `(D, R)` shrinks to a strictly smaller `Good` sub-instance;
- `shrink_constraint_abs3` (Case 3b): if every domain `D v` is `3`-absorption-free and some
  constraint relation `R c₀` has a nontrivial `3`-absorbing subuniverse `B₀ ◁_3 R c₀`, then
  `(D, R)` shrinks to a strictly smaller `Good` sub-instance.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### `VarTree` and Active Pin Positions -/

/-- A rooted variable-constraint tree used to witness nonemptiness of arc-consistency iterates. -/
private inductive VarTree {N M : ℕ} (scope : Fin M → Finset (Fin N)) : Fin N → Type
  | leaf (v : Fin N) (pin : Bool) : VarTree scope v
  | join {v : Fin N} (t₁ t₂ : VarTree scope v) : VarTree scope v
  | branch {v : Fin N} (c : Fin M) (hv : v ∈ scope c) (pinC : Bool)
      (kids : ∀ u : scope c, VarTree scope u.1) : VarTree scope v

/-- Positions of active (`true`) pins inside a `VarTree`. -/
private inductive PinPos {N M : ℕ} {scope : Fin M → Finset (Fin N)} :
    ∀ {v : Fin N}, VarTree scope v → Type
  | hereLeaf (v : Fin N) : PinPos (.leaf v true)
  | left {v : Fin N} {t₁ t₂ : VarTree scope v} (p : PinPos t₁) : PinPos (.join t₁ t₂)
  | right {v : Fin N} {t₁ t₂ : VarTree scope v} (p : PinPos t₂) : PinPos (.join t₁ t₂)
  | hereBranch {v : Fin N} (c : Fin M) (hv : v ∈ scope c)
      (kids : ∀ u : scope c, VarTree scope u.1) : PinPos (.branch c hv true kids)
  | child {v : Fin N} (c : Fin M) (hv : v ∈ scope c) (pinC : Bool)
      (kids : ∀ u : scope c, VarTree scope u.1) (u : scope c) (p : PinPos (kids u)) :
      PinPos (.branch c hv pinC kids)

/-- List of all active pin positions in a `VarTree` (length = total number of pins). -/
private noncomputable def pinPosList {N M : ℕ} {scope : Fin M → Finset (Fin N)} :
    ∀ {v : Fin N} (T : VarTree scope v), List (PinPos T)
  | _, .leaf _ false => []
  | _, .leaf v true => [.hereLeaf v]
  | _, .join t₁ t₂ => (pinPosList t₁).map .left ++ (pinPosList t₂).map .right
  | _, .branch c hv false kids =>
    (Finset.univ : Finset (scope c)).toList.flatMap fun u =>
      (pinPosList (kids u)).map (PinPos.child c hv false kids u)
  | _, .branch c hv true kids =>
    .hereBranch c hv kids ::
      (Finset.univ : Finset (scope c)).toList.flatMap fun u =>
        (pinPosList (kids u)).map (PinPos.child c hv true kids u)

private theorem pinPosList_nodup {N M : ℕ} {scope : Fin M → Finset (Fin N)} :
    ∀ {v : Fin N} (T : VarTree scope v), (pinPosList T).Nodup
  | _, .leaf _ false => List.nodup_nil
  | _, .leaf _ true => List.nodup_singleton _
  | _, .join t₁ t₂ => by
    dsimp only [pinPosList]
    refine List.nodup_append.mpr ⟨(pinPosList_nodup t₁).map (fun _ _ h => by cases h; rfl),
      (pinPosList_nodup t₂).map (fun _ _ h => by cases h; rfl), ?_⟩
    rintro _ h1 _ h2 rfl
    obtain ⟨_, _, h1'⟩ := List.mem_map.mp h1
    obtain ⟨_, _, h2'⟩ := List.mem_map.mp h2
    rw [← h1'] at h2'; cases h2'
  | _, .branch c hv pinC kids => by
    have htail : ((Finset.univ : Finset (scope c)).toList.flatMap fun u =>
        (pinPosList (kids u)).map (PinPos.child c hv pinC kids u)).Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun u _ =>
        (pinPosList_nodup (kids u)).map (fun _ _ h => by cases h; rfl), ?_⟩
      refine (Finset.nodup_toList _).imp_of_mem fun _ _ hne _ hx₁ hx₂ => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨_, _, h2⟩ := List.mem_map.mp hx₂
      cases h2; exact hne rfl
    cases pinC
    · exact htail
    · refine List.nodup_cons.mpr ⟨fun hmem => ?_, htail⟩
      obtain ⟨u, _, hmem'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨_, _, hEq⟩ := List.mem_map.mp hmem'
      cases hEq

/-- Erase a single active pin `p` from a `VarTree`. -/
private def erasePin {N M : ℕ} {scope : Fin M → Finset (Fin N)} :
    ∀ {v : Fin N} (T : VarTree scope v), PinPos T → VarTree scope v
  | _, .leaf v true, .hereLeaf _ => .leaf v false
  | _, .join t₁ t₂, .left p => .join (erasePin t₁ p) t₂
  | _, .join t₁ t₂, .right p => .join t₁ (erasePin t₂ p)
  | _, .branch c hv true kids, .hereBranch _ _ _ => .branch c hv false kids
  | _, .branch c hv pinC kids, .child _ _ _ _ u p =>
      .branch c hv pinC (fun u' => if h : u' = u then h ▸ erasePin (kids u) p else kids u')

private theorem erasePin_left {N M : ℕ} {scope : Fin M → Finset (Fin N)} {v : Fin N}
    (t₁ t₂ : VarTree scope v) (p : PinPos t₁) :
    erasePin (.join t₁ t₂) (.left p) = .join (erasePin t₁ p) t₂ := rfl

private theorem erasePin_right {N M : ℕ} {scope : Fin M → Finset (Fin N)} {v : Fin N}
    (t₁ t₂ : VarTree scope v) (p : PinPos t₂) :
    erasePin (.join t₁ t₂) (.right p) = .join t₁ (erasePin t₂ p) := rfl

private theorem erasePin_hereBranch {N M : ℕ} {scope : Fin M → Finset (Fin N)} {v : Fin N}
    (c : Fin M) (hv : v ∈ scope c) (kids : ∀ u : scope c, VarTree scope u.1) :
    erasePin (.branch c hv true kids) (.hereBranch c hv kids) = .branch c hv false kids := rfl

private theorem erasePin_child {N M : ℕ} {scope : Fin M → Finset (Fin N)} {v : Fin N}
    (c : Fin M) (hv : v ∈ scope c) (pinC : Bool) (kids : ∀ u : scope c, VarTree scope u.1)
    (u : scope c) (p : PinPos (kids u)) :
    erasePin (.branch c hv pinC kids) (.child c hv pinC kids u p) =
      .branch c hv pinC (fun u' => if h : u' = u then h ▸ erasePin (kids u) p else kids u') := by
  cases pinC <;> rfl

private def dropPin {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {v : Fin N} (T : VarTree scope v) : Option (PinPos T) → VarTree scope v
  | none => T
  | some p => erasePin T p

private theorem pinPosList_erasePin_length {N M : ℕ} {scope : Fin M → Finset (Fin N)} :
    ∀ {v : Fin N} (T : VarTree scope v) (p : PinPos T),
      (pinPosList (erasePin T p)).length + 1 = (pinPosList T).length
  | _, .leaf _ true, .hereLeaf _ => rfl
  | _, .join t₁ t₂, .left p => by
    rw [erasePin_left]
    simp only [pinPosList, List.length_append, List.length_map]
    have := pinPosList_erasePin_length t₁ p; omega
  | _, .join t₁ t₂, .right p => by
    rw [erasePin_right]
    simp only [pinPosList, List.length_append, List.length_map]
    have := pinPosList_erasePin_length t₂ p; omega
  | _, .branch c hv true kids, .hereBranch _ _ _ => by
    rw [erasePin_hereBranch]
    simp only [pinPosList, List.length_cons, List.length_flatMap, List.length_map]
  | _, .branch c hv pinC kids, .child _ _ _ _ u p => by
    rw [erasePin_child]
    have hsum : ∀ (L : List (scope c)), L.Nodup →
        (L.flatMap fun u' =>
          (pinPosList (if h : u' = u then h ▸ erasePin (kids u) p else kids u')).map
            (PinPos.child c hv pinC
              (fun u'' => if h : u'' = u then h ▸ erasePin (kids u) p else kids u'') u')).length +
          (if u ∈ L then 1 else 0) =
        (L.flatMap fun u' =>
          (pinPosList (kids u')).map (PinPos.child c hv pinC kids u')).length := by
      intro L hnd
      induction L with
      | nil => simp
      | cons a L' ih =>
        obtain ⟨haL', hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.mem_cons]
        by_cases hau : a = u
        · subst hau
          have hnot : a ∉ L' := haL'
          have hlen := pinPosList_erasePin_length (kids a) p
          have hih := ih hnd'
          simp only [hnot, ↓reduceIte, add_zero] at hih
          have hif : (if h : a = a then h ▸ erasePin (kids a) p else kids a) =
              erasePin (kids a) p := by simp
          rw [hif]
          simp only [true_or, ↓reduceIte]
          omega
        · have hne : u ≠ a := Ne.symm hau
          have hih := ih hnd'
          have hif : (if h : a = u then h ▸ erasePin (kids u) p else kids a) = kids a := by
            simp [hau]
          rw [hif]
          simp only [hne, false_or]
          omega
    have hU := hsum (Finset.univ : Finset (scope c)).toList (Finset.nodup_toList _)
    simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte] at hU
    cases pinC
    · exact hU
    · simp only [pinPosList, List.length_cons]
      omega

/-- Set of root values `a ∈ D v` admitting a valid tree assignment respecting all active pins. -/
private def evalTree {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    (D : Fin N → Set A) (R : ∀ c : Fin M, Set (scope c → A))
    (PinV : Fin N → Set A) (PinC : ∀ c : Fin M, Set (scope c → A)) :
    ∀ {v : Fin N}, VarTree scope v → Set A
  | v, .leaf _ false => D v
  | v, .leaf _ true => PinV v
  | _, .join t₁ t₂ => evalTree D R PinV PinC t₁ ∩ evalTree D R PinV PinC t₂
  | v, .branch c hv pinC kids =>
    {a | a ∈ D v ∧ ∃ f ∈ (if pinC then PinC c else R c),
      f ⟨v, hv⟩ = a ∧ ∀ u : scope c, f u ∈ evalTree D R PinV PinC (kids u)}

private theorem evalTree_subset_D {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    {PinV : Fin N → Set A} {PinC : ∀ c : Fin M, Set (scope c → A)}
    (hPinV : ∀ v, PinV v ⊆ D v) :
    ∀ {v : Fin N} (T : VarTree scope v), evalTree D R PinV PinC T ⊆ D v
  | _, .leaf _ false => Set.Subset.rfl
  | v, .leaf _ true => hPinV v
  | _, .join t₁ _ => fun _ ha => evalTree_subset_D hPinV t₁ ha.1
  | _, .branch _ _ _ _ => fun _ ha => ha.1

/-- `3`-absorption on `VarTree`. -/
private theorem evalTree_abs3_of_drop {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (τ : SynTerm σ 3)
    {PinV : Fin N → Set A} {PinC : ∀ c : Fin M, Set (scope c → A)}
    (hPinV_sub : ∀ v, PinV v ⊆ D v)
    (hPinV_abs : ∀ v (x : Fin 3 → A), (∀ i, x i ∈ D v) →
      (∀ i j, i ≠ j → x i ∈ PinV v ∨ x j ∈ PinV v) → τ.eval 𝒜 x ∈ PinV v)
    (hPinC_sub : ∀ c, PinC c ⊆ R c)
    (hPinC_abs : ∀ c (fs : Fin 3 → scope c → A), (∀ i, fs i ∈ R c) →
      (∀ i j, i ≠ j → fs i ∈ PinC c ∨ fs j ∈ PinC c) →
      (fun u => τ.eval 𝒜 (fun i => fs i u)) ∈ PinC c) :
    ∀ {v : Fin N} (T : VarTree scope v) (d : Fin 3 → Option (PinPos T)),
      (∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → ∀ p, d r₁ = some p → d r₂ ≠ some p) →
      ∀ a : Fin 3 → A, (∀ r, a r ∈ evalTree D R PinV PinC (dropPin T (d r))) →
      τ.eval 𝒜 a ∈ evalTree D R PinV PinC T := by
  intro v T
  induction T with
  | leaf v pin =>
    intro d hdisj a ha
    have haD : ∀ r, a r ∈ D v := fun r =>
      evalTree_subset_D hPinV_sub (dropPin (.leaf v pin) (d r)) (ha r)
    cases pin
    · exact (hG.hDsub v).termOp (τ.eval_termOp 𝒜 (by decide)) haD
    · refine hPinV_abs v a haD fun r₁ r₂ hr => ?_
      by_cases h1 : d r₁ = none
      · left; have h := ha r₁; rw [h1] at h; exact h
      · right
        obtain ⟨p₁, hp₁⟩ := Option.ne_none_iff_exists'.mp h1
        cases p₁
        have h2 : d r₂ = none := by
          cases hd2 : d r₂ with
          | none => rfl
          | some p₂ => cases p₂; exact (hdisj r₁ r₂ hr (.hereLeaf v) hp₁ hd2).elim
        have h := ha r₂; rw [h2] at h; exact h
  | join t₁ t₂ ih₁ ih₂ =>
    intro d hdisj a ha
    let d₁ : Fin 3 → Option (PinPos t₁) := fun r =>
      match d r with
      | some (.left p) => some p
      | _ => none
    let d₂ : Fin 3 → Option (PinPos t₂) := fun r =>
      match d r with
      | some (.right p) => some p
      | _ => none
    have hdisj₁ : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ p, d₁ r₁ = some p → d₁ r₂ ≠ some p := by
      intro r₁ r₂ hr p h1 h2
      have hd1 : d r₁ = some (.left p) := by
        cases h : d r₁ with
        | none => simp [d₁, h] at h1
        | some q =>
          cases q
          · simp only [d₁, h, Option.some.injEq] at h1; subst h1; rfl
          · simp [d₁, h] at h1
      have hd2 : d r₂ = some (.left p) := by
        cases h : d r₂ with
        | none => simp [d₁, h] at h2
        | some q =>
          cases q
          · simp only [d₁, h, Option.some.injEq] at h2; subst h2; rfl
          · simp [d₁, h] at h2
      exact hdisj r₁ r₂ hr (.left p) hd1 hd2
    have hdisj₂ : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ p, d₂ r₁ = some p → d₂ r₂ ≠ some p := by
      intro r₁ r₂ hr p h1 h2
      have hd1 : d r₁ = some (.right p) := by
        cases h : d r₁ with
        | none => simp [d₂, h] at h1
        | some q =>
          cases q
          · simp [d₂, h] at h1
          · simp only [d₂, h, Option.some.injEq] at h1; subst h1; rfl
      have hd2 : d r₂ = some (.right p) := by
        cases h : d r₂ with
        | none => simp [d₂, h] at h2
        | some q =>
          cases q
          · simp [d₂, h] at h2
          · simp only [d₂, h, Option.some.injEq] at h2; subst h2; rfl
      exact hdisj r₁ r₂ hr (.right p) hd1 hd2
    refine ⟨ih₁ d₁ hdisj₁ a fun r => ?_, ih₂ d₂ hdisj₂ a fun r => ?_⟩
    · have hr := ha r
      cases hd : d r with
      | none => simp only [d₁, hd, dropPin] at hr ⊢; exact hr.1
      | some q => cases q <;> simp only [d₁, hd, dropPin, erasePin, evalTree] at hr ⊢ <;> exact hr.1
    · have hr := ha r
      cases hd : d r with
      | none => simp only [d₂, hd, dropPin] at hr ⊢; exact hr.2
      | some q => cases q <;> simp only [d₂, hd, dropPin, erasePin, evalTree] at hr ⊢ <;> exact hr.2
  | branch c hv pinC kids ih =>
    intro d hdisj a ha
    have haD : ∀ r, a r ∈ D _ := fun r =>
      evalTree_subset_D hPinV_sub (dropPin (.branch c hv pinC kids) (d r)) (ha r)
    have hget : ∀ r : Fin 3, ∃ f : scope c → A, f ∈ R c ∧
        (∀ hp : pinC = true, d r ≠ some (hp ▸ .hereBranch c hv kids) → f ∈ PinC c) ∧
        f ⟨_, hv⟩ = a r ∧ ∀ u : scope c, f u ∈ evalTree D R PinV PinC (dropPin (kids u)
          (match d r with
           | some (.child _ _ _ _ u' p) => if h : u' = u then some (h ▸ p) else none
           | _ => none)) := by
      intro r
      have hr := ha r
      cases hd : d r with
      | none =>
        rw [hd] at hr; obtain ⟨_, f, hf, hfv, hfu⟩ := hr
        refine ⟨f, by cases pinC <;> [exact hf; exact hPinC_sub c hf],
          fun hp _ => by subst hp; exact hf, hfv, hfu⟩
      | some q =>
        rw [hd] at hr
        cases q with
        | hereBranch _ _ _ =>
          obtain ⟨_, f, hf, hfv, hfu⟩ := hr
          exact ⟨f, hf, fun _ hne => (hne rfl).elim, hfv, hfu⟩
        | child _ _ _ _ u' p =>
          dsimp only [dropPin] at hr
          rw [erasePin_child] at hr
          obtain ⟨_, f, hf, hfv, hfu⟩ := hr
          refine ⟨f, by cases pinC <;> [exact hf; exact hPinC_sub c hf],
            fun hp _ => by subst hp; exact hf, hfv, fun u => ?_⟩
          have hu := hfu u
          by_cases heq : u' = u
          · subst heq; simp only [↓reduceDIte, dropPin] at hu ⊢; exact hu
          · have hne : u ≠ u' := Ne.symm heq
            simp only [heq, hne, ↓reduceDIte, dropPin] at hu ⊢; exact hu
    choose fs hfsR hfsPin hfsV hfsU using hget
    let f : scope c → A := fun u => τ.eval 𝒜 (fun r => fs r u)
    refine ⟨(hG.hDsub _).termOp (τ.eval_termOp 𝒜 (by decide)) haD, f, ?_, ?_, fun u => ?_⟩
    · cases pinC
      · have hm := (hG.hRsub c).termOp (τ.eval_termOp (𝒜.pow (scope c)) (by decide)) hfsR
        have heq : f = τ.eval (𝒜.pow (scope c)) fs := funext fun u => (τ.eval_pow fs u).symm
        rwa [heq]
      · refine hPinC_abs c fs hfsR fun r₁ r₂ hr => ?_
        by_cases h1 : d r₁ = some (.hereBranch c hv kids)
        · exact Or.inr (hfsPin r₂ rfl (hdisj r₁ r₂ hr _ h1))
        · exact Or.inl (hfsPin r₁ rfl h1)
    · dsimp only [f]; congr 1; funext r; exact hfsV r
    · let du : Fin 3 → Option (PinPos (kids u)) := fun r =>
        match d r with
        | some (.child _ _ _ _ u' p) => if h : u' = u then some (h ▸ p) else none
        | _ => none
      refine ih u du (fun r₁ r₂ hr p h1 h2 => ?_) (fun r => fs r u) (fun r => hfsU r u)
      have hd1 : d r₁ = some (.child c hv pinC kids u p) := by
        cases h : d r₁ with
        | none => simp [du, h] at h1
        | some q =>
          cases q with
          | hereBranch _ _ _ => simp [du, h] at h1
          | child _ _ _ _ u' p' =>
            simp only [du, h] at h1
            split_ifs at h1 with heq
            · subst heq; cases h1; rfl
      have hd2 : d r₂ = some (.child c hv pinC kids u p) := by
        cases h : d r₂ with
        | none => simp [du, h] at h2
        | some q =>
          cases q with
          | hereBranch _ _ _ => simp [du, h] at h2
          | child _ _ _ _ u' p' =>
            simp only [du, h] at h2
            split_ifs at h2 with heq
            · subst heq; cases h2; rfl
      exact hdisj r₁ r₂ hr _ hd1 hd2

/-- Pair-compatibility of `(PinV, PinC)` with a `Good` instance `(D, R)`. -/
private structure PairCompat {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    (D : Fin N → Set A) (R : ∀ c : Fin M, Set (scope c → A))
    (PinV : Fin N → Set A) (PinC : ∀ c : Fin M, Set (scope c → A)) : Prop where
  hVV : ∀ (u₁ u₂ : Fin N) (γ : CWalk scope u₁ u₂),
    ∃ a₁ ∈ PinV u₁, ∃ a₂ ∈ PinV u₂, (a₁, a₂) ∈ walkRel D R γ
  hVC : ∀ (u₁ : Fin N) (c : Fin M) (w : scope c) (γ : CWalk scope u₁ w.1),
    ∃ a₁ ∈ PinV u₁, ∃ f ∈ PinC c, (a₁, f w) ∈ walkRel D R γ
  hCC : ∀ (c₁ c₂ : Fin M) (w₁ : scope c₁) (w₂ : scope c₂) (γ : CWalk scope w₁.1 w₂.1),
    ∃ f₁ ∈ PinC c₁, ∃ f₂ ∈ PinC c₂, (f₁ w₁, f₂ w₂) ∈ walkRel D R γ

private theorem evalTree_pin0 {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    {PinV : Fin N → Set A} {PinC : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) :
    ∀ {v : Fin N} (T : VarTree scope v), pinPosList T = [] →
      evalTree D R PinV PinC T = D v
  | _, .leaf _ false, _ => rfl
  | _, .leaf _ true, h => by simp [pinPosList] at h
  | _, .join t₁ t₂, h => by
    simp only [pinPosList, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    simp only [evalTree, evalTree_pin0 hG t₁ h.1, evalTree_pin0 hG t₂ h.2, Set.inter_self]
  | v, .branch c hv pinC kids, h => by
    cases pinC
    · simp only [pinPosList, List.flatMap_eq_nil_iff, List.map_eq_nil_iff] at h
      ext a; constructor
      · exact fun ha => ha.1
      · intro ha
        obtain ⟨f, hf, hfv⟩ := hG.h1min c ⟨v, hv⟩ a ha
        refine ⟨ha, f, hf, hfv, fun u => ?_⟩
        rw [evalTree_pin0 hG (kids u) (h u (Finset.mem_toList.mpr (Finset.mem_univ u)))]
        exact hG.hRdom c f hf u
    · simp [pinPosList] at h

private theorem find_unique_one {α : Type*} (f : α → ℕ) :
    ∀ (L : List α), (L.map f).sum = 1 →
      ∃ a ∈ L, f a = 1 ∧ ∀ b ∈ L, b ≠ a → f b = 0 := by
  intro L hL
  induction L with
  | nil => simp at hL
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hL
    by_cases hx : f x = 1
    · refine ⟨x, List.mem_cons_self, hx, fun b hb hne => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hne rfl).elim
      · have h0 : (xs.map f).sum = 0 := by omega
        exact List.sum_eq_zero_iff.mp h0 (f b) (List.mem_map.mpr ⟨b, hb', rfl⟩)
    · have hx0 : f x = 0 := by omega
      obtain ⟨a, ha, hfa, hoth⟩ := ih (by omega)
      refine ⟨a, List.mem_cons_of_mem _ ha, hfa, fun b hb hne => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hx0
      · exact hoth b hb' hne

private theorem evalTree_pin1 {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    {PinV : Fin N → Set A} {PinC : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (hPinV : ∀ v, PinV v ⊆ D v) (hPinC : ∀ c, PinC c ⊆ R c) :
    ∀ {v : Fin N} (T : VarTree scope v), (pinPosList T).length = 1 →
      (∃ (u : Fin N) (γ : CWalk scope u v), ∀ a, a ∈ evalTree D R PinV PinC T ↔
        ∃ b ∈ PinV u, (b, a) ∈ walkRel D R γ) ∨
      (∃ (c : Fin M) (w : scope c) (γ : CWalk scope w.1 v), ∀ a, a ∈ evalTree D R PinV PinC T ↔
        ∃ f ∈ PinC c, (f w, a) ∈ walkRel D R γ) := by
  intro v T
  induction T with
  | leaf v pin =>
    intro hlen
    cases pin
    · simp [pinPosList] at hlen
    · refine Or.inl ⟨v, .nil v, fun a => ⟨fun ha => ⟨a, ha, rfl, hPinV v ha⟩, ?_⟩⟩
      rintro ⟨b, hb, hnil⟩; have hab : b = a := hnil.1; exact hab ▸ hb
  | join t₁ t₂ ih₁ ih₂ =>
    intro hlen
    simp only [pinPosList, List.length_append, List.length_map] at hlen
    by_cases h1 : (pinPosList t₁).length = 1
    · have h2 : pinPosList t₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hev2 : evalTree D R PinV PinC t₂ = D _ := evalTree_pin0 hG t₂ h2
      rcases ih₁ h1 with ⟨u, γ, hγ⟩ | ⟨c, w, γ, hγ⟩
      · refine Or.inl ⟨u, γ, fun a => ?_⟩
        simp only [evalTree, hev2, Set.mem_inter_iff, hγ]
        exact ⟨fun h => h.1, fun h => ⟨h, let ⟨_, _, hw⟩ := h; (walkRel_dom hG.hRdom γ hw).2⟩⟩
      · refine Or.inr ⟨c, w, γ, fun a => ?_⟩
        simp only [evalTree, hev2, Set.mem_inter_iff, hγ]
        exact ⟨fun h => h.1, fun h => ⟨h, let ⟨_, _, hw⟩ := h; (walkRel_dom hG.hRdom γ hw).2⟩⟩
    · have h10 : pinPosList t₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h21 : (pinPosList t₂).length = 1 := by omega
      have hev1 : evalTree D R PinV PinC t₁ = D _ := evalTree_pin0 hG t₁ h10
      rcases ih₂ h21 with ⟨u, γ, hγ⟩ | ⟨c, w, γ, hγ⟩
      · refine Or.inl ⟨u, γ, fun a => ?_⟩
        simp only [evalTree, hev1, Set.mem_inter_iff, hγ]
        exact ⟨fun h => h.2, fun h => ⟨let ⟨_, _, hw⟩ := h; (walkRel_dom hG.hRdom γ hw).2, h⟩⟩
      · refine Or.inr ⟨c, w, γ, fun a => ?_⟩
        simp only [evalTree, hev1, Set.mem_inter_iff, hγ]
        exact ⟨fun h => h.2, fun h => ⟨let ⟨_, _, hw⟩ := h; (walkRel_dom hG.hRdom γ hw).2, h⟩⟩
  | branch c hv pinC kids ih =>
    intro hlen
    cases pinC
    · have hsum : ((Finset.univ : Finset (scope c)).toList.map
          fun u => (pinPosList (kids u)).length).sum = 1 := by
        simpa [pinPosList, List.length_flatMap, Function.comp_def] using hlen
      obtain ⟨u₀, _, hu₀1, hu₀0⟩ := find_unique_one (fun u => (pinPosList (kids u)).length) _ hsum
      have hoth : ∀ u : scope c, u ≠ u₀ → evalTree D R PinV PinC (kids u) = D u.1 := fun u hne =>
        evalTree_pin0 hG (kids u) (List.eq_nil_of_length_eq_zero
          (hu₀0 u (Finset.mem_toList.mpr (Finset.mem_univ u)) hne))
      rcases ih u₀ hu₀1 with ⟨w, γ, hγ⟩ | ⟨c', w, γ, hγ⟩
      · refine Or.inl ⟨w, γ.append (.cons c u₀.2 hv (.nil _)), fun a => ?_⟩
        rw [walkRel_append hG.hRdom]
        constructor
        · rintro ⟨_, f, hf, rfl, hfu⟩
          obtain ⟨b, hbP, hbW⟩ := (hγ (f u₀)).mp (hfu u₀)
          exact ⟨b, hbP, f u₀, hbW, f ⟨_, hv⟩, ⟨f, hf, rfl, rfl⟩, rfl, hG.hRdom c f hf ⟨_, hv⟩⟩
        · rintro ⟨b, hbP, m, hbm, m', ⟨f, hf, hfu0, hfv⟩, hnil⟩
          have hm' : m' = a := hnil.1
          refine ⟨(hfv.trans hm') ▸ hG.hRdom c f hf ⟨_, hv⟩, f, hf, hfv.trans hm', fun u => ?_⟩
          by_cases hu : u = u₀
          · subst hu; rw [hfu0]; exact (hγ m).mpr ⟨b, hbP, hbm⟩
          · rw [hoth u hu]; exact hG.hRdom c f hf u
      · refine Or.inr ⟨c', w, γ.append (.cons c u₀.2 hv (.nil _)), fun a => ?_⟩
        rw [walkRel_append hG.hRdom]
        constructor
        · rintro ⟨_, f, hf, rfl, hfu⟩
          obtain ⟨f', hf'P, hf'W⟩ := (hγ (f u₀)).mp (hfu u₀)
          exact ⟨f', hf'P, f u₀, hf'W, f ⟨_, hv⟩, ⟨f, hf, rfl, rfl⟩, rfl, hG.hRdom c f hf ⟨_, hv⟩⟩
        · rintro ⟨f', hf'P, m, hbm, m', ⟨f, hf, hfu0, hfv⟩, hnil⟩
          have hm' : m' = a := hnil.1
          refine ⟨(hfv.trans hm') ▸ hG.hRdom c f hf ⟨_, hv⟩, f, hf, hfv.trans hm', fun u => ?_⟩
          by_cases hu : u = u₀
          · subst hu; rw [hfu0]; exact (hγ m).mpr ⟨f', hf'P, hbm⟩
          · rw [hoth u hu]; exact hG.hRdom c f hf u
    · dsimp only [pinPosList] at hlen
      simp only [List.length_cons] at hlen
      have hnil := List.eq_nil_of_length_eq_zero (by omega :
        ((Finset.univ : Finset (scope c)).toList.flatMap fun u =>
          (pinPosList (kids u)).map (PinPos.child c hv true kids u)).length = 0)
      have hkids : ∀ u : scope c, evalTree D R PinV PinC (kids u) = D u.1 := fun u =>
        evalTree_pin0 hG (kids u) (List.map_eq_nil_iff.mp
          ((List.flatMap_eq_nil_iff.mp hnil) u (Finset.mem_toList.mpr (Finset.mem_univ u))))
      refine Or.inr ⟨c, ⟨_, hv⟩, .nil _, fun a => ?_⟩
      constructor
      · rintro ⟨haD, f, hf, rfl, _⟩; exact ⟨f, hf, rfl, haD⟩
      · rintro ⟨f, hf, hnil'⟩
        have hfa : f ⟨_, hv⟩ = a := hnil'.1
        exact ⟨hfa ▸ hG.hRdom c f (hPinC c hf) ⟨_, hv⟩, f, hf, hfa,
          fun u => by rw [hkids u]; exact hG.hRdom c f (hPinC c hf) u⟩

private theorem find_sum_two {α : Type*} (f : α → ℕ) :
    ∀ (L : List α), L.Nodup → (L.map f).sum = 2 →
      (∃ a ∈ L, f a = 2 ∧ ∀ b ∈ L, b ≠ a → f b = 0) ∨
      (∃ a₁ ∈ L, ∃ a₂ ∈ L, a₁ ≠ a₂ ∧ f a₁ = 1 ∧ f a₂ = 1 ∧
        ∀ b ∈ L, b ≠ a₁ → b ≠ a₂ → f b = 0) := by
  intro L hnd hL
  induction L with
  | nil => simp at hL
  | cons x xs ih =>
    obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons] at hL
    by_cases hx2 : f x = 2
    · left
      refine ⟨x, List.mem_cons_self, hx2, fun b hb hne => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hne rfl).elim
      · have h0 : (xs.map f).sum = 0 := by omega
        exact List.sum_eq_zero_iff.mp h0 (f b) (List.mem_map.mpr ⟨b, hb', rfl⟩)
    · by_cases hx1 : f x = 1
      · right
        obtain ⟨a₂, ha₂, hfa₂, hoth⟩ := find_unique_one f xs (by omega)
        refine ⟨x, List.mem_cons_self, a₂, List.mem_cons_of_mem _ ha₂,
          fun h => hx_not (h ▸ ha₂), hx1, hfa₂, fun b hb h1 h2 => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (h1 rfl).elim
        · exact hoth b hb' h2
      · have hx0 : f x = 0 := by omega
        rcases ih hnd' (by omega) with ⟨a, ha, hfa, hoth⟩ | ⟨a₁, ha₁, a₂, ha₂, hne, h1, h2, hoth⟩
        · refine Or.inl ⟨a, List.mem_cons_of_mem _ ha, hfa, fun b hb hne => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hx0
          · exact hoth b hb' hne
        · refine Or.inr ⟨a₁, List.mem_cons_of_mem _ ha₁, a₂, List.mem_cons_of_mem _ ha₂,
            hne, h1, h2, fun b hb h1' h2' => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hx0
          · exact hoth b hb' h1' h2'

/-- Every `VarTree` with `≤ 2` active pins has nonempty evaluation under `PairCompat`. -/
private theorem evalTree_nonempty_of_le_two {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    {PinV : Fin N → Set A} {PinC : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (hPinV : ∀ v, PinV v ⊆ D v) (hPinC : ∀ c, PinC c ⊆ R c)
    (hPC : PairCompat D R PinV PinC) :
    ∀ {v : Fin N} (T : VarTree scope v), (pinPosList T).length ≤ 2 →
      (evalTree D R PinV PinC T).Nonempty := by
  have h1ne : ∀ {v : Fin N} (T : VarTree scope v), (pinPosList T).length = 1 →
      (evalTree D R PinV PinC T).Nonempty := by
    intro v T h1
    rcases evalTree_pin1 hG hPinV hPinC T h1 with ⟨u, γ, hγ⟩ | ⟨c, w, γ, hγ⟩
    · obtain ⟨a, ha, _, _, _⟩ := hPC.hVV u u (.nil u)
      obtain ⟨b, _, hab⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).1 a (hPinV u ha)
      exact ⟨b, (hγ b).mpr ⟨a, ha, hab⟩⟩
    · obtain ⟨f, hf, _, _, _⟩ := hPC.hCC c c w w (.nil w.1)
      obtain ⟨b, _, hfb⟩ :=
        (walkRel_subdirect hG.h1min hG.hRdom γ).1 (f w) (hG.hRdom c f (hPinC c hf) w)
      exact ⟨b, (hγ b).mpr ⟨f, hf, hfb⟩⟩
  have hpair_join : ∀ {v : Fin N} (t₁ t₂ : VarTree scope v),
      (pinPosList t₁).length = 1 → (pinPosList t₂).length = 1 →
      (evalTree D R PinV PinC t₁ ∩ evalTree D R PinV PinC t₂).Nonempty := by
    intro v t₁ t₂ h1 h2
    rcases evalTree_pin1 hG hPinV hPinC t₁ h1 with ⟨u₁, γ₁, hγ₁⟩ | ⟨c₁, w₁, γ₁, hγ₁⟩
    · rcases evalTree_pin1 hG hPinV hPinC t₂ h2 with ⟨u₂, γ₂, hγ₂⟩ | ⟨c₂, w₂, γ₂, hγ₂⟩
      · obtain ⟨a₁, ha₁, a₂, ha₂, hwalk⟩ := hPC.hVV u₁ u₂ (γ₁.append γ₂.rev)
        rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hwalk
        obtain ⟨m, hm1, hm2⟩ := hwalk
        exact ⟨m, (hγ₁ m).mpr ⟨a₁, ha₁, hm1⟩, (hγ₂ m).mpr ⟨a₂, ha₂, hm2⟩⟩
      · obtain ⟨a₁, ha₁, f₂, hf₂, hwalk⟩ := hPC.hVC u₁ c₂ w₂ (γ₁.append γ₂.rev)
        rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hwalk
        obtain ⟨m, hm1, hm2⟩ := hwalk
        exact ⟨m, (hγ₁ m).mpr ⟨a₁, ha₁, hm1⟩, (hγ₂ m).mpr ⟨f₂, hf₂, hm2⟩⟩
    · rcases evalTree_pin1 hG hPinV hPinC t₂ h2 with ⟨u₂, γ₂, hγ₂⟩ | ⟨c₂, w₂, γ₂, hγ₂⟩
      · obtain ⟨a₂, ha₂, f₁, hf₁, hwalk⟩ := hPC.hVC u₂ c₁ w₁ (γ₂.append γ₁.rev)
        rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hwalk
        obtain ⟨m, hm2, hm1⟩ := hwalk
        exact ⟨m, (hγ₁ m).mpr ⟨f₁, hf₁, hm1⟩, (hγ₂ m).mpr ⟨a₂, ha₂, hm2⟩⟩
      · obtain ⟨f₁, hf₁, f₂, hf₂, hwalk⟩ := hPC.hCC c₁ c₂ w₁ w₂ (γ₁.append γ₂.rev)
        rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hwalk
        obtain ⟨m, hm1, hm2⟩ := hwalk
        exact ⟨m, (hγ₁ m).mpr ⟨f₁, hf₁, hm1⟩, (hγ₂ m).mpr ⟨f₂, hf₂, hm2⟩⟩
  intro v T
  induction T with
  | leaf v pin =>
    intro _; cases pin
    · exact hG.hDne v
    · exact h1ne (.leaf v true) rfl
  | join t₁ t₂ ih₁ ih₂ =>
    intro hle
    simp only [pinPosList, List.length_append, List.length_map] at hle
    by_cases h01 : (pinPosList t₁).length = 0
    · rw [evalTree, evalTree_pin0 hG t₁ (List.eq_nil_of_length_eq_zero h01)]
      obtain ⟨a, ha⟩ := ih₂ (by omega)
      exact ⟨a, evalTree_subset_D hPinV t₂ ha, ha⟩
    · by_cases h02 : (pinPosList t₂).length = 0
      · rw [evalTree, evalTree_pin0 hG t₂ (List.eq_nil_of_length_eq_zero h02)]
        obtain ⟨a, ha⟩ := ih₁ (by omega)
        exact ⟨a, ha, evalTree_subset_D hPinV t₁ ha⟩
      · exact hpair_join t₁ t₂ (by omega) (by omega)
  | branch c hv pinC kids ih =>
    intro hle
    by_cases h0 : (pinPosList (.branch c hv pinC kids)).length = 0
    · rw [evalTree_pin0 hG _ (List.eq_nil_of_length_eq_zero h0)]; exact hG.hDne _
    · by_cases h1 : (pinPosList (.branch c hv pinC kids)).length = 1
      · exact h1ne _ h1
      · have h2 : (pinPosList (.branch c hv pinC kids)).length = 2 := by omega
        cases pinC
        · have hsum : ((Finset.univ : Finset (scope c)).toList.map
              fun u => (pinPosList (kids u)).length).sum = 2 := by
            simpa [pinPosList, List.length_flatMap, Function.comp_def] using h2
          rcases find_sum_two (fun u => (pinPosList (kids u)).length) _
              (Finset.nodup_toList _) hsum with
            ⟨u₀, _, hu₀2, hu₀0⟩ | ⟨u₁, _, u₂, _, _, hu₁1, hu₂1, hoth⟩
          · obtain ⟨b, hb⟩ := ih u₀ (by omega)
            obtain ⟨f, hf, hfu0⟩ := hG.h1min c u₀ b (evalTree_subset_D hPinV (kids u₀) hb)
            refine ⟨f ⟨_, hv⟩, hG.hRdom c f hf ⟨_, hv⟩, f, hf, rfl, fun u => ?_⟩
            by_cases hu : u = u₀
            · subst hu; rwa [hfu0]
            · rw [evalTree_pin0 hG (kids u) (List.eq_nil_of_length_eq_zero
                (hu₀0 u (Finset.mem_toList.mpr (Finset.mem_univ u)) hu))]
              exact hG.hRdom c f hf u
          · rcases evalTree_pin1 hG hPinV hPinC (kids u₁) hu₁1 with
              ⟨w₁, γ₁, hγ₁⟩ | ⟨c₁, w₁, γ₁, hγ₁⟩
            · rcases evalTree_pin1 hG hPinV hPinC (kids u₂) hu₂1 with
                ⟨w₂, γ₂, hγ₂⟩ | ⟨c₂, w₂, γ₂, hγ₂⟩
              · obtain ⟨a₁, ha₁, a₂, ha₂, hwalk⟩ :=
                  hPC.hVV w₁ w₂ ((γ₁.append (.cons c u₁.2 u₂.2 (.nil _))).append γ₂.rev)
                rw [walkRel_append hG.hRdom, walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hwalk
                obtain ⟨m₂, ⟨m₁, hm1, m', ⟨f, hf, hfu1, hfu2⟩, hnil⟩, hm2⟩ := hwalk
                have hm' : m' = m₂ := hnil.1
                refine ⟨f ⟨_, hv⟩, hG.hRdom c f hf ⟨_, hv⟩, f, hf, rfl, fun u => ?_⟩
                by_cases h1u : u = u₁
                · subst h1u; rw [hfu1]; exact (hγ₁ m₁).mpr ⟨a₁, ha₁, hm1⟩
                · by_cases h2u : u = u₂
                  · subst h2u; rw [hfu2, hm']; exact (hγ₂ m₂).mpr ⟨a₂, ha₂, hm2⟩
                  · rw [evalTree_pin0 hG (kids u) (List.eq_nil_of_length_eq_zero
                      (hoth u (Finset.mem_toList.mpr (Finset.mem_univ u)) h1u h2u))]
                    exact hG.hRdom c f hf u
              · obtain ⟨a₁, ha₁, f₂, hf₂, hwalk⟩ :=
                  hPC.hVC w₁ c₂ w₂ ((γ₁.append (.cons c u₁.2 u₂.2 (.nil _))).append γ₂.rev)
                rw [walkRel_append hG.hRdom, walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hwalk
                obtain ⟨m₂, ⟨m₁, hm1, m', ⟨f, hf, hfu1, hfu2⟩, hnil⟩, hm2⟩ := hwalk
                have hm' : m' = m₂ := hnil.1
                refine ⟨f ⟨_, hv⟩, hG.hRdom c f hf ⟨_, hv⟩, f, hf, rfl, fun u => ?_⟩
                by_cases h1u : u = u₁
                · subst h1u; rw [hfu1]; exact (hγ₁ m₁).mpr ⟨a₁, ha₁, hm1⟩
                · by_cases h2u : u = u₂
                  · subst h2u; rw [hfu2, hm']; exact (hγ₂ m₂).mpr ⟨f₂, hf₂, hm2⟩
                  · rw [evalTree_pin0 hG (kids u) (List.eq_nil_of_length_eq_zero
                      (hoth u (Finset.mem_toList.mpr (Finset.mem_univ u)) h1u h2u))]
                    exact hG.hRdom c f hf u
            · rcases evalTree_pin1 hG hPinV hPinC (kids u₂) hu₂1 with
                ⟨w₂, γ₂, hγ₂⟩ | ⟨c₂, w₂, γ₂, hγ₂⟩
              · obtain ⟨a₂, ha₂, f₁, hf₁, hwalk⟩ :=
                  hPC.hVC w₂ c₁ w₁ ((γ₂.append (.cons c u₂.2 u₁.2 (.nil _))).append γ₁.rev)
                rw [walkRel_append hG.hRdom, walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hwalk
                obtain ⟨m₁, ⟨m₂, hm2, m', ⟨f, hf, hfu2, hfu1⟩, hnil⟩, hm1⟩ := hwalk
                have hm' : m' = m₁ := hnil.1
                refine ⟨f ⟨_, hv⟩, hG.hRdom c f hf ⟨_, hv⟩, f, hf, rfl, fun u => ?_⟩
                by_cases h1u : u = u₁
                · subst h1u; rw [hfu1, hm']; exact (hγ₁ m₁).mpr ⟨f₁, hf₁, hm1⟩
                · by_cases h2u : u = u₂
                  · subst h2u; rw [hfu2]; exact (hγ₂ m₂).mpr ⟨a₂, ha₂, hm2⟩
                  · rw [evalTree_pin0 hG (kids u) (List.eq_nil_of_length_eq_zero
                      (hoth u (Finset.mem_toList.mpr (Finset.mem_univ u)) h1u h2u))]
                    exact hG.hRdom c f hf u
              · obtain ⟨f₁, hf₁, f₂, hf₂, hwalk⟩ :=
                  hPC.hCC c₁ c₂ w₁ w₂ ((γ₁.append (.cons c u₁.2 u₂.2 (.nil _))).append γ₂.rev)
                rw [walkRel_append hG.hRdom, walkRel_append hG.hRdom, walkRel_rev hG.hRdom] at hwalk
                obtain ⟨m₂, ⟨m₁, hm1, m', ⟨f, hf, hfu1, hfu2⟩, hnil⟩, hm2⟩ := hwalk
                have hm' : m' = m₂ := hnil.1
                refine ⟨f ⟨_, hv⟩, hG.hRdom c f hf ⟨_, hv⟩, f, hf, rfl, fun u => ?_⟩
                by_cases h1u : u = u₁
                · subst h1u; rw [hfu1]; exact (hγ₁ m₁).mpr ⟨f₁, hf₁, hm1⟩
                · by_cases h2u : u = u₂
                  · subst h2u; rw [hfu2, hm']; exact (hγ₂ m₂).mpr ⟨f₂, hf₂, hm2⟩
                  · rw [evalTree_pin0 hG (kids u) (List.eq_nil_of_length_eq_zero
                      (hoth u (Finset.mem_toList.mpr (Finset.mem_univ u)) h1u h2u))]
                    exact hG.hRdom c f hf u
        · have hsum : ((Finset.univ : Finset (scope c)).toList.map
              fun u => (pinPosList (kids u)).length).sum = 1 := by
            simp only [pinPosList, List.length_cons, List.length_flatMap] at h2
            simpa [Function.comp_def] using Nat.succ.inj h2
          obtain ⟨u₀, _, hu₀1, hu₀0⟩ := find_unique_one (fun u => (pinPosList (kids u)).length)
            _ hsum
          rcases evalTree_pin1 hG hPinV hPinC (kids u₀) hu₀1 with
            ⟨w₀, γ₀, hγ₀⟩ | ⟨c₀, w₀, γ₀, hγ₀⟩
          · obtain ⟨a₀, ha₀, f, hf, hwalk⟩ := hPC.hVC w₀ c u₀ γ₀
            refine ⟨f ⟨_, hv⟩, hG.hRdom c f (hPinC c hf) ⟨_, hv⟩, f, hf, rfl, fun u => ?_⟩
            by_cases hu : u = u₀
            · subst hu; exact (hγ₀ (f u)).mpr ⟨a₀, ha₀, hwalk⟩
            · rw [evalTree_pin0 hG (kids u) (List.eq_nil_of_length_eq_zero
                (hu₀0 u (Finset.mem_toList.mpr (Finset.mem_univ u)) hu))]
              exact hG.hRdom c f (hPinC c hf) u
          · obtain ⟨f₀, hf₀, f, hf, hwalk⟩ := hPC.hCC c₀ c w₀ u₀ γ₀
            refine ⟨f ⟨_, hv⟩, hG.hRdom c f (hPinC c hf) ⟨_, hv⟩, f, hf, rfl, fun u => ?_⟩
            by_cases hu : u = u₀
            · subst hu; exact (hγ₀ (f u)).mpr ⟨f₀, hf₀, hwalk⟩
            · rw [evalTree_pin0 hG (kids u) (List.eq_nil_of_length_eq_zero
                (hu₀0 u (Finset.mem_toList.mpr (Finset.mem_univ u)) hu))]
              exact hG.hRdom c f (hPinC c hf) u

private theorem evalTree_nonempty {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (τ : SynTerm σ 3)
    {PinV : Fin N → Set A} {PinC : ∀ c : Fin M, Set (scope c → A)}
    (hPinV_sub : ∀ v, PinV v ⊆ D v)
    (hPinV_abs : ∀ v (x : Fin 3 → A), (∀ i, x i ∈ D v) →
      (∀ i j, i ≠ j → x i ∈ PinV v ∨ x j ∈ PinV v) → τ.eval 𝒜 x ∈ PinV v)
    (hPinC_sub : ∀ c, PinC c ⊆ R c)
    (hPinC_abs : ∀ c (fs : Fin 3 → scope c → A), (∀ i, fs i ∈ R c) →
      (∀ i j, i ≠ j → fs i ∈ PinC c ∨ fs j ∈ PinC c) →
      (fun u => τ.eval 𝒜 (fun i => fs i u)) ∈ PinC c)
    (hPC : PairCompat D R PinV PinC) :
    ∀ (k : ℕ) {v : Fin N} (T : VarTree scope v), (pinPosList T).length ≤ k →
      (evalTree D R PinV PinC T).Nonempty := by
  intro k
  induction k with
  | zero => intro v T hle; exact evalTree_nonempty_of_le_two hG hPinV_sub hPinC_sub hPC T (by omega)
  | succ k ih =>
    intro v T hle
    by_cases h2 : (pinPosList T).length ≤ 2
    · exact evalTree_nonempty_of_le_two hG hPinV_sub hPinC_sub hPC T h2
    · have h3 : 3 ≤ (pinPosList T).length := by omega
      have hnd := pinPosList_nodup T
      cases hL : pinPosList T with
      | nil => simp [hL] at h3
      | cons p₀ rest1 =>
        cases rest1 with
        | nil => simp [hL] at h3
        | cons p₁ rest2 =>
          cases rest2 with
          | nil => simp [hL] at h3
          | cons p₂ rest3 =>
            rw [hL] at hnd
            obtain ⟨h0ne, hnd1⟩ := List.nodup_cons.mp hnd
            obtain ⟨h1ne, _⟩ := List.nodup_cons.mp hnd1
            have h01 : p₀ ≠ p₁ := fun h => h0ne (h ▸ List.mem_cons_self)
            have h02 : p₀ ≠ p₂ := fun h => h0ne (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
            have h12 : p₁ ≠ p₂ := fun h => h1ne (h ▸ List.mem_cons_self)
            obtain ⟨a₀, ha₀⟩ := ih (erasePin T p₀)
              (by have := pinPosList_erasePin_length T p₀; omega)
            obtain ⟨a₁, ha₁⟩ := ih (erasePin T p₁)
              (by have := pinPosList_erasePin_length T p₁; omega)
            obtain ⟨a₂, ha₂⟩ := ih (erasePin T p₂)
              (by have := pinPosList_erasePin_length T p₂; omega)
            refine ⟨τ.eval 𝒜 ![a₀, a₁, a₂],
              evalTree_abs3_of_drop hG τ hPinV_sub hPinV_abs hPinC_sub hPinC_abs T
                ![some p₀, some p₁, some p₂] (fun r₁ r₂ hr p h1 h2 => ?_) ![a₀, a₁, a₂]
                (fun r => by fin_cases r; exacts [ha₀, ha₁, ha₂])⟩
            fin_cases r₁ <;> fin_cases r₂
            · exact (hr rfl).elim
            · exact h01 ((Option.some.inj h1).trans (Option.some.inj h2).symm)
            · exact h02 ((Option.some.inj h1).trans (Option.some.inj h2).symm)
            · exact h01 ((Option.some.inj h2).trans (Option.some.inj h1).symm)
            · exact (hr rfl).elim
            · exact h12 ((Option.some.inj h1).trans (Option.some.inj h2).symm)
            · exact h02 ((Option.some.inj h2).trans (Option.some.inj h1).symm)
            · exact h12 ((Option.some.inj h2).trans (Option.some.inj h1).symm)
            · exact (hr rfl).elim

private def foldC {N M : ℕ} (scope : Fin M → Finset (Fin N)) (v : Fin N)
    (Tprev : ∀ w : Fin N, VarTree scope w) : List (Fin M) → VarTree scope v
  | [] => Tprev v
  | c :: cs =>
    let rest := foldC scope v Tprev cs
    if hv : v ∈ scope c then .join rest (.branch c hv true (fun u => Tprev u.1))
    else rest

private def treeX {N M : ℕ} (scope : Fin M → Finset (Fin N)) :
    ℕ → ∀ v : Fin N, VarTree scope v
  | 0, v => .leaf v true
  | k + 1, v => foldC scope v (treeX scope k) (List.finRange M)

/-- Arc-consistency (`1`-minimality) fixed point starting from any `τ`-3-absorbing pair-compatible
pin family `(PinV, PinC)`. -/
private theorem arc_consistency_fixpoint {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (τ : SynTerm σ 3)
    {PinV : Fin N → Set A} {PinC : ∀ c : Fin M, Set (scope c → A)}
    (hPinV_sub : ∀ v, PinV v ⊆ D v)
    (hPinV_subu : ∀ v, 𝒜.IsSubuniverse (PinV v))
    (hPinV_abs : ∀ v (x : Fin 3 → A), (∀ i, x i ∈ D v) →
      (∀ i j, i ≠ j → x i ∈ PinV v ∨ x j ∈ PinV v) → τ.eval 𝒜 x ∈ PinV v)
    (hPinC_sub : ∀ c, PinC c ⊆ R c)
    (hPinC_subu : ∀ c, (𝒜.pow (scope c)).IsSubuniverse (PinC c))
    (hPinC_ne : ∀ c, (PinC c).Nonempty)
    (hPinC_abs : ∀ c (fs : Fin 3 → scope c → A), (∀ i, fs i ∈ R c) →
      (∀ i j, i ≠ j → fs i ∈ PinC c ∨ fs j ∈ PinC c) →
      (fun u => τ.eval 𝒜 (fun i => fs i u)) ∈ PinC c)
    (hPC : PairCompat D R PinV PinC) :
    ∃ (B : Fin N → Set A) (S : ∀ c : Fin M, Set (scope c → A)),
      (∀ v, B v ⊆ PinV v) ∧ (∀ c, S c ⊆ PinC c) ∧
      (∀ v, 𝒜.IsSubuniverse (B v)) ∧ (∀ v, (B v).Nonempty) ∧
      (∀ c, (𝒜.pow (scope c)).IsSubuniverse (S c)) ∧ (∀ c, (S c).Nonempty) ∧
      (∀ c, ∀ f ∈ S c, ∀ u : scope c, f u ∈ B u.1) ∧
      (∀ c (u : scope c) (a : A), a ∈ B u.1 → ∃ f ∈ S c, f u = a) ∧
      (∀ v (x : Fin 3 → A), (∀ i, x i ∈ D v) →
        (∀ i j, i ≠ j → x i ∈ B v ∨ x j ∈ B v) → τ.eval 𝒜 x ∈ B v) ∧
      (∀ c (fs : Fin 3 → scope c → A), (∀ i, fs i ∈ R c) →
        (∀ i j, i ≠ j → fs i ∈ S c ∨ fs j ∈ S c) →
        (fun u => τ.eval 𝒜 (fun i => fs i u)) ∈ S c) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let X : ℕ → Fin N → Set A := fun k v => evalTree D R PinV PinC (treeX scope k v)
  let Y : ℕ → ∀ c : Fin M, Set (scope c → A) := fun k c =>
    {f | f ∈ PinC c ∧ ∀ u : scope c, f u ∈ X k u.1}
  have hX_fold : ∀ (k : ℕ) (v : Fin N) (L : List (Fin M)) (a : A),
      a ∈ evalTree D R PinV PinC (foldC scope v (treeX scope k) L) ↔
        a ∈ X k v ∧ ∀ c ∈ L, ∀ hv : v ∈ scope c, ∃ f ∈ Y k c, f ⟨v, hv⟩ = a := by
    intro k v L
    induction L with
    | nil => intro a; simp [foldC, X]
    | cons c cs ih =>
      intro a
      dsimp only [foldC]
      split_ifs with hv
      · simp only [evalTree, Set.mem_inter_iff, ih, List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨haX, hcs⟩, _, f, hfP, hfv, hfu⟩
          exact ⟨haX, fun _ => ⟨f, ⟨hfP, hfu⟩, hfv⟩, hcs⟩
        · rintro ⟨haX, h1, hcs⟩
          obtain ⟨f, ⟨hfP, hfu⟩, hfv⟩ := h1 hv
          exact ⟨⟨haX, hcs⟩, evalTree_subset_D hPinV_sub _ haX, f, hfP, hfv, hfu⟩
      · simp only [ih, List.mem_cons, forall_eq_or_imp]
        exact ⟨fun ⟨haX, hcs⟩ => ⟨haX, fun hv' => (hv hv').elim, hcs⟩,
          fun ⟨haX, _, hcs⟩ => ⟨haX, hcs⟩⟩
  have hX_succ : ∀ (k : ℕ) (v : Fin N) (a : A),
      a ∈ X (k + 1) v ↔
        a ∈ X k v ∧ ∀ (c : Fin M) (hv : v ∈ scope c), ∃ f ∈ Y k c, f ⟨v, hv⟩ = a := fun k v a => by
    have h := hX_fold k v (List.finRange M) a
    simpa [X, treeX, List.mem_finRange] using h
  have hX_antitone : ∀ k v, X (k + 1) v ⊆ X k v := fun k v a ha => ((hX_succ k v a).mp ha).1
  have hX_sub_PinV : ∀ k v, X k v ⊆ PinV v := by
    intro k; induction k with
    | zero => intro v; exact Set.Subset.rfl
    | succ k ih => intro v a ha; exact ih v (hX_antitone k v ha)
  have hX_subu : ∀ k v, 𝒜.IsSubuniverse (X k v) := by
    intro k; induction k with
    | zero => exact hPinV_subu
    | succ k ih =>
      intro v s xs hxs
      rw [hX_succ]
      refine ⟨ih v s xs (fun i => ((hX_succ k v _).mp (hxs i)).1), fun c hv => ?_⟩
      choose fs hfsY hfsV using fun i => ((hX_succ k v _).mp (hxs i)).2 c hv
      refine ⟨(𝒜.pow (scope c)).interp s fs,
        ⟨hPinC_subu c s fs (fun i => (hfsY i).1),
         fun u => ih u.1 s (fun i => fs i u) (fun i => (hfsY i).2 u)⟩, ?_⟩
      change 𝒜.interp s (fun i => fs i ⟨v, hv⟩) = 𝒜.interp s xs
      congr 1; funext i; exact hfsV i
  have hX_abs : ∀ k v (x : Fin 3 → A), (∀ i, x i ∈ D v) →
      (∀ i j, i ≠ j → x i ∈ X k v ∨ x j ∈ X k v) → τ.eval 𝒜 x ∈ X k v := by
    intro k; induction k with
    | zero => exact hPinV_abs
    | succ k ih =>
      intro v x hxD hxX
      rw [hX_succ]
      refine ⟨ih v x hxD (fun i j hij =>
          (hxX i j hij).imp (fun h => hX_antitone k v h) (fun h => hX_antitone k v h)),
        fun c hv => ?_⟩
      have hex : ∀ i : Fin 3, ∃ f : scope c → A, f ∈ R c ∧ f ⟨v, hv⟩ = x i ∧
          (x i ∈ X (k + 1) v → f ∈ Y k c) := fun i => by
        by_cases hi : x i ∈ X (k + 1) v
        · obtain ⟨f, hfY, hfv⟩ := ((hX_succ k v _).mp hi).2 c hv
          exact ⟨f, hPinC_sub c hfY.1, hfv, fun _ => hfY⟩
        · obtain ⟨f, hfR, hfv⟩ := hG.h1min c ⟨v, hv⟩ (x i) (hxD i)
          exact ⟨f, hfR, hfv, fun h => (hi h).elim⟩
      choose fs hfsR hfsV hfsY using hex
      refine ⟨fun u => τ.eval 𝒜 (fun i => fs i u),
        ⟨hPinC_abs c fs hfsR (fun i j hij =>
            (hxX i j hij).imp (fun h => (hfsY i h).1) (fun h => (hfsY j h).1)),
         fun u => ih u.1 (fun i => fs i u) (fun i => hG.hRdom c (fs i) (hfsR i) u)
           (fun i j hij => (hxX i j hij).imp (fun h => (hfsY i h).2 u) (fun h => (hfsY j h).2 u))⟩,
        by dsimp only; congr 1; funext i; exact hfsV i⟩
  let size : ℕ → ℕ := fun k => ∑ v : Fin N, (Finset.univ.filter (· ∈ X k v)).card
  have hsize_le : ∀ k, size (k + 1) ≤ size k := fun k =>
    Finset.sum_le_sum fun v _ => Finset.card_le_card fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hX_antitone k v (Finset.mem_filter.mp ha).2⟩
  have hex_stab : ∃ k : ℕ, size (k + 1) = size k := by
    by_contra hall; push Not at hall
    have hlt : ∀ k, size (k + 1) < size k := fun k => lt_of_le_of_ne (hsize_le k) (hall k)
    have hbound : ∀ k, size k + k ≤ size 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => have := hlt k; omega
    have := hbound (size 0 + 1); omega
  obtain ⟨k₀, hk₀⟩ := hex_stab
  have hX_eq : ∀ v, X (k₀ + 1) v = X k₀ v := by
    intro v
    have hcard_eq : (Finset.univ.filter (· ∈ X (k₀ + 1) v)).card =
        (Finset.univ.filter (· ∈ X k₀ v)).card := by
      by_contra hne
      have hle_all : ∀ w ∈ (Finset.univ : Finset (Fin N)),
          (Finset.univ.filter (· ∈ X (k₀ + 1) w)).card ≤
          (Finset.univ.filter (· ∈ X k₀ w)).card := fun w _ =>
        Finset.card_le_card fun a ha =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hX_antitone k₀ w (Finset.mem_filter.mp ha).2⟩
      have hlt_v : (Finset.univ.filter (· ∈ X (k₀ + 1) v)).card <
          (Finset.univ.filter (· ∈ X k₀ v)).card :=
            lt_of_le_of_ne (hle_all v (Finset.mem_univ v)) hne
      have hlt_sum : size (k₀ + 1) < size k₀ :=
        Finset.sum_lt_sum hle_all ⟨v, Finset.mem_univ v, hlt_v⟩
      omega
    have hsub_f : Finset.univ.filter (· ∈ X (k₀ + 1) v) ⊆ Finset.univ.filter (· ∈ X k₀ v) :=
      fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        hX_antitone k₀ v (Finset.mem_filter.mp ha).2⟩
    have heq_f := Finset.eq_of_subset_of_card_le hsub_f (le_of_eq hcard_eq.symm)
    ext a
    have := Finset.ext_iff.mp heq_f a
    simpa using this
  have hX_ne : ∀ v, (X k₀ v).Nonempty := fun v =>
    evalTree_nonempty hG τ hPinV_sub hPinV_abs hPinC_sub hPinC_abs hPC _ (treeX scope k₀ v) le_rfl
  refine ⟨X k₀, Y k₀, hX_sub_PinV k₀, fun c _ hf => hf.1, hX_subu k₀, hX_ne,
    fun c s fs hfs => ⟨hPinC_subu c s fs (fun i => (hfs i).1),
      fun u => hX_subu k₀ u.1 s (fun i => fs i u) (fun i => (hfs i).2 u)⟩,
    fun c => ?_, fun c _ hf => hf.2, fun c u a ha => ?_, hX_abs k₀, fun c fs hfsR hfsY => ?_⟩
  · by_cases hsc : (scope c).Nonempty
    · obtain ⟨u, hu⟩ := hsc
      obtain ⟨a, ha⟩ := hX_ne u
      rw [← hX_eq u] at ha
      obtain ⟨f, hfY, _⟩ := ((hX_succ k₀ u a).mp ha).2 c hu
      exact ⟨f, hfY⟩
    · obtain ⟨f, hfP⟩ := hPinC_ne c
      exact ⟨f, hfP, fun u => (hsc ⟨u.1, u.2⟩).elim⟩
  · rw [← hX_eq u.1] at ha
    exact ((hX_succ k₀ u.1 a).mp ha).2 c u.2
  · exact ⟨hPinC_abs c fs hfsR (fun i j hij => (hfsY i j hij).imp And.left And.left),
      fun u => hX_abs k₀ u.1 (fun i => fs i u) (fun i => hG.hRdom c (fs i) (hfsR i) u)
        (fun i j hij => (hfsY i j hij).imp (fun h => h.2 u) (fun h => h.2 u))⟩

/-- Stage 2: given ANY nonempty `1`-minimal `τ`-3-absorbing proper sub-instance `(B₀, S₀)` of a
`Good` instance `(D, R)`, minimizing `∑ |B v| + ∑ |S c|` produces a `Good` (cycle-consistent)
strictly smaller sub-instance `(B*, S*)`. -/
private theorem refine_abs3_to_good {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent)
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (τ : SynTerm σ 3)
    {B₀ : Fin N → Set A} {S₀ : ∀ c : Fin M, Set (scope c → A)}
    (hB₀sub : ∀ v, B₀ v ⊆ D v) (hS₀sub : ∀ c, S₀ c ⊆ R c)
    (hB₀subu : ∀ v, 𝒜.IsSubuniverse (B₀ v)) (hB₀ne : ∀ v, (B₀ v).Nonempty)
    (hS₀subu : ∀ c, (𝒜.pow (scope c)).IsSubuniverse (S₀ c)) (hS₀ne : ∀ c, (S₀ c).Nonempty)
    (hS₀dom : ∀ c, ∀ f ∈ S₀ c, ∀ u : scope c, f u ∈ B₀ u.1)
    (h1min₀ : ∀ c (u : scope c) (a : A), a ∈ B₀ u.1 → ∃ f ∈ S₀ c, f u = a)
    (hB₀abs : ∀ v (x : Fin 3 → A), (∀ i, x i ∈ D v) →
      (∀ i j, i ≠ j → x i ∈ B₀ v ∨ x j ∈ B₀ v) → τ.eval 𝒜 x ∈ B₀ v)
    (hS₀abs : ∀ c (fs : Fin 3 → scope c → A), (∀ i, fs i ∈ R c) →
      (∀ i j, i ≠ j → fs i ∈ S₀ c ∨ fs j ∈ S₀ c) →
      (fun u => τ.eval 𝒜 (fun i => fs i u)) ∈ S₀ c)
    (hstrict : (∃ v, B₀ v ≠ D v) ∨ (∃ c, S₀ c ≠ R c)) :
    ∃ (B' : Fin N → Set A) (S' : ∀ c : Fin M, Set (scope c → A)),
      Good 𝒜 scope B' S' ∧ (∀ v, B' v ⊆ D v) ∧ (∀ c, S' c ⊆ R c) ∧
      ((∃ v, B' v ≠ D v) ∨ (∃ c, S' c ≠ R c)) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let Cand (B : Fin N → Set A) (S : ∀ c : Fin M, Set (scope c → A)) : Prop :=
    (∀ v, B v ⊆ D v) ∧ (∀ c, S c ⊆ R c) ∧
    (∀ v, 𝒜.IsSubuniverse (B v)) ∧ (∀ v, (B v).Nonempty) ∧
    (∀ c, (𝒜.pow (scope c)).IsSubuniverse (S c)) ∧ (∀ c, (S c).Nonempty) ∧
    (∀ c, ∀ f ∈ S c, ∀ u : scope c, f u ∈ B u.1) ∧
    (∀ c (u : scope c) (a : A), a ∈ B u.1 → ∃ f ∈ S c, f u = a) ∧
    (∀ v (x : Fin 3 → A), (∀ i, x i ∈ D v) →
      (∀ i j, i ≠ j → x i ∈ B v ∨ x j ∈ B v) → τ.eval 𝒜 x ∈ B v) ∧
    (∀ c (fs : Fin 3 → scope c → A), (∀ i, fs i ∈ R c) →
      (∀ i j, i ≠ j → fs i ∈ S c ∨ fs j ∈ S c) →
      (fun u => τ.eval 𝒜 (fun i => fs i u)) ∈ S c) ∧
    ((∃ v, B v ≠ D v) ∨ (∃ c, S c ≠ R c))
  let totalCard (B : Fin N → Set A) (S : ∀ c : Fin M, Set (scope c → A)) : ℕ :=
    (∑ v : Fin N, Nat.card (B v)) + ∑ c : Fin M, Nat.card (S c)
  have hex : ∃ k : ℕ, ∃ (B : Fin N → Set A) (S : ∀ c : Fin M, Set (scope c → A)),
      Cand B S ∧ totalCard B S = k :=
    ⟨totalCard B₀ S₀, B₀, S₀, ⟨hB₀sub, hS₀sub, hB₀subu, hB₀ne, hS₀subu, hS₀ne, hS₀dom, h1min₀,
      hB₀abs, hS₀abs, hstrict⟩, rfl⟩
  obtain ⟨B, S, hC, hcard⟩ := Nat.find_spec hex
  obtain ⟨hBsub, hSsub, hBsubu, hBne, hSsubu, hSne, hSdom, h1min, hBabs, hSabs, hstr⟩ := hC
  have hcyc : ∀ (v : Fin N) (γ : CWalk scope v v) (a : A), a ∈ B v → (a, a) ∈ walkRel B S γ := by
    by_contra hnot; push Not at hnot
    obtain ⟨v₁, γ, a_bad, ha_badB, ha_badW⟩ := hnot
    have hwalk_mono : ∀ {x y : Fin N} (η : CWalk scope x y) {p : A × A},
        p ∈ walkRel B S η → p ∈ walkRel D R η := by
      intro x y η; induction η with
      | nil _ => rintro p ⟨h1', h2'⟩; exact ⟨h1', hBsub _ h2'⟩
      | cons c' hu' hv' r' ihr =>
        rintro p ⟨m', ⟨f', hf', h1', h2'⟩, hr'⟩
        exact ⟨m', ⟨f', hSsub c' hf', h1', h2'⟩, ihr hr'⟩
    -- Prove `walkRel B S γ ◁_τ walkRel D R γ` along any walk.
    have hwalk_abs : ∀ {u w : Fin N} (δ : CWalk scope u w) (ps : Fin 3 → A × A),
        (∀ i, ps i ∈ walkRel D R δ) →
        (∀ i j, i ≠ j → ps i ∈ walkRel B S δ ∨ ps j ∈ walkRel B S δ) →
        (τ.eval 𝒜 (fun i => (ps i).1), τ.eval 𝒜 (fun i => (ps i).2)) ∈ walkRel B S δ := by
      intro u w δ
      induction δ with
      | nil u =>
        intro ps hD hB
        refine ⟨congrArg (τ.eval 𝒜) (funext fun i => (hD i).1),
          hBabs u (fun i => (ps i).1) (fun i => (hD i).2)
            (fun i j hij => (hB i j hij).imp (fun h => h.2) (fun h => h.2))⟩
      | cons c hu hv rest ih =>
        intro ps hD hB
        have hex_step : ∀ i : Fin 3, ∃ (m : A) (f : scope c → A),
            f ∈ R c ∧ f ⟨_, hu⟩ = (ps i).1 ∧ f ⟨_, hv⟩ = m ∧ (m, (ps i).2) ∈ walkRel D R rest ∧
            (ps i ∈ walkRel B S (.cons c hu hv rest) →
              f ∈ S c ∧ (m, (ps i).2) ∈ walkRel B S rest) := fun i => by
          by_cases hi : ps i ∈ walkRel B S (.cons c hu hv rest)
          · obtain ⟨m, ⟨f, hfS, hfu, hfv⟩, hrestB⟩ := hi
            exact ⟨m, f, hSsub c hfS, hfu, hfv, hwalk_mono rest hrestB, fun _ => ⟨hfS, hrestB⟩⟩
          · obtain ⟨m, ⟨f, hfR, hfu, hfv⟩, hrestD⟩ := hD i
            exact ⟨m, f, hfR, hfu, hfv, hrestD, fun h => (hi h).elim⟩
        choose ms fs hfsR hfsu hfsv hrestD hstepB using hex_step
        refine ⟨τ.eval 𝒜 ms, ⟨fun u => τ.eval 𝒜 (fun i => fs i u),
          hSabs c fs hfsR (fun i j hij => (hB i j hij).imp (fun h => (hstepB i h).1)
            (fun h => (hstepB j h).1)),
          by dsimp only; congr 1; funext i; exact hfsu i,
          by dsimp only; congr 1; funext i; exact hfsv i⟩,
          ih (fun i => (ms i, (ps i).2)) hrestD (fun i j hij =>
            (hB i j hij).imp (fun h => (hstepB i h).2) (fun h => (hstepB j h).2))⟩
    -- Use `loop_of_subdirect_abs3` on `B v₁` to prove `C := {a ∈ B v₁ | (a, a) ∈ walkRel B S γ}`
    -- is nonempty!
    let C : Set A := {a | a ∈ B v₁ ∧ (a, a) ∈ walkRel B S γ}
    have hCne : C.Nonempty := by
      have hneB : Nonempty (B v₁) := let ⟨a, ha⟩ := hBne v₁; ⟨⟨a, ha⟩⟩
      let Sloop : Set (B v₁ × B v₁) := {p | (p.1.1, p.2.1) ∈ walkRel B S γ}
      have hSloop_sd : IsSubdirect₂ Sloop :=
        ⟨fun a => by
          obtain ⟨b, hbB, hab⟩ := (walkRel_subdirect h1min hSdom γ).1 a.1 a.2
          exact ⟨⟨b, hbB⟩, hab⟩,
         fun b => by
          obtain ⟨a, haB, hab⟩ := (walkRel_subdirect h1min hSdom γ).2 b.1 b.2
          exact ⟨⟨a, haB⟩, hab⟩⟩
      let tB : (Fin 3 → B v₁) → B v₁ := fun xs =>
        ⟨τ.eval 𝒜 (fun i => (xs i).1),
         (hBsubu v₁).termOp (τ.eval_termOp 𝒜 (by decide)) (fun i => (xs i).2)⟩
      have hloop := loop_of_subdirect_abs3 hSloop_sd (t := tB)
        (fun b => Subtype.ext (by
          change τ.eval 𝒜 (fun i => (![b, b, b] i).1) = b.1
          have : (fun i : Fin 3 => (![b, b, b] i).1) = fun _ => b.1 := by
            funext i; fin_cases i <;> rfl
          rw [this]; exact (τ.eval_termOp 𝒜 (by decide)).idempotent hid b.1))
        (fun p₀ p₁ p₂ h0 h1 h2 => by
          have hm := (walkRel_isSubuniverse hBsubu hSsubu γ).termOp
            (τ.eval_termOp (𝒜.prod 𝒜) (by decide)) (x := ![(p₀.1.1, p₀.2.1),
              (p₁.1.1, p₁.2.1), (p₂.1.1, p₂.2.1)])
            (fun i => by fin_cases i; exacts [h0, h1, h2])
          rw [τ.eval_prod] at hm
          have heq : ((tB ![p₀.1, p₁.1, p₂.1]).1, (tB ![p₀.2, p₁.2, p₂.2]).1) =
              (τ.eval 𝒜 (fun i => (![(p₀.1.1, p₀.2.1), (p₁.1.1, p₁.2.1), (p₂.1.1, p₂.2.1)] i).1),
               τ.eval 𝒜 (fun i => (![(p₀.1.1, p₀.2.1), (p₁.1.1, p₁.2.1), (p₂.1.1, p₂.2.1)] i).2)) :=
            Prod.ext (congrArg (τ.eval 𝒜) (funext fun i => by fin_cases i <;> rfl))
              (congrArg (τ.eval 𝒜) (funext fun i => by fin_cases i <;> rfl))
          change ((tB ![p₀.1, p₁.1, p₂.1]).1, (tB ![p₀.2, p₁.2, p₂.2]).1) ∈ walkRel B S γ
          rwa [heq])
        (fun b p₁ p₂ h1 h2 => by
          have hm := hwalk_abs γ ![(b.1, b.1), (p₁.1.1, p₁.2.1), (p₂.1.1, p₂.2.1)]
            (fun i => by
              fin_cases i
              · exact hG.hcyc v₁ γ b.1 (hBsub v₁ b.2)
              · exact hwalk_mono γ h1
              · exact hwalk_mono γ h2)
            (fun i j hij => by
              fin_cases i <;> fin_cases j
              all_goals first | exact (hij rfl).elim | exact Or.inl h1 | exact Or.inl h2 |
                exact Or.inr h1 | exact Or.inr h2)
          have heq : ((tB ![b, p₁.1, p₂.1]).1, (tB ![b, p₁.2, p₂.2]).1) =
              (τ.eval 𝒜 (fun i => (![(b.1, b.1), (p₁.1.1, p₁.2.1), (p₂.1.1, p₂.2.1)] i).1),
               τ.eval 𝒜 (fun i => (![(b.1, b.1), (p₁.1.1, p₁.2.1), (p₂.1.1, p₂.2.1)] i).2)) :=
            Prod.ext (congrArg (τ.eval 𝒜) (funext fun i => by fin_cases i <;> rfl))
              (congrArg (τ.eval 𝒜) (funext fun i => by fin_cases i <;> rfl))
          change ((tB ![b, p₁.1, p₂.1]).1, (tB ![b, p₁.2, p₂.2]).1) ∈ walkRel B S γ
          rwa [heq])
        (fun p₀ b p₂ h0 h2 => by
          have hm := hwalk_abs γ ![(p₀.1.1, p₀.2.1), (b.1, b.1), (p₂.1.1, p₂.2.1)]
            (fun i => by
              fin_cases i
              · exact hwalk_mono γ h0
              · exact hG.hcyc v₁ γ b.1 (hBsub v₁ b.2)
              · exact hwalk_mono γ h2)
            (fun i j hij => by
              fin_cases i <;> fin_cases j
              all_goals first | exact (hij rfl).elim | exact Or.inl h0 | exact Or.inl h2 |
                exact Or.inr h0 | exact Or.inr h2)
          have heq : ((tB ![p₀.1, b, p₂.1]).1, (tB ![p₀.2, b, p₂.2]).1) =
              (τ.eval 𝒜 (fun i => (![(p₀.1.1, p₀.2.1), (b.1, b.1), (p₂.1.1, p₂.2.1)] i).1),
               τ.eval 𝒜 (fun i => (![(p₀.1.1, p₀.2.1), (b.1, b.1), (p₂.1.1, p₂.2.1)] i).2)) :=
            Prod.ext (congrArg (τ.eval 𝒜) (funext fun i => by fin_cases i <;> rfl))
              (congrArg (τ.eval 𝒜) (funext fun i => by fin_cases i <;> rfl))
          change ((tB ![p₀.1, b, p₂.1]).1, (tB ![p₀.2, b, p₂.2]).1) ∈ walkRel B S γ
          rwa [heq])
        (fun p₀ p₁ b h0 h1 => by
          have hm := hwalk_abs γ ![(p₀.1.1, p₀.2.1), (p₁.1.1, p₁.2.1), (b.1, b.1)]
            (fun i => by
              fin_cases i
              · exact hwalk_mono γ h0
              · exact hwalk_mono γ h1
              · exact hG.hcyc v₁ γ b.1 (hBsub v₁ b.2))
            (fun i j hij => by
              fin_cases i <;> fin_cases j
              all_goals first | exact (hij rfl).elim | exact Or.inl h0 | exact Or.inl h1 |
                exact Or.inr h0 | exact Or.inr h1)
          have heq : ((tB ![p₀.1, p₁.1, b]).1, (tB ![p₀.2, p₁.2, b]).1) =
              (τ.eval 𝒜 (fun i => (![(p₀.1.1, p₀.2.1), (p₁.1.1, p₁.2.1), (b.1, b.1)] i).1),
               τ.eval 𝒜 (fun i => (![(p₀.1.1, p₀.2.1), (p₁.1.1, p₁.2.1), (b.1, b.1)] i).2)) :=
            Prod.ext (congrArg (τ.eval 𝒜) (funext fun i => by fin_cases i <;> rfl))
              (congrArg (τ.eval 𝒜) (funext fun i => by fin_cases i <;> rfl))
          change ((tB ![p₀.1, p₁.1, b]).1, (tB ![p₀.2, p₁.2, b]).1) ∈ walkRel B S γ
          rwa [heq])
      obtain ⟨y, hy⟩ := hloop
      exact ⟨y.1, y.2, hy⟩
    have hCsubu : 𝒜.IsSubuniverse C := fun s xs hxs =>
      ⟨hBsubu v₁ s xs (fun i => (hxs i).1),
       walkRel_isSubuniverse hBsubu hSsubu γ s (fun i => (xs i, xs i)) (fun i => (hxs i).2)⟩
    have hCabs : ∀ (x : Fin 3 → A), (∀ i, x i ∈ D v₁) →
        (∀ i j, i ≠ j → x i ∈ C ∨ x j ∈ C) → τ.eval 𝒜 x ∈ C := fun x hxD hxC =>
      ⟨hBabs v₁ x hxD (fun i j hij => (hxC i j hij).imp And.left And.left),
       hwalk_abs γ (fun i => (x i, x i)) (fun i => hG.hcyc v₁ γ (x i) (hxD i))
         (fun i j hij => (hxC i j hij).imp And.right And.right)⟩
    -- Run `arc_consistency_fixpoint` on `(B[v₁ := C], S)`!
    let PinV : Fin N → Set A := fun v => if v = v₁ then C else B v
    have hPinV_sub_B : ∀ v, PinV v ⊆ B v := fun v a ha => by
      dsimp only [PinV] at ha
      split_ifs at ha with h
      · exact h ▸ ha.1
      · exact ha
    have hPC : PairCompat D R PinV S := by
      refine ⟨?_, ?_, ?_⟩
      · intro u₁ u₂ δ
        by_cases h1 : u₁ = v₁
        · subst u₁
          by_cases h2 : u₂ = v₁
          · subst u₂
            obtain ⟨c, hc⟩ := hCne
            exact ⟨c, by simp [PinV, hc], c, by simp [PinV, hc], hG.hcyc v₁ δ c (hBsub v₁ hc.1)⟩
          · obtain ⟨c, hc⟩ := hCne
            obtain ⟨b, hbB, hcb⟩ := (walkRel_subdirect h1min hSdom δ).1 c hc.1
            exact ⟨c, by simp [PinV, hc], b, by simp [PinV, h2, hbB], hwalk_mono δ hcb⟩
        · by_cases h2 : u₂ = v₁
          · subst u₂
            obtain ⟨c, hc⟩ := hCne
            obtain ⟨a, haB, hac⟩ := (walkRel_subdirect h1min hSdom δ).2 c hc.1
            exact ⟨a, by simp [PinV, h1, haB], c, by simp [PinV, hc], hwalk_mono δ hac⟩
          · obtain ⟨a, haB⟩ := hBne u₁
            obtain ⟨b, hbB, hab⟩ := (walkRel_subdirect h1min hSdom δ).1 a haB
            exact ⟨a, by simp [PinV, h1, haB], b, by simp [PinV, h2, hbB], hwalk_mono δ hab⟩
      · intro u₁ c w δ
        have hex1 : (PinV u₁).Nonempty := by
          dsimp only [PinV]
          split_ifs with h
          · exact hCne
          · exact hBne u₁
        obtain ⟨a₁, ha₁⟩ := hex1
        obtain ⟨b, hbB, hab⟩ := (walkRel_subdirect h1min hSdom δ).1 a₁ (hPinV_sub_B u₁ ha₁)
        obtain ⟨f, hfS, hfw⟩ := h1min c w b hbB
        exact ⟨a₁, ha₁, f, hfS, hfw.symm ▸ hwalk_mono δ hab⟩
      · intro c₁ c₂ w₁ w₂ δ
        obtain ⟨f₁, hf₁⟩ := hSne c₁
        obtain ⟨b, hbB, hab⟩ := (walkRel_subdirect h1min hSdom δ).1 (f₁ w₁) (hSdom c₁ f₁ hf₁ w₁)
        obtain ⟨f₂, hf₂, hfw⟩ := h1min c₂ w₂ b hbB
        exact ⟨f₁, hf₁, f₂, hf₂, hfw.symm ▸ hwalk_mono δ hab⟩
    obtain ⟨B', S', hB'subP, hS'subS, hB'subu, hB'ne, hS'subu, hS'ne, hS'dom, h1min', hB'abs,
      hS'abs⟩ := arc_consistency_fixpoint hG τ (fun v a ha => hBsub v (hPinV_sub_B v ha))
        (fun v => by
          dsimp only [PinV]
          split_ifs with h
          · exact hCsubu
          · exact hBsubu v)
        (fun v => by
          dsimp only [PinV]
          split_ifs with h
          · subst v; exact hCabs
          · exact hBabs v)
        hSsub hSsubu hSne hSabs hPC
    have hB'subB : ∀ v, B' v ⊆ B v := fun v a ha => hPinV_sub_B v (hB'subP v ha)
    have hlt : totalCard B' S' < Nat.find hex := by
      rw [← hcard]
      have hcard_le_V : ∀ v, Nat.card (B' v) ≤ Nat.card (B v) := fun v => by
        have : Fintype (B' v) := Fintype.ofFinite _
        have : Fintype (B v) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype]
        exact Finset.card_le_card fun a ha =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hB'subB v (Finset.mem_filter.mp ha).2⟩
      have hcard_lt_v1 : Nat.card (B' v₁) < Nat.card (B v₁) := by
        have : Fintype (B' v₁) := Fintype.ofFinite _
        have : Fintype (B v₁) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hB'subB v₁ (Finset.mem_filter.mp ha).2⟩,
          fun heq => ha_badW ?_⟩)
        have hmem : a_bad ∈ Finset.univ.filter (· ∈ B' v₁) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_badB⟩
        have hC := hB'subP v₁ (Finset.mem_filter.mp hmem).2
        simp only [PinV, ↓reduceIte] at hC
        exact hC.2
      have hcard_le_C : ∀ c, Nat.card (S' c) ≤ Nat.card (S c) := fun c => by
        have : Fintype (scope c → A) := Fintype.ofFinite _
        have : Fintype (S' c) := Fintype.ofFinite _
        have : Fintype (S c) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype]
        exact Finset.card_le_card fun f hf =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ f, hS'subS c (Finset.mem_filter.mp hf).2⟩
      have hsumV : (∑ v : Fin N, Nat.card (B' v)) < ∑ v : Fin N, Nat.card (B v) :=
        Finset.sum_lt_sum (fun v _ => hcard_le_V v) ⟨v₁, Finset.mem_univ v₁, hcard_lt_v1⟩
      have hsumC : (∑ c : Fin M, Nat.card (S' c)) ≤ ∑ c : Fin M, Nat.card (S c) :=
        Finset.sum_le_sum fun c _ => hcard_le_C c
      dsimp only [totalCard]; omega
    have hstr' : (∃ v, B' v ≠ D v) ∨ (∃ c, S' c ≠ R c) := by
      left; refine ⟨v₁, fun hall => ha_badW ?_⟩
      have hC := hB'subP v₁ (hall.symm ▸ hBsub v₁ ha_badB)
      simp only [PinV, ↓reduceIte] at hC
      exact hC.2
    exact Nat.find_min hex hlt ⟨B', S', ⟨fun v a ha => hBsub v (hB'subB v ha),
      fun c f hf => hSsub c (hS'subS c hf), hB'subu, hB'ne, hS'subu, hS'ne, hS'dom, h1min',
      hB'abs, hS'abs, hstr'⟩, rfl⟩
  exact ⟨B, S, ⟨hBsubu, hBne, hSsubu, hSne, hSdom, h1min, hcyc⟩, hBsub, hSsub, hstr⟩

/-! ### Case 2 (`shrink_domain_abs3`) and Case 3b (`shrink_constraint_abs3`) -/

/-- Case 2: if some domain `D v₀` has a nontrivial `3`-absorbing subuniverse, `(D, R)` shrinks to
a strictly smaller `Good` sub-instance. -/
theorem shrink_domain_abs3 {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent)
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (v₀ : Fin N)
    (hnot3 : ¬ (𝒜.restrict (D v₀) (hG.hDsub v₀)).IsAbs3Free) :
    ∃ (D' : Fin N → Set A) (R' : ∀ c : Fin M, Set (scope c → A)),
      Good 𝒜 scope D' R' ∧ (∀ v, D' v ⊆ D v) ∧ (∀ c, R' c ⊆ R c) ∧
      ((∃ v, D' v ≠ D v) ∨ (∃ c, R' c ≠ R c)) := by
  classical
  have hnot3' : ∃ B : Set (D v₀),
      IsNontrivial B ∧ (𝒜.restrict (D v₀) (hG.hDsub v₀)).Absorbs 3 B := by
    by_contra hall; push Not at hall; exact hnot3 hall
  obtain ⟨Bsub, ⟨⟨b₀, hb₀⟩, hBprop⟩, hBsubu, tB, htB_clo, htB_abs⟩ := hnot3'
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htB_clo)
  let B₀ : Set A := {a | ∃ h : a ∈ D v₀, (⟨a, h⟩ : D v₀) ∈ Bsub}
  have hB₀sub : B₀ ⊆ D v₀ := fun _ ha => ha.1
  have hB₀ne : B₀.Nonempty := ⟨b₀.1, b₀.2, hb₀⟩
  have hB₀prop : B₀ ≠ D v₀ := fun hall => hBprop (by
    ext x; simp only [Set.mem_univ, iff_true]
    have hx : x.1 ∈ B₀ := hall.symm ▸ x.2
    exact hx.2)
  have hB₀subu : 𝒜.IsSubuniverse B₀ := fun s xs hxs =>
    ⟨hG.hDsub v₀ s xs (fun i => (hxs i).1),
     hBsubu s (fun i => ⟨xs i, (hxs i).1⟩) (fun i => (hxs i).2)⟩
  have hB₀abs : ∀ (x : Fin 3 → A), (∀ i, x i ∈ D v₀) →
      (∀ i j, i ≠ j → x i ∈ B₀ ∨ x j ∈ B₀) → τ.eval 𝒜 x ∈ B₀ := fun x hxD hxB => by
    refine ⟨(hG.hDsub v₀).termOp (τ.eval_termOp 𝒜 (by decide)) hxD, ?_⟩
    have hm : τ.eval (𝒜.restrict (D v₀) (hG.hDsub v₀)) (fun i => ⟨x i, hxD i⟩) ∈ Bsub := by
      rw [hτ]; exact htB_abs (fun i => ⟨x i, hxD i⟩) fun i j hij =>
        (hxB i j hij).imp (fun h => h.2) (fun h => h.2)
    have heq : (⟨τ.eval 𝒜 x, (hG.hDsub v₀).termOp (τ.eval_termOp 𝒜 (by decide)) hxD⟩ : D v₀) =
        τ.eval (𝒜.restrict (D v₀) (hG.hDsub v₀)) (fun i => ⟨x i, hxD i⟩) :=
      Subtype.ext (τ.eval_restrict (hG.hDsub v₀) (fun i => ⟨x i, hxD i⟩)).symm
    rwa [heq]
  let PinV : Fin N → Set A := fun v => if v = v₀ then B₀ else D v
  have hPC : PairCompat D R PinV R := by
    refine ⟨?_, ?_, ?_⟩
    · intro u₁ u₂ γ
      by_cases h1 : u₁ = v₀
      · subst u₁
        by_cases h2 : u₂ = v₀
        · subst u₂
          obtain ⟨a, ha⟩ := hB₀ne
          exact ⟨a, by simp [PinV, ha], a, by simp [PinV, ha], hG.hcyc v₀ γ a (hB₀sub ha)⟩
        · obtain ⟨a, ha⟩ := hB₀ne
          obtain ⟨b, hbD, hab⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).1 a (hB₀sub ha)
          exact ⟨a, by simp [PinV, ha], b, by simp [PinV, h2, hbD], hab⟩
      · by_cases h2 : u₂ = v₀
        · subst u₂
          obtain ⟨b, hb⟩ := hB₀ne
          obtain ⟨a, haD, hab⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).2 b (hB₀sub hb)
          exact ⟨a, by simp [PinV, h1, haD], b, by simp [PinV, hb], hab⟩
        · obtain ⟨a, haD⟩ := hG.hDne u₁
          obtain ⟨b, hbD, hab⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).1 a haD
          exact ⟨a, by simp [PinV, h1, haD], b, by simp [PinV, h2, hbD], hab⟩
    · intro u₁ c w γ
      have hex1 : (PinV u₁).Nonempty := by
        dsimp only [PinV]
        split_ifs with h
        · exact hB₀ne
        · exact hG.hDne u₁
      obtain ⟨a₁, ha₁⟩ := hex1
      have ha₁D : a₁ ∈ D u₁ := by
        dsimp only [PinV] at ha₁
        split_ifs at ha₁ with h
        · exact h ▸ hB₀sub ha₁
        · exact ha₁
      obtain ⟨b, hbD, hab⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).1 a₁ ha₁D
      obtain ⟨f, hfR, hfw⟩ := hG.h1min c w b hbD
      exact ⟨a₁, ha₁, f, hfR, hfw.symm ▸ hab⟩
    · intro c₁ c₂ w₁ w₂ γ
      obtain ⟨f₁, hf₁⟩ := hG.hRne c₁
      obtain ⟨b, hbD, hab⟩ :=
        (walkRel_subdirect hG.h1min hG.hRdom γ).1 (f₁ w₁) (hG.hRdom c₁ f₁ hf₁ w₁)
      obtain ⟨f₂, hf₂, hfw⟩ := hG.h1min c₂ w₂ b hbD
      exact ⟨f₁, hf₁, f₂, hf₂, hfw.symm ▸ hab⟩
  obtain ⟨B, S, hBsubP, hSsubR, hBsubu, hBne, hSsubu, hSne, hSdom, h1min, hBabs, hSabs⟩ :=
    arc_consistency_fixpoint hG τ
      (fun v a ha => by
        dsimp only [PinV] at ha
        split_ifs at ha with h
        · exact h ▸ hB₀sub ha
        · exact ha)
      (fun v => by
        dsimp only [PinV]
        split_ifs with h
        · exact hB₀subu
        · exact hG.hDsub v)
      (fun v => by
        dsimp only [PinV]
        split_ifs with h
        · subst v; exact hB₀abs
        · exact fun x hxD _ => (hG.hDsub v).termOp (τ.eval_termOp 𝒜 (by decide)) hxD)
      (fun _ => Set.Subset.rfl) hG.hRsub hG.hRne
      (fun c fs hfsR _ => by
        have hm := (hG.hRsub c).termOp (τ.eval_termOp (𝒜.pow (scope c)) (by decide)) hfsR
        have heq : (fun u => τ.eval 𝒜 (fun i => fs i u)) = τ.eval (𝒜.pow (scope c)) fs :=
          funext fun u => (τ.eval_pow fs u).symm
        rwa [heq]) hPC
  have hBsubD : ∀ v, B v ⊆ D v := fun v a ha => by
    have hP := hBsubP v ha; dsimp only [PinV] at hP
    split_ifs at hP with h
    · exact h ▸ hB₀sub hP
    · exact hP
  have hstr : (∃ v, B v ≠ D v) ∨ (∃ c, S c ≠ R c) := by
    left; refine ⟨v₀, fun hall => hB₀prop (Set.Subset.antisymm hB₀sub fun a haD => ?_)⟩
    have hP := hBsubP v₀ (hall.symm ▸ haD)
    simpa [PinV] using hP
  exact refine_abs3_to_good hid hG τ hBsubD hSsubR hBsubu hBne hSsubu hSne hSdom h1min hBabs hSabs
    hstr

/-- Case 3b: if all domains `D v` are `3`-absorption-free and some constraint `R c₀` has a
nontrivial `3`-absorbing subuniverse, `(D, R)` shrinks to a strictly smaller `Good` sub-instance. -/
theorem shrink_constraint_abs3 {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent)
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R)
    (hD3 : ∀ v, (𝒜.restrict (D v) (hG.hDsub v)).IsAbs3Free) (c₀ : Fin M)
    (hnot3 : ¬ ((𝒜.pow (scope c₀)).restrict (R c₀) (hG.hRsub c₀)).IsAbs3Free) :
    ∃ (D' : Fin N → Set A) (R' : ∀ c : Fin M, Set (scope c → A)),
      Good 𝒜 scope D' R' ∧ (∀ v, D' v ⊆ D v) ∧ (∀ c, R' c ⊆ R c) ∧
      ((∃ v, D' v ≠ D v) ∨ (∃ c, R' c ≠ R c)) := by
  classical
  have hnot3' : ∃ B : Set (R c₀), IsNontrivial B ∧
      ((𝒜.pow (scope c₀)).restrict (R c₀) (hG.hRsub c₀)).Absorbs 3 B := by
    by_contra hall; push Not at hall; exact hnot3 hall
  obtain ⟨Bsub, ⟨⟨f₀, hf₀⟩, hBprop⟩, hBsubu, tB, htB_clo, htB_abs⟩ := hnot3'
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htB_clo)
  let B₀ : Set (scope c₀ → A) := {f | ∃ h : f ∈ R c₀, (⟨f, h⟩ : R c₀) ∈ Bsub}
  have hB₀sub : B₀ ⊆ R c₀ := fun _ hf => hf.1
  have hB₀ne : B₀.Nonempty := ⟨f₀.1, f₀.2, hf₀⟩
  have hB₀prop : B₀ ≠ R c₀ := fun hall => hBprop (by
    ext f; simp only [Set.mem_univ, iff_true]
    have hf : f.1 ∈ B₀ := hall.symm ▸ f.2
    exact hf.2)
  have hB₀subu : (𝒜.pow (scope c₀)).IsSubuniverse B₀ := fun s fs hfs =>
    ⟨hG.hRsub c₀ s fs (fun i => (hfs i).1),
     hBsubu s (fun i => ⟨fs i, (hfs i).1⟩) (fun i => (hfs i).2)⟩
  have hB₀abs : ∀ (fs : Fin 3 → scope c₀ → A), (∀ i, fs i ∈ R c₀) →
      (∀ i j, i ≠ j → fs i ∈ B₀ ∨ fs j ∈ B₀) → (fun u => τ.eval 𝒜 (fun i => fs i u)) ∈ B₀ := by
    intro fs hfsR hfsB
    have hmemR : (fun u => τ.eval 𝒜 (fun i => fs i u)) ∈ R c₀ := by
      have hm := (hG.hRsub c₀).termOp (τ.eval_termOp (𝒜.pow (scope c₀)) (by decide)) hfsR
      have heq : (fun u => τ.eval 𝒜 (fun i => fs i u)) = τ.eval (𝒜.pow (scope c₀)) fs :=
        funext fun u => (τ.eval_pow fs u).symm
      rwa [heq]
    refine ⟨hmemR, ?_⟩
    have hm : τ.eval ((𝒜.pow (scope c₀)).restrict (R c₀) (hG.hRsub c₀))
        (fun i => ⟨fs i, hfsR i⟩) ∈ Bsub := by
      rw [hτ]; exact htB_abs (fun i => ⟨fs i, hfsR i⟩) fun i j hij =>
        (hfsB i j hij).imp (fun h => h.2) (fun h => h.2)
    have heq : (⟨fun u => τ.eval 𝒜 (fun i => fs i u), hmemR⟩ : R c₀) =
        τ.eval ((𝒜.pow (scope c₀)).restrict (R c₀) (hG.hRsub c₀)) (fun i => ⟨fs i, hfsR i⟩) :=
      Subtype.ext (by
        rw [τ.eval_restrict (hG.hRsub c₀) (fun i => ⟨fs i, hfsR i⟩)]
        exact funext fun u => (τ.eval_pow fs u).symm)
    rwa [heq]
  -- Since every `D w` is `3`-abs-free, `B₀` is subdirect onto every `D w` (`w : scope c₀`)!
  have hB₀proj : ∀ (w : scope c₀) (a : A), a ∈ D w.1 → ∃ f ∈ B₀, f w = a := by
    intro w a ha
    let P : Set (D w.1) := {x | ∃ f ∈ B₀, f w = x.1}
    have hPsub : (𝒜.restrict (D w.1) (hG.hDsub w.1)).IsSubuniverse P := fun s xs hxs => by
      choose fs hfsB hfsW using hxs
      refine ⟨(𝒜.pow (scope c₀)).interp s fs, hB₀subu s fs hfsB, ?_⟩
      change 𝒜.interp s (fun i => fs i w) = 𝒜.interp s (fun i => (xs i).1)
      congr 1; funext i; exact hfsW i
    have hP3 : (𝒜.restrict (D w.1) (hG.hDsub w.1)).Absorbs 3 P := by
      refine ⟨hPsub, τ.eval (𝒜.restrict (D w.1) (hG.hDsub w.1)),
        FinAlg.mem_clone_iff.mpr (τ.eval_termOp _ (by decide)), fun xs hxs => ?_⟩
      have hex : ∀ i : Fin 3, ∃ f : scope c₀ → A, f ∈ R c₀ ∧ f w = (xs i).1 ∧
          (xs i ∈ P → f ∈ B₀) := fun i => by
        by_cases hi : xs i ∈ P
        · obtain ⟨f, hfB, hfw⟩ := hi; exact ⟨f, hB₀sub hfB, hfw, fun _ => hfB⟩
        · obtain ⟨f, hfR, hfw⟩ := hG.h1min c₀ w (xs i).1 (xs i).2
          exact ⟨f, hfR, hfw, fun h => (hi h).elim⟩
      choose fs hfsR hfsW hfsB using hex
      refine ⟨fun u => τ.eval 𝒜 (fun i => fs i u),
        hB₀abs fs hfsR (fun i j hij => (hxs i j hij).imp (hfsB i) (hfsB j)), ?_⟩
      rw [τ.eval_restrict (hG.hDsub w.1)]; dsimp only; congr 1; funext i; exact hfsW i
    have hPuniv : P = Set.univ := by
      by_contra hprop
      exact hD3 w.1 P ⟨⟨⟨f₀.1 w, hG.hRdom c₀ f₀.1 f₀.2 w⟩, f₀.1, ⟨f₀.2, hf₀⟩, rfl⟩, hprop⟩ hP3
    exact (Set.ext_iff.mp hPuniv ⟨a, ha⟩).mpr trivial
  let PinC : ∀ c : Fin M, Set (scope c → A) := fun c => if h : c = c₀ then h ▸ B₀ else R c
  have hPinC_proj : ∀ c (w : scope c) (a : A), a ∈ D w.1 → ∃ f ∈ PinC c, f w = a :=
    fun c w a ha => by
    dsimp only [PinC]
    split_ifs with h
    · subst c; exact hB₀proj w a ha
    · exact hG.h1min c w a ha
  have hPinC_sub : ∀ c, PinC c ⊆ R c := fun c f hf => by
    dsimp only [PinC] at hf
    split_ifs at hf with h
    · subst c; exact hB₀sub hf
    · exact hf
  have hPinC_ne : ∀ c, (PinC c).Nonempty := fun c => by
    dsimp only [PinC]
    split_ifs with h
    · subst c; exact hB₀ne
    · exact hG.hRne c
  have hPC : PairCompat D R D PinC := by
    refine ⟨?_, ?_, ?_⟩
    · intro u₁ u₂ γ
      obtain ⟨a, haD⟩ := hG.hDne u₁
      obtain ⟨b, hbD, hab⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).1 a haD
      exact ⟨a, haD, b, hbD, hab⟩
    · intro u₁ c w γ
      obtain ⟨a, haD⟩ := hG.hDne u₁
      obtain ⟨b, hbD, hab⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ).1 a haD
      obtain ⟨f, hfP, hfw⟩ := hPinC_proj c w b hbD
      exact ⟨a, haD, f, hfP, hfw.symm ▸ hab⟩
    · intro c₁ c₂ w₁ w₂ γ
      obtain ⟨f₁, hf₁⟩ := hPinC_ne c₁
      obtain ⟨b, hbD, hab⟩ :=
        (walkRel_subdirect hG.h1min hG.hRdom γ).1 (f₁ w₁) (hG.hRdom c₁ f₁ (hPinC_sub c₁ hf₁) w₁)
      obtain ⟨f₂, hf₂, hfw⟩ := hPinC_proj c₂ w₂ b hbD
      exact ⟨f₁, hf₁, f₂, hf₂, hfw.symm ▸ hab⟩
  obtain ⟨B, S, hBsubD, hSsubP, hBsubu, hBne, hSsubu, hSne, hSdom, h1min, hBabs, hSabs⟩ :=
    arc_consistency_fixpoint hG τ (fun _ => Set.Subset.rfl) hG.hDsub
      (fun v x hxD _ => (hG.hDsub v).termOp (τ.eval_termOp 𝒜 (by decide)) hxD)
      hPinC_sub
      (fun c => by
        dsimp only [PinC]; split_ifs with h
        · subst c; exact hB₀subu
        · exact hG.hRsub c)
      hPinC_ne
      (fun c => by
        dsimp only [PinC]; split_ifs with h
        · subst c; exact hB₀abs
        · exact fun fs hfsR _ => by
            have hm := (hG.hRsub c).termOp (τ.eval_termOp (𝒜.pow (scope c)) (by decide)) hfsR
            have heq : (fun u => τ.eval 𝒜 (fun i => fs i u)) = τ.eval (𝒜.pow (scope c)) fs :=
              funext fun u => (τ.eval_pow fs u).symm
            rwa [heq])
      hPC
  have hSsubR : ∀ c, S c ⊆ R c := fun c f hf => hPinC_sub c (hSsubP c hf)
  have hstr : (∃ v, B v ≠ D v) ∨ (∃ c, S c ≠ R c) := by
    right; refine ⟨c₀, fun hall => hB₀prop (Set.Subset.antisymm hB₀sub fun f hfR => ?_)⟩
    have hP := hSsubP c₀ (hall.symm ▸ hfR)
    simpa [PinC] using hP
  exact refine_abs3_to_good hid hG τ hBsubD hSsubR hBsubu hBne hSsubu hSne hSdom h1min hBabs hSabs
    hstr

end

end Papers.arxiv_2104_11808
