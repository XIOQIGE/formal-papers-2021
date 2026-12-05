module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Permutations of counters on
   a table", arXiv:2112.04965, https://arxiv.org/abs/2112.04965. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The Counter-Permutation Game on a Table

Core definitions and foundational API for the $(S, m)$-counter-permutation game and its
rotating-table specialization from Section 1 and Section 2 of Samuel Korsky's
"Permutations of counters on a table" (`arXiv:2112.04965`).

## Main declarations

- `Papers.arxiv_2112_04965.permAct`: coordinate permutation action of `Equiv.Perm (Fin n)` on
  counter configurations `Fin n → ZMod m`.
- `Papers.arxiv_2112_04965.IsHomogeneous`: homogeneity predicate requiring all counters on the
  table to display the same residue modulo `m`.
- `Papers.arxiv_2112_04965.WinsFrom`, `Papers.arxiv_2112_04965.Wins`,
  `Papers.arxiv_2112_04965.CanWin`: blindfolded winning-sequence predicates for the
  `(S, m)`-game together with `winsFrom_iff_forall_runStates` connecting recursive play to
  explicit adversary permutation sequences.
- `Papers.arxiv_2112_04965.rotateStep`, `Papers.arxiv_2112_04965.rotationSubgroup`,
  `Papers.arxiv_2112_04965.rotationSet`, `Papers.arxiv_2112_04965.RotatingWins`,
  `Papers.arxiv_2112_04965.CanWinRotating`: cyclic table-rotation subgroup and rotating-table
  game.
- `Papers.arxiv_2112_04965.canWin_of_subsingleton_group`,
  `Papers.arxiv_2112_04965.canWin_one_mod`,
  `Papers.arxiv_2112_04965.canWinRotating_one_left`,
  `Papers.arxiv_2112_04965.canWinRotating_one_right`,
  `Papers.arxiv_2112_04965.fourCoinMoves`: base cases and the explicit 15-move sequence for
  four coins.

## Source correspondence

- Section 1 (`main.tex`): game rules, `(S, m)`-game parameters, and the 15-move four-coin
  strategy `fourCoinMoves`.
- Section 2 (`main.tex`): configuration vectors in `\mathbb{Z}_m^n` and the homogeneity predicate
  `IsHomogeneous`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04965

section Action

variable {n m : ℕ}

/-- Coordinate permutation action of `g : Equiv.Perm (Fin n)` on a counter configuration
`x : Fin n → ZMod m`: the counter moved from position `i` to `g i` gives new value `x (g⁻¹ j)` at
position `j`. -/
def permAct (g : Equiv.Perm (Fin n)) (x : Fin n → ZMod m) : Fin n → ZMod m :=
  fun i ↦ x (g⁻¹ i)

lemma permAct_def (g : Equiv.Perm (Fin n)) (x : Fin n → ZMod m) :
    permAct g x = fun i ↦ x (g⁻¹ i) := rfl

@[simp, grind =]
lemma permAct_apply (g : Equiv.Perm (Fin n)) (x : Fin n → ZMod m) (i : Fin n) :
    permAct g x i = x (g⁻¹ i) := rfl

@[simp]
lemma permAct_one (x : Fin n → ZMod m) : permAct (1 : Equiv.Perm (Fin n)) x = x := by
  ext i; simp [permAct_apply]

@[simp]
lemma permAct_mul (g h : Equiv.Perm (Fin n)) (x : Fin n → ZMod m) :
    permAct (g * h) x = permAct g (permAct h x) := by
  ext i; simp [permAct_apply, mul_inv_rev]

@[simp]
lemma permAct_zero (g : Equiv.Perm (Fin n)) : permAct g (0 : Fin n → ZMod m) = 0 := by
  ext i; simp [permAct_apply]

@[simp]
lemma permAct_add (g : Equiv.Perm (Fin n)) (x y : Fin n → ZMod m) :
    permAct g (x + y) = permAct g x + permAct g y := by
  ext i; simp [permAct_apply]

@[simp]
lemma permAct_neg (g : Equiv.Perm (Fin n)) (x : Fin n → ZMod m) :
    permAct g (-x) = -permAct g x := by
  ext i; simp [permAct_apply]

@[simp]
lemma permAct_sub (g : Equiv.Perm (Fin n)) (x y : Fin n → ZMod m) :
    permAct g (x - y) = permAct g x - permAct g y := by
  ext i; simp [permAct_apply]

@[simp]
lemma permAct_smul (g : Equiv.Perm (Fin n)) (c : ZMod m) (x : Fin n → ZMod m) :
    permAct g (c • x) = c • permAct g x := by
  ext i; simp [permAct_apply]

lemma permAct_injective (g : Equiv.Perm (Fin n)) :
    Function.Injective (permAct g : (Fin n → ZMod m) → (Fin n → ZMod m)) := by
  intro x y h
  ext i
  have hi := congrFun h (g i)
  simpa [permAct_apply] using hi

@[simp]
lemma permAct_eq_zero_iff (g : Equiv.Perm (Fin n)) (x : Fin n → ZMod m) :
    permAct g x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ permAct_injective g ?_, fun h ↦ by simp [h]⟩
  simpa using h

lemma permAct_inv_apply (g : Equiv.Perm (Fin n)) (x : Fin n → ZMod m) (i : Fin n) :
    permAct g⁻¹ x i = x (g i) := by
  simp [permAct_apply]

end Action

section Homogeneity

variable {n m : ℕ}

/-- A configuration `x : Fin n → ZMod m` is homogeneous if every counter shows the same
residue. -/
def IsHomogeneous (x : Fin n → ZMod m) : Prop :=
  ∀ i j : Fin n, x i = x j

lemma isHomogeneous_def (x : Fin n → ZMod m) :
    IsHomogeneous x ↔ ∀ i j : Fin n, x i = x j := Iff.rfl

@[simp]
lemma isHomogeneous_zero : IsHomogeneous (0 : Fin n → ZMod m) :=
  fun _ _ ↦ rfl

lemma IsHomogeneous.permAct {g : Equiv.Perm (Fin n)} {x : Fin n → ZMod m}
    (hx : IsHomogeneous x) : IsHomogeneous (permAct g x) :=
  fun i j ↦ hx (g⁻¹ i) (g⁻¹ j)

@[simp]
lemma isHomogeneous_permAct_iff (g : Equiv.Perm (Fin n)) (x : Fin n → ZMod m) :
    IsHomogeneous (permAct g x) ↔ IsHomogeneous x := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ h.permAct⟩
  simpa [permAct_apply] using h (g i) (g j)

lemma isHomogeneous_const (c : ZMod m) : IsHomogeneous (fun _ : Fin n ↦ c) :=
  fun _ _ ↦ rfl

end Homogeneity

section GamePredicates

variable {n m : ℕ}

/-- A finite sequence of moves `moves` wins from initial configuration `x` against table
permutations chosen from `S` if either `x = 0` already or, after adding the first move `y` and
applying any permutation `s ∈ S`, the remaining moves win from `permAct s (x + y)`. -/
def WinsFrom (S : Set (Equiv.Perm (Fin n))) :
    (Fin n → ZMod m) → List (Fin n → ZMod m) → Prop
  | x, [] => x = 0
  | x, y :: rest => x = 0 ∨ ∀ s ∈ S, WinsFrom S (permAct s (x + y)) rest

@[simp]
lemma winsFrom_nil (S : Set (Equiv.Perm (Fin n))) (x : Fin n → ZMod m) :
    WinsFrom S x [] ↔ x = 0 := Iff.rfl

@[simp]
lemma winsFrom_cons (S : Set (Equiv.Perm (Fin n))) (x y : Fin n → ZMod m)
    (rest : List (Fin n → ZMod m)) :
    WinsFrom S x (y :: rest) ↔ x = 0 ∨ ∀ s ∈ S, WinsFrom S (permAct s (x + y)) rest :=
  Iff.rfl

@[simp]
lemma winsFrom_zero (S : Set (Equiv.Perm (Fin n))) (moves : List (Fin n → ZMod m)) :
    WinsFrom S 0 moves := by
  cases moves <;> simp

/-- A move sequence `moves` wins the `(S, m)`-game if it wins from every starting
configuration. -/
def Wins (S : Set (Equiv.Perm (Fin n))) (moves : List (Fin n → ZMod m)) : Prop :=
  ∀ x : Fin n → ZMod m, WinsFrom S x moves

lemma wins_def (S : Set (Equiv.Perm (Fin n))) (moves : List (Fin n → ZMod m)) :
    Wins S moves ↔ ∀ x : Fin n → ZMod m, WinsFrom S x moves := Iff.rfl

/-- The player can win the `(S, m)`-game if there exists a finite winning sequence of moves. -/
def CanWin (n m : ℕ) (S : Set (Equiv.Perm (Fin n))) : Prop :=
  ∃ moves : List (Fin n → ZMod m), Wins S moves

lemma canWin_def (n m : ℕ) (S : Set (Equiv.Perm (Fin n))) :
    CanWin n m S ↔ ∃ moves : List (Fin n → ZMod m), Wins S moves := Iff.rfl

lemma WinsFrom.of_subset {S₁ S₂ : Set (Equiv.Perm (Fin n))} (hS : S₁ ⊆ S₂)
    {x : Fin n → ZMod m} {moves : List (Fin n → ZMod m)} (hw : WinsFrom S₂ x moves) :
    WinsFrom S₁ x moves := by
  induction moves generalizing x with
  | nil => simpa using hw
  | cons y rest ih =>
    rcases hw with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr fun s hs ↦ ih (hrest s (hS hs))

lemma Wins.of_subset {S₁ S₂ : Set (Equiv.Perm (Fin n))} (hS : S₁ ⊆ S₂)
    {moves : List (Fin n → ZMod m)} (hw : Wins S₂ moves) : Wins S₁ moves :=
  fun x ↦ (hw x).of_subset hS

lemma CanWin.of_subset {S₁ S₂ : Set (Equiv.Perm (Fin n))} (hS : S₁ ⊆ S₂)
    (hw : CanWin n m S₂) : CanWin n m S₁ :=
  let ⟨moves, hmoves⟩ := hw
  ⟨moves, hmoves.of_subset hS⟩

lemma WinsFrom.append_right (S : Set (Equiv.Perm (Fin n))) {x : Fin n → ZMod m}
    {moves₁ moves₂ : List (Fin n → ZMod m)} (hw : WinsFrom S x moves₁) :
    WinsFrom S x (moves₁ ++ moves₂) := by
  induction moves₁ generalizing x with
  | nil =>
    have hx : x = 0 := hw
    subst hx
    simp
  | cons y rest ih =>
    rcases hw with rfl | hrest
    · simp
    · exact Or.inr fun s hs ↦ ih (hrest s hs)

/-- Terminal configuration reached after playing move list `moves` from `x` against adversary
permutations `perms` (without early stopping). -/
def execMoves (x : Fin n → ZMod m) :
    List (Fin n → ZMod m) → List (Equiv.Perm (Fin n)) → Fin n → ZMod m
  | [], _ => x
  | _, [] => x
  | y :: ys, s :: ss => execMoves (permAct s (x + y)) ys ss

@[simp]
lemma execMoves_nil_left (x : Fin n → ZMod m) (ss : List (Equiv.Perm (Fin n))) :
    execMoves x [] ss = x := by
  cases ss <;> rfl

@[simp]
lemma execMoves_nil_right (x : Fin n → ZMod m) (ys : List (Fin n → ZMod m)) :
    execMoves x ys [] = x := by
  cases ys <;> rfl

@[simp]
lemma execMoves_cons_cons (x y : Fin n → ZMod m) (ys : List (Fin n → ZMod m))
    (s : Equiv.Perm (Fin n)) (ss : List (Equiv.Perm (Fin n))) :
    execMoves x (y :: ys) (s :: ss) = execMoves (permAct s (x + y)) ys ss := rfl

/-- Trajectory of configurations visited during play from `x` under move list `moves` and
adversary permutation list `perms` (starting with `x`). -/
def runStates (x : Fin n → ZMod m) :
    List (Fin n → ZMod m) → List (Equiv.Perm (Fin n)) → List (Fin n → ZMod m)
  | [], _ => [x]
  | _, [] => [x]
  | y :: ys, s :: ss => x :: runStates (permAct s (x + y)) ys ss

@[simp]
lemma runStates_nil_left (x : Fin n → ZMod m) (ss : List (Equiv.Perm (Fin n))) :
    runStates x [] ss = [x] := by
  cases ss <;> rfl

@[simp]
lemma runStates_nil_right (x : Fin n → ZMod m) (ys : List (Fin n → ZMod m)) :
    runStates x ys [] = [x] := by
  cases ys <;> rfl

@[simp]
lemma runStates_cons_cons (x y : Fin n → ZMod m) (ys : List (Fin n → ZMod m))
    (s : Equiv.Perm (Fin n)) (ss : List (Equiv.Perm (Fin n))) :
    runStates x (y :: ys) (s :: ss) = x :: runStates (permAct s (x + y)) ys ss := rfl

/-- `WinsFrom S x moves` holds if and only if `0` appears along the trajectory `runStates x moves
perms` for every matching adversary sequence `perms` of permutations in `S`. -/
theorem winsFrom_iff_forall_runStates (S : Set (Equiv.Perm (Fin n)))
    (x : Fin n → ZMod m) (moves : List (Fin n → ZMod m)) :
    WinsFrom S x moves ↔
      ∀ perms : List (Equiv.Perm (Fin n)), perms.length = moves.length →
        (∀ s ∈ perms, s ∈ S) → (0 : Fin n → ZMod m) ∈ runStates x moves perms := by
  induction moves generalizing x with
  | nil =>
    refine ⟨fun hx _ _ _ ↦ ?_, fun h ↦ ?_⟩
    · have h0 : x = 0 := hx
      subst h0
      simp
    · have h0 := h [] rfl (fun _ hmem ↦ nomatch hmem)
      simp only [runStates_nil_left, List.mem_singleton] at h0
      exact h0.symm
  | cons y rest ih =>
    constructor
    · intro hw perms hlen hmem
      cases perms with
      | nil => simp at hlen
      | cons s ss =>
        rcases hw with rfl | hrest
        · simp
        · simp only [runStates_cons_cons, List.mem_cons]
          refine Or.inr ((ih (permAct s (x + y))).mp (hrest s (hmem s List.mem_cons_self)) ss
            (by simpa using hlen) (fun t ht ↦ hmem t (List.mem_cons_of_mem s ht)))
    · intro h
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr fun s hs ↦ (ih (permAct s (x + y))).mpr fun ss hlen hmem ↦ ?_
        have hrun := h (s :: ss) (by simpa using hlen) (by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hs
          · exact hmem t ht')
        simp only [runStates_cons_cons, List.mem_cons] at hrun
        exact hrun.resolve_left (Ne.symm hx0)

/-- If along every admissible adversary sequence `perms` for `moves₁`, play either hits `0` during
`moves₁` or ends at a configuration satisfying `P` (from which `moves₂` always wins), then
`moves₁ ++ moves₂` wins from `x`. -/
lemma WinsFrom.append_of_execMoves (S : Set (Equiv.Perm (Fin n))) {P : (Fin n → ZMod m) → Prop}
    {moves₂ : List (Fin n → ZMod m)} (hP : ∀ u, P u → WinsFrom S u moves₂) :
    ∀ {moves₁ : List (Fin n → ZMod m)} {x : Fin n → ZMod m},
      (∀ perms : List (Equiv.Perm (Fin n)), perms.length = moves₁.length →
        (∀ s ∈ perms, s ∈ S) →
        (0 : Fin n → ZMod m) ∈ runStates x moves₁ perms ∨ P (execMoves x moves₁ perms)) →
      WinsFrom S x (moves₁ ++ moves₂) := by
  intro moves₁
  induction moves₁ with
  | nil =>
    intro x hx
    rcases hx [] rfl (fun _ h ↦ nomatch h) with h0 | hpx
    · simp only [runStates_nil_left, List.mem_singleton] at h0
      exact h0 ▸ winsFrom_zero S moves₂
    · exact hP x hpx
  | cons y rest ih =>
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · refine Or.inr fun s hs ↦ ih fun perms hlen hperms ↦ ?_
      have hsub := hx (s :: perms) (by simp [hlen]) (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hs
        · exact hperms t ht')
      simpa [Ne.symm hx0] using hsub

/-- Transporting a winning move sequence along a surjective additive homomorphism `φ : ZMod m₁ →+
ZMod m₂`. -/
lemma Wins.map_addMonoidHom {m₁ m₂ : ℕ} {S : Set (Equiv.Perm (Fin n))} (φ : ZMod m₁ →+ ZMod m₂)
    (hsurj : Function.Surjective φ) {moves : List (Fin n → ZMod m₁)} (hw : Wins S moves) :
    Wins S (moves.map (fun y i ↦ φ (y i))) := by
  intro x'
  choose lift hlift using hsurj
  let x : Fin n → ZMod m₁ := fun i ↦ lift (x' i)
  have hx : (fun i ↦ φ (x i)) = x' := funext fun i ↦ hlift (x' i)
  have hzero : (fun _ : Fin n ↦ φ (0 : ZMod m₁)) = 0 := by ext i; simp
  have hgen : ∀ (ms : List (Fin n → ZMod m₁)) (u : Fin n → ZMod m₁),
      WinsFrom S u ms → WinsFrom S (fun i ↦ φ (u i)) (ms.map (fun y i ↦ φ (y i))) := by
    intro ms
    induction ms with
    | nil =>
      intro u hu
      have hu0 : u = 0 := hu
      subst hu0
      simpa using congrArg (fun f ↦ WinsFrom S f []) hzero |>.mpr (winsFrom_zero S [])
    | cons y rest ih =>
      intro u hu
      rcases hu with rfl | hrest
      · rw [List.map_cons, winsFrom_cons]
        exact Or.inl hzero
      · refine Or.inr fun s hs ↦ ?_
        have hstep : (fun i ↦ φ (permAct s (u + y) i)) =
            permAct s ((fun i ↦ φ (u i)) + (fun i ↦ φ (y i))) := by
          ext i
          simp [permAct_apply]
        rw [← hstep]
        exact ih _ (hrest s hs)
  rw [← hx]
  exact hgen moves x (hw x)

end GamePredicates

section RotatingTable

/-- One-step cyclic rotation `i ↦ i + 1 (mod n)` of the `n` table positions. -/
def rotateStep (n : ℕ) : Equiv.Perm (Fin n) :=
  match n with
  | 0 => 1
  | k + 1 =>
    { toFun := fun i ↦ ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      invFun := fun i ↦ ⟨(i.1 + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        apply Fin.ext
        dsimp
        rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + k = k + 1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun ⟨i, hi⟩ ↦ by
        apply Fin.ext
        dsimp
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }

lemma rotateStep_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    rotateStep n i = ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ := by
  cases n with
  | zero => omega
  | succ k => rfl

lemma rotateStep_pow_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) :
    ((rotateStep n) ^ k) i = ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩ := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, rotateStep_apply hn]
    apply Fin.ext
    dsimp
    rw [Nat.mod_add_mod, add_assoc]

lemma rotateStep_pow_eq_one {n : ℕ} (hn : 0 < n) : (rotateStep n) ^ n = 1 := by
  ext i
  rw [rotateStep_pow_apply hn, Equiv.Perm.one_apply]
  simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma orderOf_rotateStep {n : ℕ} (hn : 0 < n) : orderOf (rotateStep n) = n := by
  refine orderOf_eq_of_pow_and_pow_div_prime (rotateStep_pow_eq_one hn) fun p hp hpn ↦ ?_
  intro h
  have hi := congrFun (congrArg DFunLike.coe h) ⟨0, hn⟩
  rw [rotateStep_pow_apply hn, Equiv.Perm.one_apply, Fin.ext_iff] at hi
  dsimp at hi
  have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hlt : n / p < n := Nat.div_lt_self hn hp.one_lt
  rw [zero_add, Nat.mod_eq_of_lt hlt] at hi
  omega

/-- Cyclic rotation subgroup $\mathbb{Z}_n \le S_n$ acting on the vertices of the regular
$n$-gon table. -/
def rotationSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.zpowers (rotateStep n)

/-- Underlying set of table rotations for an $n$-position rotating table. -/
def rotationSet (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  (rotationSubgroup n : Set (Equiv.Perm (Fin n)))

@[simp]
lemma one_mem_rotationSet (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∈ rotationSet n :=
  (rotationSubgroup n).one_mem

lemma rotateStep_mem_rotationSet (n : ℕ) : rotateStep n ∈ rotationSet n :=
  Subgroup.mem_zpowers (rotateStep n)

lemma inv_rotateStep_pow_mem_rotationSet (n k : ℕ) :
    ((rotateStep n) ^ k)⁻¹ ∈ rotationSet n :=
  (rotationSubgroup n).inv_mem ((rotationSubgroup n).pow_mem (rotateStep_mem_rotationSet n) k)

lemma mem_rotationSet_iff_exists_pow {n : ℕ} (hn : 0 < n) (g : Equiv.Perm (Fin n)) :
    g ∈ rotationSet n ↔ ∃ k : Fin n, g = ((rotateStep n) ^ k.1)⁻¹ := by
  constructor
  · intro hg
    have hgInv : g⁻¹ ∈ rotationSubgroup n := (rotationSubgroup n).inv_mem hg
    obtain ⟨m, hm⟩ := (Subgroup.mem_zpowers_iff).mp hgInv
    have hp := zpow_mod_orderOf (rotateStep n) m
    rw [orderOf_rotateStep hn] at hp
    have hnonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
    have hmodlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hn)
    have hlt : (m % (n : ℤ)).toNat < n := by
      exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnonneg]; exact hmodlt)
    refine ⟨⟨(m % (n : ℤ)).toNat, hlt⟩, ?_⟩
    have hpow : (rotateStep n) ^ (m % (n : ℤ)).toNat = g⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, hp, hm]
    rw [hpow, inv_inv]
  · rintro ⟨k, rfl⟩
    exact inv_rotateStep_pow_mem_rotationSet n k.1

lemma natCard_rotationSubgroup {n : ℕ} (hn : 0 < n) : Nat.card (rotationSubgroup n) = n := by
  change Nat.card (Subgroup.zpowers (rotateStep n)) = n
  rw [Nat.card_zpowers, orderOf_rotateStep hn]

/-- Winning predicate for the rotating-table game with `n` counters modulo `m`. -/
def RotatingWins (n m : ℕ) (moves : List (Fin n → ZMod m)) : Prop :=
  Wins (rotationSet n) moves

lemma rotatingWins_def (n m : ℕ) (moves : List (Fin n → ZMod m)) :
    RotatingWins n m moves ↔ Wins (rotationSet n) moves := Iff.rfl

/-- Winnability predicate for the rotating-table game with `n` counters modulo `m`. -/
def CanWinRotating (n m : ℕ) : Prop :=
  CanWin n m (rotationSet n)

lemma canWinRotating_def (n m : ℕ) :
    CanWinRotating n m ↔ CanWin n m (rotationSet n) := Iff.rfl

end RotatingTable

section BaseCasesAndBrainteaser

private def enumerateOffsets {n m : ℕ} :
    (Fin n → ZMod m) → List (Fin n → ZMod m) → List (Fin n → ZMod m)
  | _, [] => []
  | cur, v :: vs => (v - cur) :: enumerateOffsets v vs

private lemma winsFrom_enumerateOffsets {n m : ℕ} {S : Set (Equiv.Perm (Fin n))}
    (hS : ∀ s ∈ S, s = 1) :
    ∀ (vs : List (Fin n → ZMod m)) (cur x : Fin n → ZMod m),
      (cur - x) ∈ vs → WinsFrom S x (enumerateOffsets cur vs)
  | [], _, _, h => by simp at h
  | v :: vs, cur, x, h => by
    by_cases hx0 : x = 0
    · subst hx0; simp [enumerateOffsets]
    · simp only [enumerateOffsets, winsFrom_cons]
      refine Or.inr fun s hs ↦ ?_
      obtain rfl := hS s hs
      rw [permAct_one]
      rcases List.mem_cons.mp h with hcv | hrest
      · have hv0 : x + (v - cur) = 0 := by
          rw [← hcv]
          ext i
          simp [sub_eq_add_neg]
        rw [hv0]
        exact winsFrom_zero S (enumerateOffsets v vs)
      · refine winsFrom_enumerateOffsets hS vs v (x + (v - cur)) ?_
        have heq : v - (x + (v - cur)) = cur - x := by
          rw [add_comm x, ← sub_sub, sub_sub_cancel]
        rwa [heq]

/-- When the table only permits the identity permutation (or more generally when `G` has order `1`),
the player can win by enumerating all `m ^ n` configurations as cumulative negation offsets. -/
theorem canWin_of_subsingleton_group {n m : ℕ} (hm : 0 < m)
    {S : Set (Equiv.Perm (Fin n))} (hS : ∀ s ∈ S, s = 1) : CanWin n m S := by
  have _ : NeZero m := ⟨hm.ne'⟩
  let xs : List (Fin n → ZMod m) := (Finset.univ : Finset (Fin n → ZMod m)).toList
  refine ⟨enumerateOffsets 0 xs, fun x ↦ winsFrom_enumerateOffsets hS xs 0 x ?_⟩
  simp [xs]

/-- When `m = 1`, every counter is already `0`, so the empty move sequence wins immediately. -/
theorem canWin_one_mod {n : ℕ} (S : Set (Equiv.Perm (Fin n))) : CanWin n 1 S := by
  refine ⟨[], fun x ↦ ?_⟩
  simp only [winsFrom_nil]
  ext i
  exact Subsingleton.elim _ _

/-- Rotating-table win when `n = 1` (`m ≥ 1`). -/
theorem canWinRotating_one_left {m : ℕ} (hm : 0 < m) : CanWinRotating 1 m := by
  refine canWin_of_subsingleton_group hm fun s _ ↦ ?_
  exact Subsingleton.elim s 1

/-- Rotating-table win when `m = 1`. -/
theorem canWinRotating_one_right (n : ℕ) : CanWinRotating n 1 :=
  canWin_one_mod (rotationSet n)

/-- Explicit 15-move sequence for the four-coin rotating-table brainteaser (`n = 4`, `m = 2`)
from Section 1 of the paper. -/
def fourCoinMoves : List (Fin 4 → ZMod 2) :=
  [ ![1, 1, 1, 1], ![0, 1, 0, 1], ![1, 1, 1, 1], ![0, 0, 1, 1],
    ![1, 1, 1, 1], ![0, 1, 0, 1], ![1, 1, 1, 1], ![0, 0, 0, 1],
    ![1, 1, 1, 1], ![0, 1, 0, 1], ![1, 1, 1, 1], ![0, 0, 1, 1],
    ![1, 1, 1, 1], ![0, 1, 0, 1], ![1, 1, 1, 1] ]

@[simp]
lemma fourCoinMoves_length : fourCoinMoves.length = 15 := rfl

end BaseCasesAndBrainteaser

end Papers.arxiv_2112_04965

end
