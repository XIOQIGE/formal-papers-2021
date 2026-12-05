module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Permutation States, `j`-Increasing Orderings, and Column-Operation Identities

This module formalizes the permutation notations, `j`-increasing server-age orderings, shift and
suffix-sorting operators (`h_i`, `g_{j,k}`, `\mathrm{Incr}_j`), coset decomposition of
`j`-increasing permutations, and the column-operation identities of Section IV-B and Appendix A
(Lemma 7) of Alireza Javani, Marwen Zorgui, and Zhiying Wang,
*Age of Information for Multiple-Source Multiple-Server Networks* (`arXiv:2106.07247v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.PermState`, `Papers.arxiv_2106_07247.IsJIncreasing`,
  `Papers.arxiv_2106_07247.IsOddPerm`, and `Papers.arxiv_2106_07247.IsEvenPerm`: permutation
  states ordering the `n` physical servers by age, `j`-increasing orderings, and odd
  (`2`-increasing) versus even permutations.
* `Papers.arxiv_2106_07247.permH`, `Papers.arxiv_2106_07247.permHInv`,
  `Papers.arxiv_2106_07247.incomingPermSet`, `Papers.arxiv_2106_07247.permG`,
  `Papers.arxiv_2106_07247.permGInv`, and `Papers.arxiv_2106_07247.permIncr`: front-insertion
  shifts `h_i`, suffix-position shifts `g_{j,k}`, and the suffix-sorting operator `\mathrm{Incr}_j`.
* `Papers.arxiv_2106_07247.isJIncreasing_permG`,
  `Papers.arxiv_2106_07247.isJIncreasing_succ_permG_iff`, and
  `Papers.arxiv_2106_07247.existsUnique_permG_of_isJIncreasing`: exact partition of
  `j`-increasing permutations as `{g_{j,k}(p) : (j+1)\text{-increasing } p,\; n - 1 - j \le k}`.
* `Papers.arxiv_2106_07247.permIncr_permH_of_lt`,
  `Papers.arxiv_2106_07247.permIncr_permH_permG_of_lt`,
  `Papers.arxiv_2106_07247.permIncr_permH_eq_permH_succ_permG`,
  `Papers.arxiv_2106_07247.permIncr_permH_eq_permH_base_permG`, and
  `Papers.arxiv_2106_07247.permIncr_permH_eq_permH_permG_of_gt`: the five column-operation
  identities relating `\mathrm{Incr}_j`, `h_i`, and `g_{j,k}`.

## Source correspondence

* Section IV-B (lines 1162-1185): `PermState`, `IsJIncreasing`, `IsOddPerm`, `IsEvenPerm`,
  `permH`, `permHInv`, `incomingPermSet`, `permG`, `permGInv`.
* Appendix A, Notations (`\label{eq:Incr_gjk}`, lines 2415-2465): `permIncr`, `permIncr_permG`,
  `isJIncreasing_permG`, `isJIncreasing_succ_permG_iff`, `existsUnique_permG_of_isJIncreasing`.
* Appendix A, Lemma 7 (`\label{lem:column operation}`, lines 2658-2684):
  `permIncr_permH_of_lt`, `permIncr_permH_permG_of_lt`, `permIncr_permH_eq_permH_succ_permG`,
  `permIncr_permH_eq_permH_base_permG`, `permIncr_permH_eq_permH_permG_of_gt`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_07247

/-! ### Permutations and `j`-Increasing Order -/

/-- A discrete state of an `n`-server heterogeneous status updating network is a permutation `q :
\mathrm{Perm}(\mathrm{Fin}\ n)` ordering the `n` physical servers by increasing age `x_{q_0} \le
x_{q_1} \le \dots \le x_{q_{n-1}}`. -/
abbrev PermState (n : ℕ) : Type := Equiv.Perm (Fin n)

/-- A permutation `q : \mathrm{PermState}\ n` is `j`-increasing if its last `j` positions are in
strictly increasing order: whenever `n - j \le a < b < n`, we have `q(a) < q(b)`. -/
def IsJIncreasing (n j : ℕ) (q : PermState n) : Prop :=
  ∀ a b : Fin n, n - j ≤ a.val → a < b → q a < q b

noncomputable instance instDecidableIsJIncreasing (n j : ℕ) (q : PermState n) :
    Decidable (IsJIncreasing n j q) :=
  Classical.propDecidable (IsJIncreasing n j q)

@[simp, grind =]
theorem isJIncreasing_def (n j : ℕ) (q : PermState n) :
    IsJIncreasing n j q ↔ ∀ a b : Fin n, n - j ≤ a.val → a < b → q a < q b := Iff.rfl

/-- A permutation state is called *odd* if it is `2`-increasing (its last two server indices
satisfy `q_{n-2} < q_{n-1}`). -/
def IsOddPerm (n : ℕ) (q : PermState n) : Prop := IsJIncreasing n 2 q

@[simp, grind =]
theorem isOddPerm_def (n : ℕ) (q : PermState n) :
    IsOddPerm n q ↔ IsJIncreasing n 2 q := Iff.rfl

/-- A permutation state is called *even* if it is not `2`-increasing. -/
def IsEvenPerm (n : ℕ) (q : PermState n) : Prop := ¬ IsJIncreasing n 2 q

@[simp, grind =]
theorem isEvenPerm_def (n : ℕ) (q : PermState n) :
    IsEvenPerm n q ↔ ¬ IsJIncreasing n 2 q := Iff.rfl

theorem isOddPerm_or_isEvenPerm (n : ℕ) (q : PermState n) :
    IsOddPerm n q ∨ IsEvenPerm n q := em (IsJIncreasing n 2 q)

theorem isJIncreasing_zero (n : ℕ) (q : PermState n) : IsJIncreasing n 0 q := by
  intro a _ ha; omega

theorem isJIncreasing_one (n : ℕ) (q : PermState n) : IsJIncreasing n 1 q := by
  intro a b ha hab; have hlt : a.val < b.val := hab; omega

theorem isJIncreasing_refl (n j : ℕ) : IsJIncreasing n j (Equiv.refl (Fin n)) :=
  fun _ _ _ hab ↦ hab

theorem IsJIncreasing.mono {n j₁ j₂ : ℕ} {q : PermState n}
    (hj : j₁ ≤ j₂) (hq : IsJIncreasing n j₂ q) : IsJIncreasing n j₁ q :=
  fun a b ha hab ↦ hq a b (by omega) hab

/-! ### Cyclic Shift Operators `h_i` and `g_{j,k}` -/

private def cycleIntervalFwd (n r : ℕ) (k : Fin n) (m : Fin n) : Fin n :=
  if r ≤ k.val then
    if m.val = r then k else if r < m.val ∧ m.val ≤ k.val then ⟨m.val - 1, by omega⟩ else m
  else m

private def cycleIntervalBwd (n r : ℕ) (k : Fin n) (m : Fin n) : Fin n :=
  if h : r ≤ k.val then
    if m.val = k.val then ⟨r, Nat.lt_of_le_of_lt h k.isLt⟩
    else if h2 : r ≤ m.val ∧ m.val < k.val then ⟨m.val + 1, Nat.lt_of_le_of_lt h2.2 k.isLt⟩ else m
  else m

private theorem cycleIntervalFwd_val (n r : ℕ) (k m : Fin n) :
    (cycleIntervalFwd n r k m).val =
      if r ≤ k.val then
        if m.val = r then k.val else if r < m.val ∧ m.val ≤ k.val then m.val - 1 else m.val
      else m.val := by dsimp [cycleIntervalFwd]; split_ifs <;> rfl

private theorem cycleIntervalBwd_val (n r : ℕ) (k m : Fin n) :
    (cycleIntervalBwd n r k m).val =
      if r ≤ k.val then
        if m.val = k.val then r else if r ≤ m.val ∧ m.val < k.val then m.val + 1 else m.val
      else m.val := by dsimp [cycleIntervalBwd]; split_ifs <;> rfl

/-- The cyclic interval shift permutation on `[r, k] \subseteq \mathrm{Fin}\ n`. -/
def cycleIntervalPerm (n r : ℕ) (k : Fin n) : PermState n where
  toFun := cycleIntervalFwd n r k
  invFun := cycleIntervalBwd n r k
  left_inv m := by
    apply Fin.ext; simp only [cycleIntervalFwd_val, cycleIntervalBwd_val]; split_ifs <;> omega
  right_inv m := by
    apply Fin.ext; simp only [cycleIntervalFwd_val, cycleIntervalBwd_val]; split_ifs <;> omega

@[simp]
theorem cycleIntervalPerm_apply_val (n r : ℕ) (k m : Fin n) :
    (cycleIntervalPerm n r k m).val = if r ≤ k.val then
        if m.val = r then k.val else if r < m.val ∧ m.val ≤ k.val then m.val - 1 else m.val
      else m.val := cycleIntervalFwd_val n r k m

@[simp]
theorem cycleIntervalPerm_symm_apply_val (n r : ℕ) (k m : Fin n) :
    ((cycleIntervalPerm n r k).symm m).val = if r ≤ k.val then
        if m.val = k.val then r else if r ≤ m.val ∧ m.val < k.val then m.val + 1 else m.val
      else m.val := cycleIntervalBwd_val n r k m

/-- The front-insertion index permutation on `\mathrm{Fin}\ n` that sends `0 \mapsto i`, `m \mapsto
m - 1` for `1 \le m \le i`, and fixes `m > i`. -/
def cycleFrontPerm (n : ℕ) (i : Fin n) : PermState n := cycleIntervalPerm n 0 i

@[simp]
theorem cycleFrontPerm_apply_val (n : ℕ) (i m : Fin n) :
    (cycleFrontPerm n i m).val =
      if m.val = 0 then i.val else if m.val ≤ i.val then m.val - 1 else m.val := by
  change (cycleIntervalPerm n 0 i m).val = _; rw [cycleIntervalPerm_apply_val]; split_ifs <;> omega

@[simp]
theorem cycleFrontPerm_symm_apply_val (n : ℕ) (i m : Fin n) :
    ((cycleFrontPerm n i).symm m).val =
      if m.val = i.val then 0 else if m.val < i.val then m.val + 1 else m.val := by
  change ((cycleIntervalPerm n 0 i).symm m).val = _
  rw [cycleIntervalPerm_symm_apply_val]; split_ifs <;> omega

@[simp]
theorem cycleFrontPerm_apply_zero {n : ℕ} [NeZero n] (i : Fin n) :
    cycleFrontPerm n i 0 = i := by ext; simp

@[simp]
theorem cycleFrontPerm_symm_apply_self {n : ℕ} [NeZero n] (i : Fin n) :
    (cycleFrontPerm n i).symm i = 0 := by ext; simp

@[simp]
theorem cycleFrontPerm_zero {n : ℕ} [NeZero n] :
    cycleFrontPerm n 0 = Equiv.refl (Fin n) := by
  apply Equiv.ext; intro m; apply Fin.ext; rw [cycleFrontPerm_apply_val]
  change (if m.val = 0 then 0 else if m.val ≤ 0 then m.val - 1 else m.val) = m.val
  split_ifs <;> omega

/-- The operator `h_i(q) = (q_i, q_0, \dots, q_{i-1}, q_{i+1}, \dots, q_{n-1})` that moves the
`i`-th entry of permutation `q` to the front (`0`-th position) and shifts positions `0, \dots, i-1`
right by `1`. -/
def permH {n : ℕ} (i : Fin n) (q : PermState n) : PermState n := (cycleFrontPerm n i).trans q

/-- The inverse operator `h_i^{-1}(q) = (q_1, \dots, q_i, q_0, q_{i+1}, \dots, q_{n-1})` that moves
the `0`-th entry of permutation `q` to position `i` and shifts positions `1, \dots, i` left by `1`.
-/
def permHInv {n : ℕ} (i : Fin n) (q : PermState n) : PermState n :=
  (cycleFrontPerm n i).symm.trans q

@[grind =]
theorem permH_def {n : ℕ} (i : Fin n) (q : PermState n) :
    permH i q = (cycleFrontPerm n i).trans q := by unfold permH; rfl

@[grind =]
theorem permHInv_def {n : ℕ} (i : Fin n) (q : PermState n) :
    permHInv i q = (cycleFrontPerm n i).symm.trans q := by unfold permHInv; rfl

@[simp, grind =]
theorem permH_permHInv {n : ℕ} (i : Fin n) (q : PermState n) :
    permH i (permHInv i q) = q := by ext m; simp [permH, permHInv]

@[simp, grind =]
theorem permHInv_permH {n : ℕ} (i : Fin n) (q : PermState n) :
    permHInv i (permH i q) = q := by ext m; simp [permH, permHInv]

theorem eq_permH_iff_eq_permHInv {n : ℕ} (i : Fin n) (q p : PermState n) :
    q = permH i p ↔ p = permHInv i q :=
  ⟨fun h ↦ by rw [h, permHInv_permH], fun h ↦ by rw [h, permH_permHInv]⟩

@[simp, grind =]
theorem permH_zero {n : ℕ} [NeZero n] (q : PermState n) : permH 0 q = q := by ext m; simp [permH]

@[simp, grind =]
theorem permHInv_zero {n : ℕ} [NeZero n] (q : PermState n) : permHInv 0 q = q := by
  ext m; simp [permHInv]

@[simp, grind =]
theorem permH_apply_zero {n : ℕ} [NeZero n] (i : Fin n) (q : PermState n) :
    permH i q 0 = q i := by simp [permH]

@[simp, grind =]
theorem permHInv_apply_self {n : ℕ} [NeZero n] (i : Fin n) (q : PermState n) :
    permHInv i q i = q 0 := by simp [permHInv]

theorem permH_apply_first {n : ℕ} (i : Fin n) (q : PermState n) : permH i q ⟨0, i.pos⟩ = q i := by
  have h : cycleFrontPerm n i ⟨0, i.pos⟩ = i := by ext; simp
  simp [permH, h]

theorem permH_apply_of_gt {n : ℕ} {i m : Fin n} (q : PermState n) (hm : i.val < m.val) :
    permH i q m = q m := by
  dsimp [permH]; congr 1; apply Fin.ext; rw [cycleFrontPerm_apply_val]; split_ifs <;> omega

theorem permHInv_apply_of_gt {n : ℕ} {i m : Fin n} (q : PermState n) (hm : i.val < m.val) :
    permHInv i q m = q m := by
  dsimp [permHInv]; congr 1; apply Fin.ext; rw [cycleFrontPerm_symm_apply_val]; split_ifs <;> omega

theorem permH_injective_left {n : ℕ} (p : PermState n) :
    Function.Injective (fun i : Fin n ↦ permH i p) := by
  intro i₁ i₂ h
  have h0 : permH i₁ p ⟨0, i₁.pos⟩ = permH i₂ p ⟨0, i₁.pos⟩ := congrArg (· ⟨0, i₁.pos⟩) h
  rw [permH_apply_first, permH_apply_first] at h0; exact p.injective h0

theorem permHInv_injective_left {n : ℕ} (q : PermState n) :
    Function.Injective (fun i : Fin n ↦ permHInv i q) := by
  intro i₁ i₂ h
  have h1 : (cycleFrontPerm n i₁).symm i₁ = (cycleFrontPerm n i₂).symm i₁ :=
    q.injective (congrArg (· i₁) h)
  have hval := congrArg Fin.val h1; simp only [cycleFrontPerm_symm_apply_val, ↓reduceIte] at hval
  apply Fin.ext; split_ifs at hval <;> omega

theorem permH_ne_self_of_pos {n : ℕ} {i : Fin n} (hi : 1 ≤ i.val) (p : PermState n) :
    permH i p ≠ p := by
  intro h; have h0 : permH i p ⟨0, i.pos⟩ = p ⟨0, i.pos⟩ := congrArg (· ⟨0, i.pos⟩) h
  rw [permH_apply_first] at h0; have hval : i.val = 0 := congrArg Fin.val (p.injective h0); omega

/-- The set `H_q^{-1} = \{h_i^{-1}(q) : i \in \mathrm{Fin}\ n\}` of incoming discrete states into
state `q` under update arrivals. -/
def incomingPermSet {n : ℕ} (q : PermState n) : Finset (PermState n) :=
  Finset.univ.image (fun i : Fin n ↦ permHInv i q)

@[simp, grind =]
theorem mem_incomingPermSet {n : ℕ} (q p : PermState n) :
    p ∈ incomingPermSet q ↔ ∃ i : Fin n, permHInv i q = p := by simp [incomingPermSet]

theorem sum_incomingPermSet {n : ℕ} (q : PermState n) (f : PermState n → ℝ) :
    ∑ p ∈ incomingPermSet q, f p = ∑ i : Fin n, f (permHInv i q) :=
  Finset.sum_image fun _ _ _ _ hij ↦ permHInv_injective_left q hij

/-- The position-shift operator `g_{j,k}(q)` that moves position `k` (`n - 1 - j \le k`) to
position `n - 1 - j` and shifts positions `n - 1 - j, \dots, k - 1` right by `1`. -/
def permG (n j : ℕ) (k : Fin n) (q : PermState n) : PermState n :=
  (cycleIntervalPerm n (n - 1 - j) k).trans q

/-- The inverse position-shift operator `g_{j,k}^{-1}(q)`. -/
def permGInv (n j : ℕ) (k : Fin n) (q : PermState n) : PermState n :=
  (cycleIntervalPerm n (n - 1 - j) k).symm.trans q

@[simp, grind =]
theorem permG_permGInv (n j : ℕ) (k : Fin n) (q : PermState n) :
    permG n j k (permGInv n j k q) = q := by ext m; simp [permG, permGInv]

@[simp, grind =]
theorem permGInv_permG (n j : ℕ) (k : Fin n) (q : PermState n) :
    permGInv n j k (permG n j k q) = q := by ext m; simp [permG, permGInv]

theorem permG_apply_of_lt {n j : ℕ} {k m : Fin n} (q : PermState n) (hm : m.val < n - 1 - j) :
    permG n j k q m = q m := by
  dsimp [permG]; congr 1; ext; rw [cycleIntervalPerm_apply_val]; split_ifs <;> omega

theorem permG_apply_base {n j : ℕ} {k m : Fin n} (q : PermState n)
    (hk : n - 1 - j ≤ k.val) (hm : m.val = n - 1 - j) : permG n j k q m = q k := by
  dsimp [permG]; congr 1; ext; rw [cycleIntervalPerm_apply_val]; split_ifs; omega

theorem permG_apply_of_gt {n j : ℕ} {k m : Fin n} (q : PermState n) (hm : k.val < m.val) :
    permG n j k q m = q m := by
  dsimp [permG]; congr 1; ext; rw [cycleIntervalPerm_apply_val]; split_ifs <;> omega

@[simp]
theorem permG_base_eq_self {n j : ℕ} {k : Fin n} (q : PermState n) (hk : k.val = n - 1 - j) :
    permG n j k q = q := by
  apply Equiv.ext; intro m; dsimp [permG]; congr 1; apply Fin.ext
  rw [cycleIntervalPerm_apply_val]; split_ifs <;> omega

theorem permG_injective_left {n j : ℕ} (p : PermState n)
    {k₁ k₂ : Fin n} (hk₁ : n - 1 - j ≤ k₁.val) (hk₂ : n - 1 - j ≤ k₂.val)
    (h : permG n j k₁ p = permG n j k₂ p) : k₁ = k₂ := by
  have hb : n - 1 - j < n := Nat.lt_of_le_of_lt hk₁ k₁.isLt
  have hm := congrArg (· ⟨n - 1 - j, hb⟩) h
  rw [permG_apply_base p hk₁ rfl, permG_apply_base p hk₂ rfl] at hm
  exact p.injective hm

/-! ### Suffix-Sorting Operator `\mathrm{Incr}_j` and Coset Decomposition -/

private def incrKey (n j : ℕ) (q : PermState n) (a : Fin n) : ℕ :=
  if a.val < n - j then a.val else n + (q a).val

private theorem incrKey_injective (n j : ℕ) (q : PermState n) :
    Function.Injective (incrKey n j q) := by
  intro a b hab; dsimp [incrKey] at hab; split_ifs at hab with ha hb hb
  · exact Fin.ext hab
  · exfalso; omega
  · exfalso; omega
  · exact q.injective (Fin.ext (by omega))

private theorem monotone_incrKey_iff_isJIncreasing (n j : ℕ) (q : PermState n) :
    Monotone (incrKey n j q) ↔ IsJIncreasing n j q := by
  constructor
  · intro hmono a b ha hab; have hle := hmono (le_of_lt hab); have hlt : a.val < b.val := hab
    dsimp [incrKey] at hle; split_ifs at hle
    · omega
    · omega
    · omega
    · have hne : (q a).val ≠ (q b).val := fun heq ↦ (ne_of_lt hab) (q.injective (Fin.ext heq))
      change (q a).val < (q b).val; omega
  · intro hinc a b hab; dsimp [incrKey]; split_ifs with ha hb hb
    · exact hab
    · omega
    · exfalso; have : a.val ≤ b.val := hab; omega
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hq : (q a).val < (q b).val := hinc a b (by omega) hlt; omega

private theorem strictMono_fin_id_le {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) (a : Fin n) :
    a.val ≤ f a := by
  obtain ⟨k, hk⟩ := a
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.lt_of_le_of_lt (ih (by omega)) (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))

private theorem sort_incrKey_apply_of_lt (n j : ℕ) (q : PermState n) {a : Fin n}
    (ha : a.val < n - j) : Tuple.sort (incrKey n j q) a = a := by
  let σ := Tuple.sort (incrKey n j q); let f := incrKey n j q ∘ σ
  have hstrict : StrictMono f := (Tuple.monotone_sort (incrKey n j q)).strictMono_of_injective
      ((incrKey_injective n j q).comp σ.injective)
  have hsymm_val : ∀ c : Fin n, c.val < n - j → f (σ.symm c) = c.val := by
    intro c hc
    have h1 : f (σ.symm c) = incrKey n j q c := by simp [f, σ]
    rw [h1, incrKey]; split_ifs; rfl
  have hsymm_le : (σ.symm a).val ≤ a.val := by
    have h1 := strictMono_fin_id_le hstrict (σ.symm a); rwa [hsymm_val a ha] at h1
  have hge : ∀ k (hk : k < n), k < n - j → k ≤ (σ.symm ⟨k, hk⟩).val := by
    intro k; induction k with
    | zero => intros; exact Nat.zero_le _
    | succ k ih =>
      intro hk hlt; have hprev := ih (by omega) (by omega)
      have hlt_f : f (σ.symm ⟨k, by omega⟩) < f (σ.symm ⟨k + 1, hk⟩) := by
        rw [hsymm_val ⟨k, by omega⟩ (by simpa using by omega),
          hsymm_val ⟨k + 1, hk⟩ (by simpa using hlt)]; exact Nat.lt_succ_self k
      have hlt_σ : (σ.symm ⟨k, by omega⟩).val < (σ.symm ⟨k + 1, hk⟩).val :=
        hstrict.lt_iff_lt.mp hlt_f
      omega
  have hsymm_eq : σ.symm a = a := Fin.ext (le_antisymm hsymm_le (hge a.val a.isLt ha))
  exact σ.eq_symm_apply.mp hsymm_eq.symm

private theorem not_lt_sort_incrKey_of_le (n j : ℕ) (q : PermState n) {a : Fin n}
    (ha : n - j ≤ a.val) : ¬ (Tuple.sort (incrKey n j q) a).val < n - j := by
  intro hlt
  have hab : Tuple.sort (incrKey n j q) a = a :=
    (Tuple.sort (incrKey n j q)).injective (sort_incrKey_apply_of_lt n j q hlt)
  rw [hab] at hlt; omega

/-- The suffix-sorting operator `\mathrm{Incr}_j(q)` that reorders the last `j` positions of
permutation `q` into strictly increasing order while preserving the first `n - j` positions. -/
def permIncr (n j : ℕ) (q : PermState n) : PermState n := (Tuple.sort (incrKey n j q)).trans q

theorem permIncr_apply_of_lt {n j : ℕ} (q : PermState n) {a : Fin n} (ha : a.val < n - j) :
    permIncr n j q a = q a := by dsimp [permIncr]; rw [sort_incrKey_apply_of_lt n j q ha]

private theorem incrKey_permIncr (n j : ℕ) (q : PermState n) :
    incrKey n j (permIncr n j q) = incrKey n j q ∘ Tuple.sort (incrKey n j q) := by
  ext a; dsimp [incrKey, permIncr]; split_ifs with h1 h2 h2
  · rw [sort_incrKey_apply_of_lt n j q h1]
  · exfalso; rw [sort_incrKey_apply_of_lt n j q h1] at h2; exact h2 h1
  · exfalso; exact not_lt_sort_incrKey_of_le n j q (by omega) h2
  · rfl

theorem isJIncreasing_permIncr (n j : ℕ) (q : PermState n) :
    IsJIncreasing n j (permIncr n j q) := by
  rw [← monotone_incrKey_iff_isJIncreasing, incrKey_permIncr]
  exact Tuple.monotone_sort (incrKey n j q)

/-- Two `j`-increasing permutations of `\mathrm{Fin}\ n` that agree on the first `n - j` positions
are equal. -/
theorem eq_of_isJIncreasing_of_prefix_eq {n j : ℕ} {q₁ q₂ : PermState n}
    (hq₁ : IsJIncreasing n j q₁) (hq₂ : IsJIncreasing n j q₂)
    (hpref : ∀ a : Fin n, a.val < n - j → q₁ a = q₂ a) : q₁ = q₂ := by
  let σ : PermState n := q₂.trans q₁.symm
  have hσ_fix : ∀ a : Fin n, a.val < n - j → σ a = a := by
    intro a ha; apply q₁.injective; dsimp [σ]; rw [q₁.apply_symm_apply, hpref a ha]
  have hσ_ge : ∀ a : Fin n, n - j ≤ a.val → ¬ (σ a).val < n - j := by
    intro a ha hlt; have heq := σ.injective (hσ_fix (σ a) hlt); rw [heq] at hlt; omega
  have hkey_comp : incrKey n j q₁ ∘ σ = incrKey n j q₂ := by
    ext a; dsimp [incrKey]; split_ifs with h1 h2 h2
    · rw [hσ_fix a h2]
    · exfalso; exact hσ_ge a (by omega) h1
    · exfalso; rw [hσ_fix a h2] at h1; exact h1 h2
    · dsimp [σ]; rw [q₁.apply_symm_apply]
  have hm₁ : Monotone (incrKey n j q₁ ∘ Equiv.refl (Fin n)) := by
    simpa using (monotone_incrKey_iff_isJIncreasing n j q₁).mpr hq₁
  have hm₂ : Monotone (incrKey n j q₁ ∘ σ) := by
    rw [hkey_comp]; exact (monotone_incrKey_iff_isJIncreasing n j q₂).mpr hq₂
  have hkey_eq : incrKey n j q₁ = incrKey n j q₂ := by
    simpa [hkey_comp] using Tuple.unique_monotone hm₁ hm₂
  ext a
  by_cases ha : a.val < n - j
  · exact congrArg Fin.val (hpref a ha)
  · have hka := congrFun hkey_eq a; dsimp [incrKey] at hka; split_ifs at hka; omega

theorem eq_refl_of_isJIncreasing_self {n : ℕ} {q : PermState n} (hq : IsJIncreasing n n q) :
    q = Equiv.refl (Fin n) :=
  eq_of_isJIncreasing_of_prefix_eq hq (isJIncreasing_refl n n) fun a ha ↦ by omega

theorem permIncr_eq_iff_of_isJIncreasing {n j : ℕ} {q p : PermState n} (hp : IsJIncreasing n j p) :
    permIncr n j q = p ↔ ∀ a : Fin n, a.val < n - j → q a = p a := by
  constructor
  · rintro rfl a ha; exact (permIncr_apply_of_lt q ha).symm
  · intro hpref
    refine eq_of_isJIncreasing_of_prefix_eq (isJIncreasing_permIncr n j q) hp fun a ha ↦ ?_
    rw [permIncr_apply_of_lt q ha, hpref a ha]

theorem permIncr_eq_permIncr_iff {n j : ℕ} (q₁ q₂ : PermState n) :
    permIncr n j q₁ = permIncr n j q₂ ↔ ∀ a : Fin n, a.val < n - j → q₁ a = q₂ a := by
  rw [permIncr_eq_iff_of_isJIncreasing (isJIncreasing_permIncr n j q₂)]
  exact ⟨fun h a ha ↦ by rw [h a ha, permIncr_apply_of_lt q₂ ha],
    fun h a ha ↦ by rw [h a ha, permIncr_apply_of_lt q₂ ha]⟩

theorem permIncr_eq_self_of_isJIncreasing {n j : ℕ} {q : PermState n}
    (hq : IsJIncreasing n j q) : permIncr n j q = q :=
  (permIncr_eq_iff_of_isJIncreasing hq).mpr fun _ _ ↦ rfl

@[simp, grind =]
theorem permIncr_zero (n : ℕ) (q : PermState n) : permIncr n 0 q = q :=
  permIncr_eq_self_of_isJIncreasing (isJIncreasing_zero n q)

@[simp, grind =]
theorem permIncr_one (n : ℕ) (q : PermState n) : permIncr n 1 q = q :=
  permIncr_eq_self_of_isJIncreasing (isJIncreasing_one n q)

@[simp, grind =]
theorem permIncr_permIncr_of_le {n j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (q : PermState n) :
    permIncr n j₂ (permIncr n j₁ q) = permIncr n j₂ q := by
  rw [permIncr_eq_permIncr_iff]; intro a ha; exact permIncr_apply_of_lt q (by omega)

/-- For any `(j+1)`-increasing permutation `p` and position `k`, applying
`\mathrm{Incr}_{j+1}` to `g_{j,k}(p)` recovers `p`. -/
theorem permIncr_permG {n j : ℕ} (k : Fin n) {p : PermState n}
    (hp : IsJIncreasing n (j + 1) p) :
    permIncr n (j + 1) (permG n j k p) = p := by
  rw [permIncr_eq_iff_of_isJIncreasing hp]
  intro a ha; exact permG_apply_of_lt p (by omega)

/-- For `j + 1 \le n`, any `(j+1)`-increasing permutation `p`, and `n - 1 - j \le k`, `g_{j,k}(p)`
is `j`-increasing. -/
theorem isJIncreasing_permG {n j : ℕ} (hjn : j + 1 ≤ n) {k : Fin n} {p : PermState n}
    (hp : IsJIncreasing n (j + 1) p) (hk : n - 1 - j ≤ k.val) :
    IsJIncreasing n j (permG n j k p) := by
  intro a b ha hab
  have hlt : a.val < b.val := hab
  have hga : permG n j k p a =
      p ⟨if a.val ≤ k.val then a.val - 1 else a.val, by split_ifs <;> omega⟩ := by
    dsimp [permG]; congr 1; apply Fin.ext; dsimp only
    rw [cycleIntervalPerm_apply_val]; split_ifs <;> omega
  have hgb : permG n j k p b =
      p ⟨if b.val ≤ k.val then b.val - 1 else b.val, by split_ifs <;> omega⟩ := by
    dsimp [permG]; congr 1; apply Fin.ext; dsimp only
    rw [cycleIntervalPerm_apply_val]; split_ifs <;> omega
  rw [hga, hgb]; apply hp
  · change n - (j + 1) ≤ if a.val ≤ k.val then a.val - 1 else a.val; split_ifs <;> omega
  · rw [Fin.mk_lt_mk]; split_ifs <;> omega

/-- For `1 \le j`, `j + 1 \le n`, `(j+1)`-increasing `p`, and `n - 1 - j \le k`, `g_{j,k}(p)` is
`(j+1)`-increasing if and only if `k = n - 1 - j`. -/
theorem isJIncreasing_succ_permG_iff {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    {k : Fin n} {p : PermState n} (hp : IsJIncreasing n (j + 1) p) (hk : n - 1 - j ≤ k.val) :
    IsJIncreasing n (j + 1) (permG n j k p) ↔ k.val = n - 1 - j := by
  constructor
  · intro hinc
    by_contra hne
    have hgt : n - 1 - j < k.val := by omega
    let a : Fin n := ⟨n - 1 - j, by omega⟩
    let b : Fin n := ⟨n - j, by omega⟩
    have hab : a < b := Fin.mk_lt_mk.mpr (by omega)
    have hlt := hinc a b (by change n - (j + 1) ≤ n - 1 - j; omega) hab
    have hga : permG n j k p a = p k := permG_apply_base p hk rfl
    have hgb : permG n j k p b = p a := by
      dsimp [permG]; congr 1; apply Fin.ext
      rw [cycleIntervalPerm_apply_val]
      change (if n - 1 - j ≤ k.val then
        if n - j = n - 1 - j then k.val
        else if n - 1 - j < n - j ∧ n - j ≤ k.val then n - j - 1 else n - j
        else n - j) = n - 1 - j
      split_ifs <;> omega
    rw [hga, hgb] at hlt
    have hpa : p a < p k := hp a k (by change n - (j + 1) ≤ n - 1 - j; omega) hgt
    exact lt_asymm hlt hpa
  · intro hk_eq
    rw [permG_base_eq_self p hk_eq]
    exact hp

/-- Exact coset decomposition of `j`-increasing permutations: for `j + 1 \le n`, every
`j`-increasing permutation `q` can be written uniquely as `q = g_{j,k}(p)` for a `(j+1)`-increasing
permutation `p = \mathrm{Incr}_{j+1}(q)` and an index `k` with `n - 1 - j \le k`. -/
theorem existsUnique_permG_of_isJIncreasing {n j : ℕ} (hjn : j + 1 ≤ n)
    {q : PermState n} (hq : IsJIncreasing n j q) :
    ∃! pk : PermState n × Fin n,
      IsJIncreasing n (j + 1) pk.1 ∧ n - 1 - j ≤ pk.2.val ∧ permG n j pk.2 pk.1 = q := by
  let p := permIncr n (j + 1) q
  have hp : IsJIncreasing n (j + 1) p := isJIncreasing_permIncr n (j + 1) q
  let baseIdx : Fin n := ⟨n - 1 - j, by omega⟩
  let k : Fin n := p.symm (q baseIdx)
  have hk : n - 1 - j ≤ k.val := by
    by_contra hlt
    have hpk : p k = q k := permIncr_apply_of_lt q (by omega)
    have hpk' : p k = q baseIdx := p.apply_symm_apply _
    have hk_eq : k = baseIdx := q.injective (hpk.symm.trans hpk')
    have : k.val = n - 1 - j := congrArg Fin.val hk_eq
    omega
  have hgp : permG n j k p = q := by
    refine eq_of_isJIncreasing_of_prefix_eq (isJIncreasing_permG hjn hp hk) hq fun a ha ↦ ?_
    by_cases hlt : a.val < n - 1 - j
    · rw [permG_apply_of_lt p hlt, permIncr_apply_of_lt q (by omega)]
    · have ha_eq : a = baseIdx := Fin.ext (by change a.val = n - 1 - j; omega)
      rw [ha_eq, permG_apply_base p hk rfl]
      exact p.apply_symm_apply _
  refine ⟨(p, k), ⟨hp, hk, hgp⟩, ?_⟩
  rintro ⟨p', k'⟩ ⟨hp', hk', hgp'⟩
  have hp_eq : p' = p := by
    simpa [p, hgp'] using (permIncr_permG k' hp').symm
  subst hp_eq
  have hk_eq : k' = k := permG_injective_left p hk' hk (hgp'.trans hgp.symm)
  subst hk_eq
  rfl

/-! ### Column Operation Identities -/

/-- If `p` is `(j+1)`-increasing and `i < n - 1 - j`, then `h_i(p)` is already `j`-increasing and
hence fixed by `\mathrm{Incr}_j`. -/
theorem isJIncreasing_permH_of_lt {n j : ℕ} {i : Fin n} {p : PermState n}
    (hp : IsJIncreasing n (j + 1) p) (hi : i.val < n - 1 - j) : IsJIncreasing n j (permH i p) := by
  intro a b ha hab
  have ha_gt : i.val < a.val := by omega
  have hb_gt : i.val < b.val := lt_trans ha_gt hab
  rw [permH_apply_of_gt p ha_gt, permH_apply_of_gt p hb_gt]
  exact hp a b (by omega) hab

/-- First column-operation identity: for `(j+1)`-increasing `p` and `i < n - 1 - j`,
`\mathrm{Incr}_j(h_i(p)) = h_i(p)`. -/
theorem permIncr_permH_of_lt {n j : ℕ} {i : Fin n} {p : PermState n}
    (hp : IsJIncreasing n (j + 1) p) (hi : i.val < n - 1 - j) :
    permIncr n j (permH i p) = permH i p :=
  permIncr_eq_self_of_isJIncreasing (isJIncreasing_permH_of_lt hp hi)

/-- For `i < n - 1 - j \le k`, the front-shift `h_i` and suffix-shift `g_{j,k}` commute:
`h_i(g_{j,k}(p)) = g_{j,k}(h_i(p))`. -/
theorem permH_permG_comm_of_lt {n j : ℕ} {i k : Fin n} (p : PermState n)
    (hi : i.val < n - 1 - j) : permH i (permG n j k p) = permG n j k (permH i p) := by
  apply Equiv.ext; intro m; dsimp [permH, permG]; congr 1; apply Fin.ext
  simp only [cycleFrontPerm_apply_val, cycleIntervalPerm_apply_val]; split_ifs <;> omega

/-- Second column-operation identity: for `(j+1)`-increasing `p`, `i < n - 1 - j`, and `n - 1 - j <
k`, `\mathrm{Incr}_j(h_i(g_{j,k}(p))) = g_{j,k}(h_i(p))`. -/
theorem permIncr_permH_permG_of_lt {n j : ℕ} {i k : Fin n} {p : PermState n}
    (hp : IsJIncreasing n (j + 1) p) (hi : i.val < n - 1 - j) (hk : n - 1 - j < k.val) :
    permIncr n j (permH i (permG n j k p)) = permG n j k (permH i p) := by
  rw [permH_permG_comm_of_lt p hi]
  refine permIncr_eq_self_of_isJIncreasing fun a b ha hab ↦ ?_
  have hga : permG n j k (permH i p) a =
      p ⟨if a.val ≤ k.val then a.val - 1 else a.val, by split_ifs <;> omega⟩ := by
    dsimp [permG, permH]; congr 1; apply Fin.ext
    simp only [cycleFrontPerm_apply_val, cycleIntervalPerm_apply_val]; split_ifs <;> omega
  have hgb : permG n j k (permH i p) b =
      p ⟨if b.val ≤ k.val then b.val - 1 else b.val, by split_ifs <;> omega⟩ := by
    dsimp [permG, permH]; congr 1; apply Fin.ext
    simp only [cycleFrontPerm_apply_val, cycleIntervalPerm_apply_val]; split_ifs <;> omega
  rw [hga, hgb]; apply hp
  · change n - (j + 1) ≤ if a.val ≤ k.val then a.val - 1 else a.val; split_ifs <;> omega
  · rw [Fin.mk_lt_mk]; have : a.val < b.val := hab; split_ifs <;> omega

/-- Third column-operation identity: for `n - 1 - j \le i < k`,
`\mathrm{Incr}_j(h_i(p)) = \mathrm{Incr}_j(h_{i+1}(g_{j,k}(p)))`. -/
theorem permIncr_permH_eq_permH_succ_permG {n j : ℕ} {i k : Fin n} (p : PermState n)
    (hij : n - 1 - j ≤ i.val) (hik : i.val < k.val) :
    permIncr n j (permH i p) = permIncr n j (permH ⟨i.val + 1, by omega⟩ (permG n j k p)) := by
  rw [permIncr_eq_permIncr_iff]; intro a ha; dsimp [permH, permG]; congr 1; apply Fin.ext
  simp only [cycleFrontPerm_apply_val, cycleIntervalPerm_apply_val]; split_ifs <;> omega

/-- Fourth column-operation identity: for `n - 1 - j \le k`,
`\mathrm{Incr}_j(h_k(p)) = \mathrm{Incr}_j(h_{n-1-j}(g_{j,k}(p)))`. -/
theorem permIncr_permH_eq_permH_base_permG {n j : ℕ} {k : Fin n} (p : PermState n)
    (hk : n - 1 - j ≤ k.val) :
    permIncr n j (permH k p) = permIncr n j (permH ⟨n - 1 - j, by omega⟩ (permG n j k p)) := by
  rw [permIncr_eq_permIncr_iff]; intro a ha; dsimp [permH, permG]; congr 1; apply Fin.ext
  simp only [cycleFrontPerm_apply_val, cycleIntervalPerm_apply_val]; split_ifs <;> omega

/-- Fifth column-operation identity: for `n - 1 - j \le k < i`,
`\mathrm{Incr}_j(h_i(p)) = \mathrm{Incr}_j(h_i(g_{j,k}(p)))`. -/
theorem permIncr_permH_eq_permH_permG_of_gt {n j : ℕ} {i k : Fin n} (p : PermState n)
    (hk : n - 1 - j ≤ k.val) (hki : k.val < i.val) :
    permIncr n j (permH i p) = permIncr n j (permH i (permG n j k p)) := by
  rw [permIncr_eq_permIncr_iff]; intro a ha; dsimp [permH, permG]; congr 1; apply Fin.ext
  simp only [cycleFrontPerm_apply_val, cycleIntervalPerm_apply_val]; split_ifs <;> omega

end Papers.arxiv_2106_07247

end
