module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhard Aichinger, Bernardo Rossi, "On the
   number of universal algebraic geometries", arXiv:2107.11063,
   https://arxiv.org/abs/2107.11063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Universal.Clone.AlgebraicGeometry
public import PaperLib.Algebra.Universal.Clone.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Janov--Mučnik Clones and Continuum-Many Algebraic Geometries on a 3-Element Set

This module formalizes Section 5 (up through the continuum cardinality theorem on a 3-element
set) of Erhard Aichinger and Bernardo Rossi, *On the number of universal algebraic geometries*
(`arXiv:2107.11063`), modeled canonically on `Z = Fin 3`.

## Main declarations

- `janovTuple`, `janovSet`, `janovSet_def`, `janovSet_one`, `mem_janovSet_iff_of_two_le`,
  `const_notMem_janovSet`: the Janov--Mučnik sets $D_m \subseteq (\mathrm{Fin}\ 3)^m$.
- `JanovF`, `janovF_def`, `mem_janovF_iff`, `BelongsUpToInessential`, `JanovFPrime`,
  `janovFPrime_def`, `mem_janovFPrime_iff`: the sets $F_n$ and $F'$.
- `eq_zero_of_mem_janovF_of_essArity_le_one`, `essArity_eq_of_mem_janovF_of_pos`,
  `mem_bot_of_mem_janovFPrime_of_essArity_eq_one`, `minorOp_mem_janovFPrime_of_mem_janovF`,
  `minorOp_mem_janovFPrime`: structural properties of $F$ and $F'$.
- `starOp`, `janovFPrimeClone`, `mem_janovFPrimeClone_ops_iff`: closure of $F'$ under
  superposition via binary $\star$-composition.
- `janovOp`, `janovLang`, `janovStructure`, `janovClone`, `janovClone_le_janovFPrimeClone`,
  `janovClone_eq_zero_of_const`, `janovClone_mem_bot_of_essArity_eq_one`,
  `janovClone_shape_of_two_le`: the Janov--Mučnik algebras $\mathbf{Z}_I$ and operation shapes.
- `opGraph_isAlgSet_janovClone_iff`, `card_algEquivQuot_fin_three`: separation of algebraic
  geometries for distinct $I \subseteq \mathbb{N} \setminus \{1\}$ and the exact continuum count
  $|\mathcal{L}_{\mathrm{Fin}\ 3} / {\sim_{\mathrm{alg}}}| = \mathfrak{c}$ under standard Lean
  axioms.

## Source correspondence

Formalizes Section 5 (``) through
`` of
`On_The_Number_Of_Universal_Algebraic_Geometries.tex`:
- `janovTuple`, `janovSet`, `JanovF`, `BelongsUpToInessential`, `JanovFPrime`: $D_m, F_n, F, F'$.
- ``: `eq_zero_of_mem_janovF_of_essArity_le_one`,
  `essArity_eq_of_mem_janovF_of_pos`, `mem_bot_of_mem_janovFPrime_of_essArity_eq_one`,
  `minorOp_mem_janovFPrime_of_mem_janovF`, `minorOp_mem_janovFPrime`.
- ``: `starOp`, `janovFPrimeClone`.
- ``: `janovClone_eq_zero_of_const`,
  `janovClone_mem_bot_of_essArity_eq_one`, `janovClone_shape_of_two_le`.
- ``: `opGraph_isAlgSet_janovClone_iff`.
- ``: `card_algEquivQuot_fin_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_11063

open PaperLib

section JanovSets

private lemma exists_ne_fin {m : ℕ} (hm : 2 ≤ m) (r : Fin m) : ∃ s : Fin m, s ≠ r := by
  by_cases h0 : r.val = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩

/-- The `r`-th Janov--Mučnik `m`-tuple over `Fin 3`, having `1` at coordinate `r` and `2`
elsewhere. -/
def janovTuple (m : ℕ) (r : Fin m) : Fin m → Fin 3 := fun j ↦ if j = r then 1 else 2

/-- Definitional unfolding of `janovTuple`. -/
lemma janovTuple_def (m : ℕ) (r : Fin m) :
    janovTuple m r = fun j ↦ if j = r then 1 else 2 := rfl

@[simp, grind =]
lemma janovTuple_apply (m : ℕ) (r j : Fin m) :
    janovTuple m r j = if j = r then 1 else 2 := rfl

/-- The Janov--Mučnik set $D_m \subseteq (\mathrm{Fin}\ 3)^m$: empty for `m ≤ 1` and the range of
`janovTuple m` for `2 ≤ m`. -/
def janovSet (m : ℕ) : Set (Fin m → Fin 3) :=
  if 2 ≤ m then Set.range (janovTuple m) else ∅

/-- Definitional unfolding of `janovSet`. -/
lemma janovSet_def (m : ℕ) :
    janovSet m = if 2 ≤ m then Set.range (janovTuple m) else ∅ := rfl

/-- At arity `1`, `janovSet 1` is empty. -/
@[simp, grind =]
theorem janovSet_one : janovSet 1 = ∅ := by simp [janovSet_def]

/-- Characterization of membership in `janovSet m` when `2 ≤ m`. -/
@[simp, grind =]
lemma mem_janovSet_iff_of_two_le {m : ℕ} (hm : 2 ≤ m) {x : Fin m → Fin 3} :
    x ∈ janovSet m ↔ ∃ r : Fin m, x = janovTuple m r := by
  simp [janovSet_def, hm, eq_comm]

/-- No constant tuple belongs to `janovSet m`. -/
theorem const_notMem_janovSet {m : ℕ} (a : Fin 3) : (fun _ : Fin m ↦ a) ∉ janovSet m := by
  by_cases hm : 2 ≤ m
  · rw [mem_janovSet_iff_of_two_le hm]
    rintro ⟨r, hr⟩
    rcases exists_ne_fin hm r with ⟨s, hs⟩
    have hr' := congrFun hr r; have hs' := congrFun hr s
    simp only [janovTuple_apply, ↓reduceIte, hs] at hr' hs'
    exact absurd (hr'.symm.trans hs') (by decide)
  · simp [janovSet_def, hm]

private lemma two_le_of_mem_janovSet {m : ℕ} {x : Fin m → Fin 3} (hx : x ∈ janovSet m) :
    2 ≤ m := by
  by_contra hm; simp [janovSet_def, hm] at hx

/-- The Janov--Mučnik class $F_n$ of `n`-ary operations on `Fin 3` (`0 < n`) taking values in
`{0, 1}` whose `1`-locus is contained in `janovSet n`. -/
def JanovF (n : ℕ) : Set ((Fin n → Fin 3) → Fin 3) :=
  {f | 0 < n ∧ (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, f x = 1 → x ∈ janovSet n)}

/-- Definitional unfolding of `JanovF`. -/
lemma janovF_def (n : ℕ) :
    JanovF n = {f | 0 < n ∧ (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, f x = 1 → x ∈ janovSet n)} := rfl

/-- Membership characterization for `JanovF n`. -/
@[simp, grind =]
lemma mem_janovF_iff {n : ℕ} {f : (Fin n → Fin 3) → Fin 3} :
    f ∈ JanovF n ↔ 0 < n ∧ (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, f x = 1 → x ∈ janovSet n) :=
  Iff.rfl

/-- An operation `f : (Fin n → Fin 3) → Fin 3` belongs to `F` up to inessential arguments if it
arises from a positive-arity `g ∈ F l` via a strictly monotone coordinate embedding
`ι : Fin l → Fin n`. -/
def BelongsUpToInessential {n : ℕ} (F : ∀ m : ℕ, Set ((Fin m → Fin 3) → Fin 3))
    (f : (Fin n → Fin 3) → Fin 3) : Prop :=
  ∃ (l : ℕ) (_ : 0 < l) (g : (Fin l → Fin 3) → Fin 3),
    g ∈ F l ∧ ∃ ι : Fin l → Fin n, StrictMono ι ∧ f = minorOp g ι

/-- Definitional unfolding of `BelongsUpToInessential`. -/
lemma belongsUpToInessential_def {n : ℕ} (F : ∀ m : ℕ, Set ((Fin m → Fin 3) → Fin 3))
    (f : (Fin n → Fin 3) → Fin 3) :
    BelongsUpToInessential F f =
      ∃ (l : ℕ) (_ : 0 < l) (g : (Fin l → Fin 3) → Fin 3),
        g ∈ F l ∧ ∃ ι : Fin l → Fin n, StrictMono ι ∧ f = minorOp g ι := rfl

@[simp, grind =]
lemma belongsUpToInessential_iff {n : ℕ} {F : ∀ m : ℕ, Set ((Fin m → Fin 3) → Fin 3)}
    {f : (Fin n → Fin 3) → Fin 3} :
    BelongsUpToInessential F f ↔
      ∃ (l : ℕ) (_ : 0 < l) (g : (Fin l → Fin 3) → Fin 3),
        g ∈ F l ∧ ∃ ι : Fin l → Fin n, StrictMono ι ∧ f = minorOp g ι := Iff.rfl

/-- The set $F'$ of positive-arity operations on `Fin 3` belonging to `JanovF` up to inessential
arguments or equal to a coordinate projection. -/
def JanovFPrime (n : ℕ) : Set ((Fin n → Fin 3) → Fin 3) :=
  if 0 < n then {f | BelongsUpToInessential JanovF f} ∪ (⊥ : Clone (Fin 3)).ops n else ∅

/-- Definitional unfolding of `JanovFPrime`. -/
lemma janovFPrime_def (n : ℕ) :
    JanovFPrime n =
      if 0 < n then {f | BelongsUpToInessential JanovF f} ∪ (⊥ : Clone (Fin 3)).ops n else ∅ := rfl

/-- Membership characterization for `JanovFPrime n`. -/
@[simp, grind =]
lemma mem_janovFPrime_iff {n : ℕ} {f : (Fin n → Fin 3) → Fin 3} :
    f ∈ JanovFPrime n ↔
      0 < n ∧ (BelongsUpToInessential JanovF f ∨ f ∈ (⊥ : Clone (Fin 3)).ops n) := by
  rw [janovFPrime_def]; split_ifs with hn <;> simp [hn]

private lemma janovF_ne_two {n : ℕ} {f : (Fin n → Fin 3) → Fin 3} (hf : f ∈ JanovF n)
    (x : Fin n → Fin 3) : f x ≠ 2 := by
  rcases (mem_janovF_iff.mp hf).2.1 x with hx | hx <;> rw [hx] <;> decide

private lemma janovF_eq_zero_of_notMem {n : ℕ} {f : (Fin n → Fin 3) → Fin 3} (hf : f ∈ JanovF n)
    {x : Fin n → Fin 3} (hx : x ∉ janovSet n) : f x = 0 :=
  ((mem_janovF_iff.mp hf).2.1 x).resolve_right fun h1 ↦ hx ((mem_janovF_iff.mp hf).2.2 x h1)

end JanovSets

section ShapeOfFPrime

/-- Every operation in `JanovF n` with essential arity at most `1` is identically `0`. -/
theorem eq_zero_of_mem_janovF_of_essArity_le_one {n : ℕ} {f : (Fin n → Fin 3) → Fin 3}
    (hf : f ∈ JanovF n) (hess : opEssentialArity f ≤ 1) : f = 0 := by
  classical
  have hn : 0 < n := (mem_janovF_iff.mp hf).1
  have hinj : ∃ i : Fin n, ∀ j : Fin n, OpDependsOn f j → j = i := by
    by_cases h0 : opEssentialArity f = 0
    · refine ⟨⟨0, hn⟩, fun j hj ↦ ?_⟩
      rcases hj with ⟨a, b, hab⟩
      exact False.elim (hab (opEssentialArity_eq_zero_iff.mp h0 a (Function.update a j b)))
    · have hcard : Nat.card {j : Fin n // OpDependsOn f j} = 1 := by
        rw [← opEssentialArity_def]; omega
      rcases Nat.card_eq_one_iff_exists.mp hcard with ⟨⟨i, _⟩, hi⟩
      exact ⟨i, fun j hj ↦ congrArg Subtype.val (hi ⟨j, hj⟩)⟩
  rcases hinj with ⟨i, hi⟩
  funext x
  exact (eq_of_forall_eq_of_opDependsOn fun j hj ↦ by rw [hi j hj]).trans
    (janovF_eq_zero_of_notMem hf (const_notMem_janovSet (x i)))

/-- Every operation in `JanovF n` with strictly positive essential arity depends on all `n`
coordinates and satisfies `2 ≤ n`. -/
theorem essArity_eq_of_mem_janovF_of_pos {n : ℕ} {f : (Fin n → Fin 3) → Fin 3}
    (hf : f ∈ JanovF n) (hpos : 0 < opEssentialArity f) :
    opEssentialArity f = n ∧ 2 ≤ n := by
  have hex : ∃ a : Fin n → Fin 3, f a = 1 := by
    by_contra hno
    have h0 : opEssentialArity f = 0 := opEssentialArity_eq_zero_iff.mpr fun x y ↦ by
      have hx : f x = 0 := ((mem_janovF_iff.mp hf).2.1 x).resolve_right fun h ↦ hno ⟨x, h⟩
      have hy : f y = 0 := ((mem_janovF_iff.mp hf).2.1 y).resolve_right fun h ↦ hno ⟨y, h⟩
      exact hx.trans hy.symm
    omega
  rcases hex with ⟨a, ha⟩
  have haD : a ∈ janovSet n := (mem_janovF_iff.mp hf).2.2 a ha
  have hn2 : 2 ≤ n := two_le_of_mem_janovSet haD
  have hdep : ∀ j : Fin n, OpDependsOn f j := fun j ↦ by
    refine ⟨a, 0, ?_⟩
    have hupd_not : Function.update a j 0 ∉ janovSet n := by
      intro hmem
      rcases (mem_janovSet_iff_of_two_le hn2).mp hmem with ⟨r, hr⟩
      have hj := congrFun hr j
      simp only [Function.update_self, janovTuple_apply] at hj
      split_ifs at hj <;> revert hj <;> decide
    rw [ha, janovF_eq_zero_of_notMem hf hupd_not]; decide
  have e : {j : Fin n // OpDependsOn f j} ≃ Fin n :=
    { toFun := Subtype.val, invFun := fun j ↦ ⟨j, hdep j⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨?_, hn2⟩
  rw [opEssentialArity_def, Nat.card_congr e, Nat.card_fin]

/-- Every operation in `JanovFPrime n` of essential arity `1` is a coordinate projection. -/
theorem mem_bot_of_mem_janovFPrime_of_essArity_eq_one {n : ℕ} {f : (Fin n → Fin 3) → Fin 3}
    (hf : f ∈ JanovFPrime n) (hess : opEssentialArity f = 1) :
    f ∈ (⊥ : Clone (Fin 3)).ops n := by
  rcases (mem_janovFPrime_iff.mp hf).2 with ⟨l, _, g, hg, ι, hι, rfl⟩ | hbot
  · have hess_g : opEssentialArity g = 1 := by
      rwa [opEssentialArity_minorOp_of_injective hι.injective] at hess
    have hg0 : g = 0 := eq_zero_of_mem_janovF_of_essArity_le_one hg (le_of_eq hess_g)
    have h0 : opEssentialArity (minorOp g ι) = 0 :=
      opEssentialArity_eq_zero_iff.mpr fun x y ↦ by simp [minorOp_apply, hg0]
    omega
  · exact hbot

/-- Every minor of an operation in `JanovF l` into positive arity `n` lies in `JanovFPrime n`. -/
theorem minorOp_mem_janovFPrime_of_mem_janovF {l n : ℕ} (hn : 0 < n)
    {g : (Fin l → Fin 3) → Fin 3} (hg : g ∈ JanovF l) (ρ : Fin l → Fin n) :
    minorOp g ρ ∈ JanovFPrime n := by
  classical
  have hl : 0 < l := (mem_janovF_iff.mp hg).1
  let S : Finset (Fin n) := Finset.univ.image ρ
  let k : ℕ := S.card
  have hkpos : 0 < k :=
    Finset.card_pos.mpr ⟨ρ ⟨0, hl⟩, Finset.mem_image_of_mem ρ (Finset.mem_univ _)⟩
  let ι : Fin k ↪o Fin n := S.orderEmbOfFin rfl
  have hmemS : ∀ a : Fin l, ρ a ∈ Set.range ι := fun a ↦ by
    rw [Finset.range_orderEmbOfFin S rfl]
    exact Finset.mem_image_of_mem ρ (Finset.mem_univ a)
  let σ : Fin l → Fin k := fun a ↦ Classical.choose (hmemS a)
  have hσ : ∀ a : Fin l, ι (σ a) = ρ a := fun a ↦ Classical.choose_spec (hmemS a)
  let h : (Fin k → Fin 3) → Fin 3 := minorOp g σ
  have hh_mem : h ∈ JanovF k := by
    refine mem_janovF_iff.mpr ⟨hkpos, fun y ↦ (mem_janovF_iff.mp hg).2.1 (y ∘ σ), fun y hy ↦ ?_⟩
    have hD : (y ∘ σ) ∈ janovSet l := (mem_janovF_iff.mp hg).2.2 (y ∘ σ) hy
    have hl2 : 2 ≤ l := two_le_of_mem_janovSet hD
    rcases (mem_janovSet_iff_of_two_le hl2).mp hD with ⟨a, ha⟩
    have h1 : y (σ a) = 1 := by simpa [janovTuple_apply] using congrFun ha a
    have h2 : ∀ b : Fin l, b ≠ a → y (σ b) = 2 := fun b hb ↦ by
      simpa [janovTuple_apply, hb] using congrFun ha b
    have hsurj : Function.Surjective σ := fun r ↦ by
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl r) with ⟨b, _, hb⟩
      exact ⟨b, ι.injective ((hσ b).trans hb)⟩
    have hk2 : 2 ≤ k := by
      by_contra hk1
      rcases exists_ne_fin hl2 a with ⟨b, hb⟩
      have hσeq : σ b = σ a := by ext; omega
      exact absurd (h1.symm.trans ((congrArg y hσeq.symm).trans (h2 b hb))) (by decide)
    refine (mem_janovSet_iff_of_two_le hk2).mpr ⟨σ a, funext fun r ↦ ?_⟩
    by_cases hr : r = σ a
    · subst hr; simpa [janovTuple_apply] using h1
    · rcases hsurj r with ⟨b, rfl⟩
      simp [janovTuple_apply, hr, h2 b fun hba ↦ hr (congrArg σ hba)]
  have hcomp : minorOp g ρ = minorOp h ι := by
    funext x; simp only [h, minorOp_apply, Function.comp_def, hσ]
  exact mem_janovFPrime_iff.mpr ⟨hn, Or.inl ⟨k, hkpos, h, hh_mem, ι, ι.strictMono, hcomp⟩⟩

/-- `JanovFPrime` is closed under taking arbitrary positive-arity variable minors. -/
theorem minorOp_mem_janovFPrime {k n : ℕ} (hn : 0 < n) {f : (Fin k → Fin 3) → Fin 3}
    (hf : f ∈ JanovFPrime k) (σ : Fin k → Fin n) :
    minorOp f σ ∈ JanovFPrime n := by
  rcases (mem_janovFPrime_iff.mp hf).2 with ⟨l, _, g, hg, τ, _, rfl⟩ | hbot
  · rw [minorOp_comp]; exact minorOp_mem_janovFPrime_of_mem_janovF hn hg (σ ∘ τ)
  · rcases Clone.mem_bot_ops_iff.mp hbot with ⟨i, rfl⟩
    exact mem_janovFPrime_iff.mpr ⟨hn, Or.inr (Clone.mem_bot_ops_iff.mpr ⟨σ i, rfl⟩)⟩

end ShapeOfFPrime

section StarAndClone

/-- Binary Mal'cev $\star$-composition of `f : (Fin n → Fin 3) → Fin 3` and
`g : (Fin m → Fin 3) → Fin 3`, substituting `g` into the first coordinate of `f`. -/
def starOp {n m : ℕ} (f : (Fin n → Fin 3) → Fin 3) (g : (Fin m → Fin 3) → Fin 3) :
    (Fin (m + n - 1) → Fin 3) → Fin 3 :=
  fun x ↦ f fun j ↦
    if hj : j.val = 0 then g fun i ↦ x ⟨i.val, by omega⟩
    else x ⟨m + j.val - 1, by omega⟩

/-- Definitional unfolding of `starOp`. -/
lemma starOp_def {n m : ℕ} (f : (Fin n → Fin 3) → Fin 3) (g : (Fin m → Fin 3) → Fin 3) :
    starOp f g =
      fun x ↦ f fun j ↦
        if hj : j.val = 0 then g fun i ↦ x ⟨i.val, by omega⟩
        else x ⟨m + j.val - 1, by omega⟩ := rfl

@[simp, grind =]
lemma starOp_apply {n m : ℕ} (f : (Fin n → Fin 3) → Fin 3) (g : (Fin m → Fin 3) → Fin 3)
    (x : Fin (m + n - 1) → Fin 3) :
    starOp f g x =
      f fun j ↦
        if hj : j.val = 0 then g fun i ↦ x ⟨i.val, by omega⟩
        else x ⟨m + j.val - 1, by omega⟩ := rfl

private lemma starOp_mem_of_janovF {n m : ℕ} {f : (Fin n → Fin 3) → Fin 3} (hf : f ∈ JanovF n)
    {g : (Fin m → Fin 3) → Fin 3} (hg : g ∈ JanovF m) :
    starOp f g ∈ JanovF (m + n - 1) := by
  have hn : 0 < n := (mem_janovF_iff.mp hf).1
  have hm : 0 < m := (mem_janovF_iff.mp hg).1
  refine mem_janovF_iff.mpr ⟨by omega, fun x ↦ (mem_janovF_iff.mp hf).2.1 _, fun x hx ↦ ?_⟩
  have hD := (mem_janovF_iff.mp hf).2.2 _ hx
  have hn2 : 2 ≤ n := two_le_of_mem_janovSet hD
  rcases (mem_janovSet_iff_of_two_le hn2).mp hD with ⟨r, hr⟩
  have hr0 : r = ⟨0, hn⟩ := by
    by_contra hne
    have h0 := congrFun hr ⟨0, hn⟩; dsimp only at h0
    have hne' : (⟨0, hn⟩ : Fin n) ≠ r := Ne.symm hne
    simp only [janovTuple_apply, hne', ↓reduceIte] at h0
    exact janovF_ne_two hg _ h0
  have h0val := congrFun hr ⟨0, hn⟩; dsimp only at h0val
  simp only [hr0, janovTuple_apply, ↓reduceIte] at h0val
  have hxD := (mem_janovF_iff.mp hg).2.2 _ h0val
  have hm2 : 2 ≤ m := two_le_of_mem_janovSet hxD
  rcases (mem_janovSet_iff_of_two_le hm2).mp hxD with ⟨s, hs⟩
  have hs_lt : s.val < m + n - 1 := by have := s.isLt; omega
  refine (mem_janovSet_iff_of_two_le (by omega)).mpr ⟨⟨s.val, hs_lt⟩, funext fun k ↦ ?_⟩
  by_cases hkm : k.val < m
  · have hks := congrFun hs ⟨k.val, hkm⟩
    by_cases hks' : k.val = s.val <;> simp [janovTuple_apply, Fin.ext_iff, hks', hks]
  · have hk_lt : k.val - m + 1 < n := by have := k.isLt; omega
    have hjk := congrFun hr ⟨k.val - m + 1, hk_lt⟩
    have hne0 : (k.val - m + 1 : ℕ) ≠ 0 := by omega
    have hne_r : (⟨k.val - m + 1, hk_lt⟩ : Fin n) ≠ r := by rw [hr0]; simp [Fin.ext_iff]
    simp only [hne0, ↓reduceDIte, janovTuple_apply, hne_r] at hjk
    have hidx : (⟨m + (k.val - m + 1) - 1, by omega⟩ : Fin (m + n - 1)) = k :=
      Fin.ext (by simp only; omega)
    have hne_s : k ≠ (⟨s.val, hs_lt⟩ : Fin (m + n - 1)) := by simp [Fin.ext_iff]; omega
    rw [hidx] at hjk
    simp [janovTuple_apply, hne_s, hjk]

private lemma starOp_mem_janovFPrime {n m : ℕ} {f : (Fin n → Fin 3) → Fin 3}
    (hf : f ∈ JanovFPrime n) {g : (Fin m → Fin 3) → Fin 3} (hg : g ∈ JanovFPrime m) :
    starOp f g ∈ JanovFPrime (m + n - 1) := by
  have hn : 0 < n := (mem_janovFPrime_iff.mp hf).1
  have hm : 0 < m := (mem_janovFPrime_iff.mp hg).1
  have hpos : 0 < m + n - 1 := by omega
  rcases (mem_janovFPrime_iff.mp hf).2 with ⟨n', hn', f', hf', ιf, hιf, rfl⟩ | hfbot
  · rcases (mem_janovFPrime_iff.mp hg).2 with ⟨m', hm', g', hg', ιg, hιg, rfl⟩ | hgbot
    · by_cases hιf0 : (ιf ⟨0, hn'⟩).val = 0
      · let μ : Fin (m' + n' - 1) → Fin (m + n - 1) := fun k ↦
          if hk : k.val < m' then ⟨(ιg ⟨k.val, hk⟩).val, by have := (ιg ⟨k.val, hk⟩).isLt; omega⟩
          else ⟨m + (ιf ⟨k.val - m' + 1, by omega⟩).val - 1,
            by have := (ιf ⟨k.val - m' + 1, by omega⟩).isLt; omega⟩
        have heq : starOp (minorOp f' ιf) (minorOp g' ιg) = minorOp (starOp f' g') μ := by
          funext x; simp only [starOp_apply, minorOp_apply]; congr 1; funext j
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, hn'⟩ := Fin.ext hj
            subst hj0; simp only [Function.comp_apply, hιf0, ↓reduceDIte]
            congr 1; funext i; simp [μ, i.isLt]
          · have hιj_pos : 0 < (ιf j).val := by
              have hlt := hιf (show (⟨0, hn'⟩ : Fin n') < j from Nat.pos_of_ne_zero hj)
              change (ιf ⟨0, hn'⟩).val < (ιf j).val at hlt; omega
            have hge : ¬ (m' + j.val - 1 < m') := by omega
            simp only [Function.comp_apply, hj, Nat.ne_of_gt hιj_pos, ↓reduceDIte, μ, hge]
            have hj_eq : (⟨m' + j.val - 1 - m' + 1, by omega⟩ : Fin n') = j :=
              Fin.ext (by simp only; omega)
            exact congrArg (fun u : Fin n' ↦ x ⟨m + (ιf u).val - 1,
              by have := (ιf u).isLt; omega⟩) hj_eq.symm
        rw [heq]; exact minorOp_mem_janovFPrime_of_mem_janovF hpos (starOp_mem_of_janovF hf' hg') μ
      · have hιf_pos : 0 < (ιf ⟨0, hn'⟩).val := Nat.pos_of_ne_zero hιf0
        let σ : Fin n' → Fin (m + n - 1) := fun j ↦
          ⟨m + (ιf j).val - 1, by have := (ιf j).isLt; omega⟩
        have heq : starOp (minorOp f' ιf) (minorOp g' ιg) = minorOp f' σ := by
          funext x; simp only [starOp_apply, minorOp_apply]; congr 1; funext j
          have hj_pos : 0 < (ιf j).val := Nat.lt_of_lt_of_le hιf_pos
            (hιf.monotone (show (⟨0, hn'⟩ : Fin n') ≤ j from Nat.zero_le _))
          simp [Function.comp_apply, Nat.ne_of_gt hj_pos, σ]
        rw [heq]; exact minorOp_mem_janovFPrime_of_mem_janovF hpos hf' σ
    · rcases Clone.mem_bot_ops_iff.mp hgbot with ⟨i0, rfl⟩
      let σ : Fin n → Fin (m + n - 1) := fun j ↦
        if hj : j.val = 0 then ⟨i0.val, by have := i0.isLt; omega⟩
        else ⟨m + j.val - 1, by have := j.isLt; omega⟩
      have heq : starOp (minorOp f' ιf) (fun x : Fin m → Fin 3 ↦ x i0) =
          minorOp (minorOp f' ιf) σ := by
        funext x; simp only [starOp_apply, minorOp_apply]; congr 1; funext j
        by_cases hj : (ιf j).val = 0 <;> simp [Function.comp_apply, σ, hj]
      rw [heq]
      exact minorOp_mem_janovFPrime hpos (minorOp_mem_janovFPrime_of_mem_janovF hn hf' ιf) σ
  · rcases Clone.mem_bot_ops_iff.mp hfbot with ⟨j0, rfl⟩
    by_cases hj0 : j0.val = 0
    · let σ : Fin m → Fin (m + n - 1) := fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
      have heq : starOp (fun x : Fin n → Fin 3 ↦ x j0) g = minorOp g σ := by
        funext x; simp only [starOp_apply, minorOp_apply, hj0, ↓reduceDIte]; rfl
      rw [heq]; exact minorOp_mem_janovFPrime hpos hg σ
    · have heq : starOp (fun x : Fin n → Fin 3 ↦ x j0) g =
          fun x ↦ x ⟨m + j0.val - 1, by have := j0.isLt; omega⟩ := by
        funext x; simp [starOp_apply, hj0]
      rw [heq]; exact mem_janovFPrime_iff.mpr ⟨hpos, Or.inr (Clone.mem_bot_ops_iff.mpr ⟨_, rfl⟩)⟩

private def iterStarOp {k n : ℕ} (f : (Fin n → Fin 3) → Fin 3)
    (g : Fin n → (Fin k → Fin 3) → Fin 3) (r : ℕ) (x : Fin ((n - r) + r * k) → Fin 3) : Fin 3 :=
  f fun j : Fin n ↦
    if hj : j.val < r then
      g j fun i : Fin k ↦ x ⟨(n - r) + j.val * k + i.val, by
        have := i.isLt
        have hmul : (j.val + 1) * k ≤ r * k := Nat.mul_le_mul_right k hj
        rw [Nat.succ_mul] at hmul; omega⟩
    else x ⟨j.val - r, by have := j.isLt; omega⟩

private lemma iterStarOp_mem_janovFPrime {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {f : (Fin n → Fin 3) → Fin 3} (hf : f ∈ JanovFPrime n)
    (g : Fin n → (Fin k → Fin 3) → Fin 3) (hg : ∀ j, g j ∈ JanovFPrime k) :
    ∀ r : ℕ, r ≤ n → iterStarOp f g r ∈ JanovFPrime ((n - r) + r * k) := by
  intro r hr
  induction r with
  | zero =>
    have heq : iterStarOp f g 0 = minorOp f (Fin.cast (by simp)) := by
      funext x; simp only [iterStarOp, minorOp_apply]; congr 1
    rw [heq]; exact minorOp_mem_janovFPrime (by simpa using hn) hf _
  | succ r ih =>
    have hprev := ih (Nat.le_of_succ_le hr)
    let B : ℕ := (n - (r + 1)) + r * k
    have hAr1 : (n - (r + 1)) + (r + 1) * k = B + k := by
      dsimp only [B]; rw [Nat.succ_mul]; omega
    let rot : Fin (k + ((n - r) + r * k) - 1) → Fin ((n - (r + 1)) + (r + 1) * k) := fun q ↦
      if hq : q.val < k then ⟨B + q.val, by omega⟩ else ⟨q.val - k, by omega⟩
    have hmin := minorOp_mem_janovFPrime (by omega : 0 < (n - (r + 1)) + (r + 1) * k)
      (starOp_mem_janovFPrime hprev (hg ⟨r, hr⟩)) rot
    have heq : minorOp (starOp (iterStarOp f g r) (g ⟨r, hr⟩)) rot = iterStarOp f g (r + 1) := by
      funext x; simp only [minorOp_apply, starOp_apply, iterStarOp, Function.comp_apply]
      congr 1; funext j
      by_cases hjr : j.val < r
      · have hjr1 : j.val < r + 1 := Nat.lt_succ_of_lt hjr
        simp only [hjr, hjr1, ↓reduceDIte]; congr 1; funext i
        have hne0 : ¬ ((n - r) + j.val * k + i.val = 0) := by omega
        have hge_k : ¬ (k + ((n - r) + j.val * k + i.val) - 1 < k) := by omega
        simp only [hne0, ↓reduceDIte, rot, hge_k]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · by_cases hjeq : j.val = r
        · have hjr1 : j.val < r + 1 := by omega
          have hsub0 : j.val - r = 0 := by omega
          simp only [hjr, hjr1, hsub0, ↓reduceDIte]
          have hjeq' : j = ⟨r, hr⟩ := Fin.ext hjeq
          subst hjeq'; congr 1; funext i
          simp only [rot, i.isLt, ↓reduceDIte]; rfl
        · have hjr1 : ¬ (j.val < r + 1) := by omega
          have hsub_ne0 : ¬ (j.val - r = 0) := by omega
          have hge_k : ¬ (k + (j.val - r) - 1 < k) := by omega
          simp only [hjr, hjr1, hsub_ne0, ↓reduceDIte, rot, hge_k]
          congr 1; exact Fin.ext (by dsimp only; omega)
    rwa [heq] at hmin

/-- The Janov--Mučnik clone $\mathcal{F}'$ on `Fin 3`, whose `n`-ary operations are
`JanovFPrime n`. -/
def janovFPrimeClone : Clone (Fin 3) where
  ops := JanovFPrime
  ops_zero := by ext f; simp [mem_janovFPrime_iff]
  proj_mem i := mem_janovFPrime_iff.mpr ⟨Fin.pos i, Or.inr (Clone.mem_bot_ops_iff.mpr ⟨i, rfl⟩)⟩
  comp_mem {n k f g} hf hg := by
    have hn : 0 < n := (mem_janovFPrime_iff.mp hf).1
    have hk : 0 < k := (mem_janovFPrime_iff.mp (hg ⟨0, hn⟩)).1
    let σ : Fin ((n - n) + n * k) → Fin k := fun idx ↦ ⟨idx.val % k, Nat.mod_lt idx.val hk⟩
    have hmin := minorOp_mem_janovFPrime hk (iterStarOp_mem_janovFPrime hk hn hf g hg n le_rfl) σ
    have heq : minorOp (iterStarOp f g n) σ = fun x ↦ f (fun i ↦ g i x) := by
      funext x; simp only [iterStarOp, minorOp_apply, Function.comp_apply]; congr 1; funext j
      simp only [j.isLt, ↓reduceDIte]; congr 1; funext i
      dsimp only [σ]; congr 1; refine Fin.ext ?_
      simp only [Nat.sub_self, Nat.zero_add, Nat.add_comm (j.val * k) i.val,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    rwa [heq] at hmin

/-- Definitional unfolding of `janovFPrimeClone`. -/
lemma janovFPrimeClone_ops_def (n : ℕ) : janovFPrimeClone.ops n = JanovFPrime n := rfl

/-- Membership characterization for `janovFPrimeClone.ops n`. -/
@[simp, grind =]
lemma mem_janovFPrimeClone_ops_iff {n : ℕ} {f : (Fin n → Fin 3) → Fin 3} :
    f ∈ janovFPrimeClone.ops n ↔ f ∈ JanovFPrime n := Iff.rfl

end StarAndClone

section JanovAlgebras

/-- The Janov--Mučnik `i`-ary operation $g_i$ on `Fin 3`, sending `x` to `1` if `x ∈ janovSet i`
and `0` otherwise. -/
noncomputable def janovOp (i : ℕ) (x : Fin i → Fin 3) : Fin 3 :=
  @ite _ (x ∈ janovSet i) (Classical.dec _) 1 0

/-- Definitional unfolding of `janovOp`. -/
lemma janovOp_def (i : ℕ) :
    janovOp i = fun x ↦ @ite _ (x ∈ janovSet i) (Classical.dec _) 1 0 := rfl

@[simp, grind =]
lemma janovOp_apply (i : ℕ) (x : Fin i → Fin 3) :
    janovOp i x = @ite _ (x ∈ janovSet i) (Classical.dec _) 1 0 := rfl

private lemma janovOp_eq_one_of_mem {i : ℕ} {x : Fin i → Fin 3} (hx : x ∈ janovSet i) :
    janovOp i x = 1 := by
  dsimp only [janovOp]; split_ifs; rfl

private lemma janovOp_eq_zero_of_notMem {i : ℕ} {x : Fin i → Fin 3} (hx : x ∉ janovSet i) :
    janovOp i x = 0 := by
  dsimp only [janovOp]; split_ifs; rfl

private lemma janovOp_mem_janovF {i : ℕ} (hi : 0 < i) : janovOp i ∈ JanovF i := by
  refine mem_janovF_iff.mpr ⟨hi, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hD : x ∈ janovSet i
    · exact Or.inr (janovOp_eq_one_of_mem hD)
    · exact Or.inl (janovOp_eq_zero_of_notMem hD)
  · by_contra hnot; exact absurd (janovOp_eq_zero_of_notMem hnot ▸ hx) (by decide)

private lemma janovOp_apply_janovTuple {i : ℕ} (hi : 2 ≤ i) (r : Fin i) :
    janovOp i (janovTuple i r) = 1 :=
  janovOp_eq_one_of_mem ((mem_janovSet_iff_of_two_le hi).mpr ⟨r, rfl⟩)

/-- The algebraic first-order language with one `n`-ary function symbol for each `n ∈ I` and no
relation symbols. -/
noncomputable def janovLang (I : Set ℕ) : FirstOrder.Language.{0, 0} where
  Functions n := @ite Type (n ∈ I) (Classical.dec _) Unit Empty
  Relations _ := Empty

/-- The canonical `janovLang I`-structure $\mathbf{Z}_I$ on `Fin 3`, interpreting the `n`-ary
operation symbol (`n ∈ I`) as `janovOp n`. -/
noncomputable instance janovStructure (I : Set ℕ) : (janovLang I).Structure (Fin 3) where
  funMap {n} _ x := janovOp n x
  RelMap r _ := Empty.elim r

@[simp]
private lemma janovStructure_funMap {I : Set ℕ} {n : ℕ} (f : (janovLang I).Functions n) :
    FirstOrder.Language.Structure.funMap (L := janovLang I) (M := Fin 3) f = janovOp n := rfl

private lemma janovLang_functions_eq_unit {I : Set ℕ} {n : ℕ} (hn : n ∈ I) :
    (janovLang I).Functions n = Unit := by
  dsimp only [janovLang]; split_ifs; rfl

private lemma janovLang_functions_isEmpty {I : Set ℕ} {n : ℕ} (hn : n ∉ I) :
    IsEmpty ((janovLang I).Functions n) := by
  refine ⟨fun f ↦ ?_⟩
  change @ite Type (n ∈ I) (Classical.dec _) Unit Empty at f
  split_ifs at f; exact Empty.elim f

/-- The term clone $\mathrm{Clo}(\mathbf{Z}_I)$ of the Janov--Mučnik algebra $\mathbf{Z}_I$. -/
noncomputable def janovClone (I : Set ℕ) : Clone (Fin 3) :=
  (janovLang I).termClone (Fin 3)

/-- Definitional unfolding of `janovClone`. -/
lemma janovClone_def (I : Set ℕ) :
    janovClone I = (janovLang I).termClone (Fin 3) := rfl

@[simp, grind =]
lemma mem_janovClone_ops_iff {I : Set ℕ} {n : ℕ} {f : (Fin n → Fin 3) → Fin 3} :
    f ∈ (janovClone I).ops n ↔
      0 < n ∧ ∃ t : (janovLang I).Term (Fin n), f = fun x ↦ t.realize x :=
  FirstOrder.Language.mem_termClone_ops_iff

private noncomputable def janovGen (I : Set ℕ) (n : ℕ) : Set ((Fin n → Fin 3) → Fin 3) :=
  @ite _ (n ∈ I) (Classical.dec _) {janovOp n} ∅

private lemma mem_janovGen_of_mem {I : Set ℕ} {n : ℕ} (hn : n ∈ I)
    {f : (Fin n → Fin 3) → Fin 3} : f ∈ janovGen I n ↔ f = janovOp n := by
  dsimp only [janovGen]; split_ifs; exact Set.mem_singleton_iff

private lemma notMem_janovGen_of_notMem {I : Set ℕ} {n : ℕ} (hn : n ∉ I)
    {f : (Fin n → Fin 3) → Fin 3} : f ∉ janovGen I n := by
  dsimp only [janovGen]; split_ifs; exact fun h ↦ h

private lemma janovClone_eq_closure {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ i) :
    janovClone I = Clone.closure (janovGen I) := by
  have h0 : 0 ∉ I := fun h ↦ by have := hI 0 h; omega
  have hempty : IsEmpty (janovLang I).Constants := janovLang_functions_isEmpty h0
  rw [janovClone_def, FirstOrder.Language.termClone_eq_closure]
  congr 1; ext n f
  by_cases hn0 : n = 0
  · subst hn0; simp [notMem_janovGen_of_notMem h0]
  · simp only [hn0, ↓reduceIte, Set.mem_range]
    by_cases hnI : n ∈ I
    · rw [mem_janovGen_of_mem hnI]
      exact ⟨fun ⟨sym, hsym⟩ ↦ hsym.symm,
        fun h ↦ ⟨cast (janovLang_functions_eq_unit hnI).symm (), h.symm⟩⟩
    · refine ⟨fun ⟨sym, _⟩ ↦ False.elim ((janovLang_functions_isEmpty hnI).false sym),
        fun hf ↦ False.elim (notMem_janovGen_of_notMem hnI hf)⟩

/-- For any $I \subseteq \mathbb{N} \setminus \{1\}$,
$\mathrm{Clo}(\mathbf{Z}_I) \le \mathcal{F}'$. -/
theorem janovClone_le_janovFPrimeClone {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ i) :
    janovClone I ≤ janovFPrimeClone := by
  rw [janovClone_eq_closure hI, Clone.closure_le_iff]
  intro n hn f hf
  by_cases hnI : n ∈ I
  · rw [mem_janovGen_of_mem hnI] at hf; subst hf
    exact mem_janovFPrime_iff.mpr
      ⟨hn, Or.inl ⟨n, hn, janovOp n, janovOp_mem_janovF hn, id, strictMono_id, rfl⟩⟩
  · exact False.elim (notMem_janovGen_of_notMem hnI hf)

/-- Every constant operation in $\mathrm{Clo}(\mathbf{Z}_I)$ is identically `0`. -/
theorem janovClone_eq_zero_of_const {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ i) {k : ℕ}
    {g : (Fin k → Fin 3) → Fin 3} (hg : g ∈ (janovClone I).ops k)
    (hconst : ∀ x y, g x = g y) : g = 0 := by
  have hgF' : g ∈ JanovFPrime k := janovClone_le_janovFPrimeClone hI k hg
  have hess0 : opEssentialArity g = 0 := opEssentialArity_eq_zero_iff.mpr hconst
  rcases (mem_janovFPrime_iff.mp hgF').2 with ⟨l, _, gHat, hgHat, ι, hι, rfl⟩ | hbot
  · have hess_gHat : opEssentialArity gHat ≤ 1 := by
      rw [← opEssentialArity_minorOp_of_injective hι.injective, hess0]; exact Nat.zero_le 1
    have hg0 : gHat = 0 := eq_zero_of_mem_janovF_of_essArity_le_one hgHat hess_gHat
    funext x; simp [minorOp_apply, hg0]
  · rcases Clone.mem_bot_ops_iff.mp hbot with ⟨i, rfl⟩
    have h1 := opEssentialArity_proj (A := Fin 3) i; omega

/-- Every essentially unary operation in $\mathrm{Clo}(\mathbf{Z}_I)$ is a coordinate projection. -/
theorem janovClone_mem_bot_of_essArity_eq_one {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ i) {k : ℕ}
    {g : (Fin k → Fin 3) → Fin 3} (hg : g ∈ (janovClone I).ops k)
    (hess : IsEssentiallyUnaryOp g) : g ∈ (⊥ : Clone (Fin 3)).ops k :=
  mem_bot_of_mem_janovFPrime_of_essArity_eq_one
    (janovClone_le_janovFPrimeClone hI k hg) (isEssentiallyUnaryOp_iff.mp hess)

/-- Any operation in $\mathrm{Clo}(\mathbf{Z}_I)$ depending on `l ≥ 2` strictly increasing
coordinates `ι : Fin l → Fin k` never takes the value `2` and vanishes whenever the restricted
tuple `a ∘ ι` lies outside `janovSet l`. -/
theorem janovClone_shape_of_two_le {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ i) {k l : ℕ} (hl : 2 ≤ l)
    {g : (Fin k → Fin 3) → Fin 3} (hg : g ∈ (janovClone I).ops k) {ι : Fin l → Fin k}
    (hι : StrictMono ι) (hdep : ∀ j : Fin k, OpDependsOn g j ↔ j ∈ Set.range ι) :
    (∀ b : Fin k → Fin 3, g b ≠ 2) ∧ (∀ a : Fin k → Fin 3, (a ∘ ι) ∉ janovSet l → g a = 0) := by
  classical
  have hess_g : opEssentialArity g = l := by
    let e : Fin l ≃ {j : Fin k // OpDependsOn g j} :=
      { toFun := fun r ↦ ⟨ι r, (hdep (ι r)).mpr ⟨r, rfl⟩⟩
        invFun := fun ⟨j, hj⟩ ↦ Classical.choose ((hdep j).mp hj)
        left_inv := fun r ↦ hι.injective (Classical.choose_spec ((hdep (ι r)).mp
          ((hdep (ι r)).mpr ⟨r, rfl⟩)))
        right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Classical.choose_spec ((hdep j).mp hj)) }
    rw [opEssentialArity_def, ← Nat.card_congr e, Nat.card_fin]
  have hgF' : g ∈ JanovFPrime k := janovClone_le_janovFPrimeClone hI k hg
  rcases (mem_janovFPrime_iff.mp hgF').2 with ⟨l', hl', gHat, hgHat, ι', hι', rfl⟩ | hbot
  · have hess_gHat : opEssentialArity gHat = l := by
      rwa [opEssentialArity_minorOp_of_injective hι'.injective] at hess_g
    have hl'_eq : l' = l :=
      (essArity_eq_of_mem_janovF_of_pos hgHat (by omega)).1.symm.trans hess_gHat
    subst l'
    have hall_dep : ∀ r : Fin l, OpDependsOn gHat r := fun r ↦ by
      have hcard : Fintype.card {s : Fin l // OpDependsOn gHat s} = Fintype.card (Fin l) := by
        rw [← Nat.card_eq_fintype_card, ← opEssentialArity_def, hess_gHat, Fintype.card_fin]
      have hbij : Function.Bijective (Subtype.val : {s : Fin l // OpDependsOn gHat s} → Fin l) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard⟩
      rcases hbij.2 r with ⟨⟨s, hs⟩, rfl⟩; exact hs
    have hrange : Set.range ι' = Set.range ι := by
      refine Set.ext fun j ↦ ?_
      rw [← hdep j, opDependsOn_minorOp_of_injective hι'.injective j]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr, hall_dep r⟩, fun ⟨r, hr, _⟩ ↦ ⟨r, hr⟩⟩
    let S : Finset (Fin k) := Finset.univ.image ι
    have hcard : S.card = l := by
      rw [Finset.card_image_of_injective _ hι.injective, Finset.card_fin]
    have h1 : ι = S.orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun r ↦ Finset.mem_image_of_mem ι (Finset.mem_univ r)) hι
    have h2 : ι' = S.orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun r ↦ by
        have hmem : ι' r ∈ Set.range ι := hrange ▸ Set.mem_range_self r
        rcases hmem with ⟨s, hs⟩
        rw [← hs]; exact Finset.mem_image_of_mem ι (Finset.mem_univ s)) hι'
    have hι_eq : ι' = ι := h2.trans h1.symm
    rw [hι_eq]
    exact ⟨fun b ↦ janovF_ne_two hgHat (b ∘ ι), fun a ha ↦ janovF_eq_zero_of_notMem hgHat ha⟩
  · rcases Clone.mem_bot_ops_iff.mp hbot with ⟨i, rfl⟩
    have h1 := opEssentialArity_proj (A := Fin 3) i; omega

private lemma janovClone_shape_of_two_le_essArity {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ i) {k : ℕ}
    {g : (Fin k → Fin 3) → Fin 3} (hg : g ∈ (janovClone I).ops k)
    (hess : 2 ≤ opEssentialArity g) :
    (∀ b : Fin k → Fin 3, g b ≠ 2) ∧
      ∃ (l : ℕ) (_ : 2 ≤ l) (ι : Fin l → Fin k),
        StrictMono ι ∧ (∀ j : Fin k, OpDependsOn g j ↔ j ∈ Set.range ι) ∧
        (∀ a : Fin k → Fin 3, (a ∘ ι) ∉ janovSet l → g a = 0) := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (OpDependsOn g)
  let l : ℕ := S.card
  have hl_eq : l = opEssentialArity g := by
    rw [opEssentialArity_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hl : 2 ≤ l := by omega
  let ι : Fin l → Fin k := S.orderEmbOfFin rfl
  have hdep : ∀ j : Fin k, OpDependsOn g j ↔ j ∈ Set.range ι := fun j ↦ by
    rw [Finset.range_orderEmbOfFin S rfl]; simp [S]
  have hshape := janovClone_shape_of_two_le hI hl hg (S.orderEmbOfFin rfl).strictMono hdep
  exact ⟨hshape.1, l, hl, ι, (S.orderEmbOfFin rfl).strictMono, hdep, hshape.2⟩

private lemma janovOp_mem_janovClone_iff {I : Set ℕ} (hI : ∀ j ∈ I, 2 ≤ j) {i : ℕ}
    (hi : 2 ≤ i) : janovOp i ∈ (janovClone I).ops i ↔ i ∈ I := by
  classical
  constructor
  · intro hg
    rw [janovClone_eq_closure hI, Clone.mem_closure_ops_iff] at hg
    generalize hdef : janovOp i = f₀ at hg
    cases hg with
    | proj r =>
      have h0 : janovOp i (fun _ ↦ 2) = 0 :=
        janovOp_eq_zero_of_notMem (const_notMem_janovSet (m := i) 2)
      have h2 : janovOp i (fun _ ↦ 2) = 2 := by rw [hdef]
      exact absurd (h0.symm.trans h2) (by decide)
    | @comp m _ hm f hf g hg =>
      by_cases hmI : m ∈ I
      · rw [mem_janovGen_of_mem hmI] at hf; subst hf
        have hm2 : 2 ≤ m := hI m hmI
        have hg_mem : ∀ k : Fin m, g k ∈ (janovClone I).ops i := fun k ↦ by
          rw [janovClone_eq_closure hI, Clone.mem_closure_ops_iff]; exact hg k
        have htuple_D : ∀ q : Fin i, (fun k : Fin m ↦ g k (janovTuple i q)) ∈ janovSet m := by
          intro q; by_contra hnot
          have h1 : janovOp m (fun k ↦ g k (janovTuple i q)) = 1 :=
            (congrFun hdef (janovTuple i q)).symm.trans (janovOp_apply_janovTuple hi q)
          exact absurd ((janovOp_eq_zero_of_notMem hnot).symm.trans h1) (by decide)
        have hnot_zero : ∀ k : Fin m, opEssentialArity (g k) ≠ 0 := by
          intro k hk0
          have hgk0 : g k = 0 :=
            janovClone_eq_zero_of_const hI (hg_mem k) (opEssentialArity_eq_zero_iff.mp hk0)
          rcases (mem_janovSet_iff_of_two_le hm2).mp (htuple_D ⟨0, by omega⟩) with ⟨r, hr⟩
          have hkval := congrFun hr k
          simp only [hgk0, Pi.zero_apply, janovTuple_apply] at hkval
          split_ifs at hkval <;> revert hkval <;> decide
        have hnot_two : ∀ k : Fin m, ¬ (2 ≤ opEssentialArity (g k)) := by
          intro k hk2
          have hne2 := (janovClone_shape_of_two_le_essArity hI (hg_mem k) hk2).1
          rcases exists_ne_fin hm2 k with ⟨k', hk'ne⟩
          have hk'_all_two : ∀ q : Fin i, g k' (janovTuple i q) = 2 := by
            intro q
            rcases (mem_janovSet_iff_of_two_le hm2).mp (htuple_D q) with ⟨r, hr⟩
            have hkval := congrFun hr k; have hk'val := congrFun hr k'
            simp only [janovTuple_apply] at hkval hk'val
            have hkr : k = r := by
              by_contra hne_r; simp only [hne_r, ↓reduceIte] at hkval
              exact hne2 (janovTuple i q) hkval
            have hk'r : k' ≠ r := hkr ▸ hk'ne
            simp only [hk'r, ↓reduceIte] at hk'val; exact hk'val
          by_cases hk'1 : opEssentialArity (g k') = 1
          · rcases Clone.mem_bot_ops_iff.mp
                (janovClone_mem_bot_of_essArity_eq_one hI (hg_mem k')
                  (isEssentiallyUnaryOp_iff.mpr hk'1)) with ⟨p, hp⟩
            have hval := hk'_all_two p; rw [hp] at hval; simp [janovTuple_apply] at hval
          · have hk'2 : 2 ≤ opEssentialArity (g k') := by have := hnot_zero k'; omega
            exact (janovClone_shape_of_two_le_essArity hI (hg_mem k') hk'2).1
              (janovTuple i ⟨0, by omega⟩) (hk'_all_two ⟨0, by omega⟩)
        have hproj : ∀ k : Fin m, ∃ p : Fin i, g k = fun x ↦ x p := fun k ↦
          Clone.mem_bot_ops_iff.mp (janovClone_mem_bot_of_essArity_eq_one hI (hg_mem k)
            (isEssentiallyUnaryOp_iff.mpr (by have := hnot_zero k; have := hnot_two k; omega)))
        choose π hπ using hproj
        have hminor : ∀ x : Fin i → Fin 3, janovOp i x = janovOp m (x ∘ π) := fun x ↦ by
          rw [congrFun hdef x]; congr 1; funext k; exact congrFun (hπ k) x
        have hcomp_D : ∀ q : Fin i, (janovTuple i q ∘ π) ∈ janovSet m := by
          intro q; by_contra hnot
          have h1 : janovOp m (janovTuple i q ∘ π) = 1 := by
            rw [← hminor (janovTuple i q), janovOp_apply_janovTuple hi q]
          exact absurd ((janovOp_eq_zero_of_notMem hnot).symm.trans h1) (by decide)
        have hsurj : Function.Surjective π := fun q ↦ by
          rcases (mem_janovSet_iff_of_two_le hm2).mp (hcomp_D q) with ⟨r, hr⟩
          have hr1 := congrFun hr r
          simp only [Function.comp_apply, janovTuple_apply, ↓reduceIte] at hr1
          split_ifs at hr1 with hqr
          · exact ⟨r, hqr⟩
          · exact absurd hr1 (by decide)
        have hinj : Function.Injective π := fun r₁ r₂ hr12 ↦ by
          rcases (mem_janovSet_iff_of_two_le hm2).mp (hcomp_D (π r₁)) with ⟨r₀, hr₀⟩
          have h_r1 := congrFun hr₀ r₁; have h_r2 := congrFun hr₀ r₂
          simp only [Function.comp_apply, janovTuple_apply, ↓reduceIte, ← hr12] at h_r1 h_r2
          have e1 : r₁ = r₀ := by
            by_contra hne; simp only [hne, ↓reduceIte] at h_r1; revert h_r1; decide
          have e2 : r₂ = r₀ := by
            by_contra hne; simp only [hne, ↓reduceIte] at h_r2; revert h_r2; decide
          exact e1.trans e2.symm
        have hcard : m = i := by simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
        rwa [← hcard]
      · exact False.elim (notMem_janovGen_of_notMem hmI hf)
  · intro hiI
    let sym : (janovLang I).Functions i := cast (janovLang_functions_eq_unit hiI).symm ()
    rw [← janovStructure_funMap sym]
    exact FirstOrder.Language.funMap_mem_termClone_ops (by omega) sym

private def snoc3 {i : ℕ} (x : Fin i → Fin 3) (v : Fin 3) : Fin (i + 1) → Fin 3 :=
  Fin.snoc (α := fun _ ↦ Fin 3) x v

private lemma snoc3_mem_opGraph {i : ℕ} (hi : 2 ≤ i) (q : Fin i) :
    snoc3 (janovTuple i q) 1 ∈ opGraph (janovOp i) := by
  rw [mem_opGraph_iff]
  change Fin.snoc (α := fun _ ↦ Fin 3) (janovTuple i q) 1 (Fin.last i) =
    janovOp i (Fin.init (Fin.snoc (α := fun _ ↦ Fin 3) (janovTuple i q) 1))
  rw [Fin.snoc_last, Fin.init_snoc, janovOp_apply_janovTuple hi q]

private lemma opGraph_isAlgSet_imp_mem_of_split {I : Set ℕ} (hI : ∀ j ∈ I, 2 ≤ j) {i : ℕ}
    (hi : 2 ≤ i) {f₁ f₂ : (Fin (i + 1) → Fin 3) → Fin 3}
    (hf₁ : f₁ ∈ (janovClone I).ops (i + 1)) (hf₂ : f₂ ∈ (janovClone I).ops (i + 1))
    (hEq : Set.EqOn f₁ f₂ (opGraph (janovOp i)))
    (hess₁ : opEssentialArity f₁ ≠ 1) (hess₂ : opEssentialArity f₂ = 1) :
    janovOp i ∈ (janovClone I).ops i := by
  classical
  rcases Clone.mem_bot_ops_iff.mp
      (janovClone_mem_bot_of_essArity_eq_one hI hf₂ (isEssentiallyUnaryOp_iff.mpr hess₂)) with
    ⟨j, rfl⟩
  have hf₁_two : 2 ≤ opEssentialArity f₁ := by
    by_contra hlt
    have hf₁_const : f₁ = 0 :=
      janovClone_eq_zero_of_const hI hf₁ (opEssentialArity_eq_zero_iff.mp (by omega))
    have h0 := hEq (snoc3_mem_opGraph hi ⟨0, by omega⟩)
    simp only [hf₁_const, Pi.zero_apply, snoc3] at h0
    cases j using Fin.lastCases with
    | last => simp at h0
    | cast r =>
      simp only [Fin.snoc_castSucc, janovTuple_apply] at h0
      split_ifs at h0 <;> revert h0 <;> decide
  rcases janovClone_shape_of_two_le_essArity hI hf₁ hf₁_two with
    ⟨hf₁_ne2, l, hl2, ι, hι, hdep, hf₁_zero⟩
  have hj_last : j = Fin.last i := by
    by_contra hj_ne
    rcases Fin.exists_castSucc_eq.mpr hj_ne with ⟨j₀, rfl⟩
    rcases exists_ne_fin hi j₀ with ⟨q, hq⟩
    have hval := hEq (snoc3_mem_opGraph hi q)
    have hxj : snoc3 (janovTuple i q) 1 j₀.castSucc = 2 := by
      simp [snoc3, Fin.snoc_castSucc, janovTuple_apply, hq.symm]
    exact hf₁_ne2 _ (hval.trans hxj)
  subst hj_last
  have hnot_dep_last : ¬ OpDependsOn f₁ (Fin.last i) := by
    intro hdep_last
    have hex_other : ∃ j' : Fin (i + 1), j' ≠ Fin.last i ∧ OpDependsOn f₁ j' := by
      by_contra hno; push Not at hno
      have hsub : Subsingleton {r : Fin (i + 1) // OpDependsOn f₁ r} :=
        ⟨fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ Subtype.ext
          ((by_contra fun h ↦ hno r₁ h hr₁ : r₁ = Fin.last i).trans
            (by_contra fun h ↦ hno r₂ h hr₂ : r₂ = Fin.last i).symm)⟩
      have hcard : Nat.card {r : Fin (i + 1) // OpDependsOn f₁ r} ≤ 1 := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub
      rw [← opEssentialArity_def] at hcard; omega
    rcases hex_other with ⟨j', hj'_ne, hj'_dep⟩
    rcases Fin.exists_castSucc_eq.mpr hj'_ne with ⟨j₀, rfl⟩
    let x : Fin (i + 1) → Fin 3 := snoc3 (janovTuple i j₀) 1
    have hfx1 : f₁ x = 1 := by simpa [x, snoc3] using hEq (snoc3_mem_opGraph hi j₀)
    rcases (hdep j₀.castSucc).mp hj'_dep with ⟨r₁, hr₁⟩
    rcases (hdep (Fin.last i)).mp hdep_last with ⟨r₂, hr₂⟩
    have hr12 : r₁ ≠ r₂ := fun h ↦ Fin.castSucc_ne_last j₀ (hr₁.symm.trans (h ▸ hr₂))
    have hnotD : (x ∘ ι) ∉ janovSet l := by
      intro hD
      rcases (mem_janovSet_iff_of_two_le hl2).mp hD with ⟨s, hs⟩
      have hs1 := congrFun hs r₁; have hs2 := congrFun hs r₂
      have hx1 : (x ∘ ι) r₁ = 1 := by simp [hr₁, x, snoc3, janovTuple_apply]
      have hx2 : (x ∘ ι) r₂ = 1 := by simp [hr₂, x, snoc3]
      rw [hx1] at hs1; rw [hx2] at hs2
      have eq1 : r₁ = s := by by_contra hne; simp [janovTuple_apply, hne] at hs1
      have eq2 : r₂ = s := by by_contra hne; simp [janovTuple_apply, hne] at hs2
      exact hr12 (eq1.trans eq2.symm)
    exact absurd ((hf₁_zero x hnotD).symm.trans hfx1) (by decide)
  let σ : Fin (i + 1) → Fin i := fun k ↦ if hk : k.val < i then ⟨k.val, hk⟩ else ⟨0, by omega⟩
  have hminor_mem : minorOp f₁ σ ∈ (janovClone I).ops i := (janovClone I).minorOp_mem hf₁ σ
  have heq_op : minorOp f₁ σ = janovOp i := by
    funext y
    let yGraph : Fin (i + 1) → Fin 3 := snoc3 y (janovOp i y)
    have hyGraph_mem : yGraph ∈ opGraph (janovOp i) := by
      rw [mem_opGraph_iff]
      change Fin.snoc (α := fun _ ↦ Fin 3) y (janovOp i y) (Fin.last i) =
        janovOp i (Fin.init (Fin.snoc (α := fun _ ↦ Fin 3) y (janovOp i y)))
      rw [Fin.snoc_last, Fin.init_snoc]
    have hagree : f₁ (y ∘ σ) = f₁ yGraph := eq_of_forall_eq_of_opDependsOn fun k hk ↦ by
      have hk_ne : k ≠ Fin.last i := fun h ↦ hnot_dep_last (h ▸ hk)
      rcases Fin.exists_castSucc_eq.mpr hk_ne with ⟨k₀, rfl⟩
      simp [σ, yGraph, snoc3, k₀.isLt]
    rw [minorOp_apply, hagree, hEq hyGraph_mem]
    simp [yGraph, snoc3]
  rwa [← heq_op]

/-- For $I \subseteq \mathbb{N} \setminus \{1\}$ and $i \ge 2$, the graph $g_i^\bullet$ of
`janovOp i` is an algebraic set of $\mathbf{Z}_I$ if and only if $i \in I$. -/
theorem opGraph_isAlgSet_janovClone_iff {I : Set ℕ} (hI : ∀ j ∈ I, 2 ≤ j) {i : ℕ} (hi : 2 ≤ i) :
    (janovClone I).IsAlgSet (i + 1) (opGraph (janovOp i)) ↔ i ∈ I := by
  rw [← janovOp_mem_janovClone_iff hI hi]
  refine ⟨fun hAlg ↦ ?_, fun hmem ↦ Clone.isAlgSet_opGraph_of_mem hmem⟩
  let ones : Fin (i + 1) → Fin 3 := fun _ ↦ 1
  have hones_notMem : ones ∉ opGraph (janovOp i) := by
    rw [mem_opGraph_iff]
    have h0 : janovOp i (Fin.init ones) = 0 :=
      janovOp_eq_zero_of_notMem (const_notMem_janovSet (m := i) 1)
    simp only [ones, h0]; decide
  rcases (Clone.isAlgSet_iff_forall_notMem (Nat.succ_pos i)).mp hAlg ones hones_notMem with
    ⟨f₁, hf₁, f₂, hf₂, hEq, hne⟩
  have hones_val : ∀ f : (Fin (i + 1) → Fin 3) → Fin 3,
      f ∈ (janovClone I).ops (i + 1) → opEssentialArity f ≠ 1 → f ones = 0 := by
    intro f hf hess
    by_cases h0 : opEssentialArity f = 0
    · simp [janovClone_eq_zero_of_const hI hf (opEssentialArity_eq_zero_iff.mp h0)]
    · rcases janovClone_shape_of_two_le_essArity hI hf (by omega) with ⟨_, l, _, _, _, _, hf_zero⟩
      exact hf_zero ones (const_notMem_janovSet (m := l) 1)
  by_cases hess₁ : opEssentialArity f₁ = 1
  · by_cases hess₂ : opEssentialArity f₂ = 1
    · rcases Clone.mem_bot_ops_iff.mp
          (janovClone_mem_bot_of_essArity_eq_one hI hf₁ (isEssentiallyUnaryOp_iff.mpr hess₁)) with
        ⟨p₁, hp₁⟩
      rcases Clone.mem_bot_ops_iff.mp
          (janovClone_mem_bot_of_essArity_eq_one hI hf₂ (isEssentiallyUnaryOp_iff.mpr hess₂)) with
        ⟨p₂, hp₂⟩
      exact False.elim (hne (by simp [hp₁, hp₂, ones]))
    · exact opGraph_isAlgSet_imp_mem_of_split hI hi hf₂ hf₁ hEq.symm hess₂ hess₁
  · by_cases hess₂ : opEssentialArity f₂ = 1
    · exact opGraph_isAlgSet_imp_mem_of_split hI hi hf₁ hf₂ hEq hess₁ hess₂
    · exact False.elim (hne ((hones_val f₁ hf₁ hess₁).trans (hones_val f₂ hf₂ hess₂).symm))

/-- There are continuum-many (`𝔠 = 2 ^ ℵ₀`) algebraically inequivalent clones on `Fin 3`. -/
theorem card_algEquivQuot_fin_three :
    Cardinal.mk (Clone.AlgEquivQuot (Fin 3)) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · exact (Cardinal.mk_le_of_surjective (Clone.surjective_algEquivQuotMk (Fin 3))).trans
      (Clone.card_le_continuum (Fin 3))
  · let NatGeTwo := {n : ℕ // 2 ≤ n}
    have hcard_idx : Cardinal.mk NatGeTwo = Cardinal.aleph0 := by
      let e : ℕ ≃ NatGeTwo :=
        { toFun := fun n ↦ ⟨n + 2, by omega⟩, invFun := fun m ↦ m.1 - 2,
          left_inv := fun n ↦ by simp,
          right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by dsimp only; omega) }
      rw [← Cardinal.mk_congr e, Cardinal.mk_nat]
    let liftIdx : Set NatGeTwo → Set ℕ := fun S ↦ Subtype.val '' S
    have hlift_ge : ∀ S : Set NatGeTwo, ∀ i ∈ liftIdx S, 2 ≤ i := by
      rintro S _ ⟨⟨i, hi⟩, _, rfl⟩; exact hi
    have hlift_inj : Function.Injective liftIdx := Set.image_injective.mpr Subtype.val_injective
    let ψ : Set NatGeTwo → Clone.AlgEquivQuot (Fin 3) :=
      fun S ↦ Clone.algEquivQuotMk (janovClone (liftIdx S))
    have hψ_inj : Function.Injective ψ := by
      intro S₁ S₂ h
      have hAlg : (janovClone (liftIdx S₁)).AlgEquiv (janovClone (liftIdx S₂)) :=
        Clone.algEquivQuotMk_eq_iff.mp h
      apply hlift_inj; ext i
      by_cases hi : 2 ≤ i
      · have hsets := Clone.algEquiv_iff.mp hAlg (i + 1) (Nat.succ_pos i)
        have hmem_iff : (janovClone (liftIdx S₁)).IsAlgSet (i + 1) (opGraph (janovOp i)) ↔
            (janovClone (liftIdx S₂)).IsAlgSet (i + 1) (opGraph (janovOp i)) := by
          simpa [Clone.mem_algSets_iff] using Set.ext_iff.mp hsets (opGraph (janovOp i))
        rw [← opGraph_isAlgSet_janovClone_iff (hlift_ge S₁) hi,
          ← opGraph_isAlgSet_janovClone_iff (hlift_ge S₂) hi, hmem_iff]
      · exact iff_of_false (fun hm ↦ hi (hlift_ge S₁ i hm)) (fun hm ↦ hi (hlift_ge S₂ i hm))
    calc
      Cardinal.continuum = 2 ^ Cardinal.aleph0 := Cardinal.two_power_aleph0.symm
      _ = 2 ^ Cardinal.mk NatGeTwo := by rw [hcard_idx]
      _ = Cardinal.mk (Set NatGeTwo) := Cardinal.mk_set.symm
      _ ≤ Cardinal.mk (Clone.AlgEquivQuot (Fin 3)) := Cardinal.mk_le_of_injective hψ_inj

end JanovAlgebras

end Papers.arxiv_2107_11063
