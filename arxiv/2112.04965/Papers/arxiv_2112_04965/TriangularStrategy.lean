module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Permutations of counters on
   a table", arXiv:2112.04965, https://arxiv.org/abs/2112.04965. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Multiplicity
public import Papers.arxiv_2112_04965.Game

import Mathlib.Data.Nat.PadicValNat

/-!
# Triangular-Basis Strategy and Prime-Power Lifting

Shared constructive winning-strategy engine for the $(G, p^b)$-counter-permutation game from
Sections 4, 5, and 6 of Samuel Korsky's "Permutations of counters on a table" (`arXiv:2112.04965`).

## Main declarations

- `Papers.arxiv_2112_04965.padicBlock`, `Papers.arxiv_2112_04965.padicBlock_length`,
  `Papers.arxiv_2112_04965.padicBlock_eq_ofFn`: recursive block construction matching the
  $p$-adic valuation move sequence $y_i = x_{v_p(i)}$ of length $p^k - 1$.
- `Papers.arxiv_2112_04965.wins_padicBlock_of_triangular`,
  `Papers.arxiv_2112_04965.wins_padicOfFn_of_triangular`: winning-strategy theorem for any
  spanning family $(x_0, \dots, x_{n-1})$ in $\mathbb{Z}_p^n$ on which a subgroup
  $G \le S_n$ acts upper-triangularly.
- `Papers.arxiv_2112_04965.mulPAddHom`, `Papers.arxiv_2112_04965.liftMoves`,
  `Papers.arxiv_2112_04965.liftMoves_length`, `Papers.arxiv_2112_04965.liftMoves_getElem`,
  `Papers.arxiv_2112_04965.wins_liftMoves`,
  `Papers.arxiv_2112_04965.exists_wins_pow_of_wins_prime`: inductive prime-power modulus
  lifting from $\mathbb{Z}_p$ to $\mathbb{Z}_{p^b}$ in $(p^b)^n - 1$ moves.

## Source correspondence

- Section 4 (`main.tex`): $p$-adic valuation strategy `padicBlock` and triangular elimination
  argument (`wins_padicBlock_of_triangular`, `wins_padicOfFn_of_triangular`).
- Section 5 (`main.tex`): inductive lifting construction `liftMoves` from modulus $p^b$ to
  $p^{b+1}$ (`liftMoves_length`, `liftMoves_getElem`, `wins_liftMoves`,
  `exists_wins_pow_of_wins_prime`).
- Section 6 (`main.tex`): subgroup-general triangular strategy and prime-power lifting.
-/

@[expose] public section

namespace Papers.arxiv_2112_04965

section PadicBlock

/-- Recursive `p`-adic block sequence built from a family of vectors `x : ℕ → (Fin n → ZMod p)`:
at level `k + 1`, repeats `padicBlock p x k ++ [x k]` `p - 1` times before a final
`padicBlock p x k`. -/
def padicBlock {n : ℕ} (p : ℕ) (x : ℕ → (Fin n → ZMod p)) : ℕ → List (Fin n → ZMod p)
  | 0 => []
  | k + 1 => (List.replicate (p - 1) (padicBlock p x k ++ [x k])).flatten ++ padicBlock p x k

@[simp]
lemma padicBlock_zero {n p : ℕ} (x : ℕ → (Fin n → ZMod p)) : padicBlock p x 0 = [] := rfl

lemma padicBlock_succ {n p : ℕ} (x : ℕ → (Fin n → ZMod p)) (k : ℕ) :
    padicBlock p x (k + 1) =
      (List.replicate (p - 1) (padicBlock p x k ++ [x k])).flatten ++ padicBlock p x k := rfl

private lemma length_replicate_flatten {α : Type*} (t : ℕ) (l : List α) :
    (List.replicate t l).flatten.length = t * l.length := by
  induction t with
  | zero => simp
  | succ t ih => simp [List.replicate_succ, ih, Nat.succ_mul, add_comm]

/-- For `p > 0`, the level-`k` block `padicBlock p x k` has length `p ^ k - 1`. -/
theorem padicBlock_length {n p : ℕ} (hp : 0 < p) (x : ℕ → (Fin n → ZMod p)) (k : ℕ) :
    (padicBlock p x k).length = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    rw [padicBlock_succ, List.length_append, length_replicate_flatten, List.length_append,
      List.length_singleton, ih, Nat.sub_add_cancel hpow,
      ← Nat.add_sub_assoc hpow, Nat.sub_mul, one_mul,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp), pow_succ']

private lemma multiplicity_add_pow_eq {p k s : ℕ} (hp : 1 < p) (hs0 : 0 < s)
    (hs : s + p ^ k < p ^ (k + 1)) :
    multiplicity p (s + p ^ k) = multiplicity p s := by
  have hlt1 : s < p ^ (k + 1) := lt_of_le_of_lt (Nat.le_add_right s (p ^ k)) hs
  have hfin1 : FiniteMultiplicity p s :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne', hs0⟩
  have hfin2 : FiniteMultiplicity p (s + p ^ k) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne', Nat.add_pos_left hs0 _⟩
  have hndvd1 : ¬ p ^ (k + 1) ∣ s := Nat.not_dvd_of_pos_of_lt hs0 hlt1
  have hndvd2 : ¬ p ^ (k + 1) ∣ s + p ^ k :=
    Nat.not_dvd_of_pos_of_lt (Nat.add_pos_left hs0 _) hs
  have hm1 : multiplicity p s ≤ k :=
    Nat.lt_succ_iff.mp (hfin1.multiplicity_lt_iff_not_dvd.mpr hndvd1)
  have hm2 : multiplicity p (s + p ^ k) ≤ k :=
    Nat.lt_succ_iff.mp (hfin2.multiplicity_lt_iff_not_dvd.mpr hndvd2)
  apply le_antisymm
  · refine hfin1.le_multiplicity_of_pow_dvd ?_
    have hdvd : p ^ multiplicity p (s + p ^ k) ∣ p ^ k := Nat.pow_dvd_pow p hm2
    exact (Nat.dvd_add_left hdvd).mp (pow_multiplicity_dvd p (s + p ^ k))
  · refine hfin2.le_multiplicity_of_pow_dvd ?_
    have hdvd : p ^ multiplicity p s ∣ p ^ k := Nat.pow_dvd_pow p hm1
    exact Nat.dvd_add (pow_multiplicity_dvd p s) hdvd

private lemma replicate_padicBlock_eq_ofFn {n p k : ℕ} (hp : Nat.Prime p)
    (x : ℕ → (Fin n → ZMod p))
    (ih : padicBlock p x k =
      List.ofFn (fun i : Fin (p ^ k - 1) ↦ x (multiplicity p (i.1 + 1)))) :
    ∀ t : ℕ, t ≤ p - 1 →
      (List.replicate t (padicBlock p x k ++ [x k])).flatten ++ padicBlock p x k =
        List.ofFn (fun i : Fin ((t + 1) * p ^ k - 1) ↦ x (multiplicity p (i.1 + 1))) := by
  intro t ht
  have hpow : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hstep : padicBlock p x k ++ [x k] =
      List.ofFn (fun i : Fin (p ^ k) ↦ x (multiplicity p (i.1 + 1))) := by
    apply List.ext_getElem
    · simp [padicBlock_length hp.pos, Nat.sub_add_cancel hpow]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      by_cases hil : i < (padicBlock p x k).length
      · rw [List.getElem_append_left hil]
        simp only [ih, List.getElem_ofFn]
      · have hlen : (padicBlock p x k).length = p ^ k - 1 := padicBlock_length hp.pos x k
        have hilt : i < p ^ k := by simpa [List.length_ofFn] using hi2
        have hisub : i - (padicBlock p x k).length = 0 := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hil)]
        simp only [hisub, List.getElem_singleton]
        have hi1eq : i + 1 = p ^ k := by omega
        rw [hi1eq, multiplicity_base_pow hp.one_lt k]
  induction t with
  | zero => simpa using ih
  | succ t iht =>
    have iht' := iht (Nat.le_of_succ_le ht)
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, iht', hstep]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn]
      have hle : 1 ≤ (t + 1) * p ^ k := Nat.mul_pos (Nat.succ_pos t) hpow
      rw [← Nat.add_sub_assoc hle, add_comm (p ^ k), ← Nat.succ_mul]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      have hlt2 : i < (t + 2) * p ^ k - 1 := by simpa [List.length_ofFn] using hi2
      by_cases hip : i < p ^ k
      · have hiL : i < (List.ofFn (fun j : Fin (p ^ k) ↦
            x (multiplicity p (j.1 + 1)))).length := by
          simpa [List.length_ofFn] using hip
        rw [List.getElem_append_left hiL, List.getElem_ofFn]
      · have hiL : (List.ofFn (fun j : Fin (p ^ k) ↦
            x (multiplicity p (j.1 + 1)))).length ≤ i := by
          simpa [List.length_ofFn] using Nat.le_of_not_lt hip
        rw [List.getElem_append_right hiL, List.getElem_ofFn]
        simp only [List.length_ofFn]
        have hip' : p ^ k ≤ i := Nat.le_of_not_lt hip
        have hjpos : 0 < i - p ^ k + 1 := Nat.succ_pos _
        have hlt2' : i < (t + 1) * p ^ k + p ^ k - 1 := by
          rwa [Nat.succ_mul] at hlt2
        have hmul : (t + 1) * p ^ k ≤ (p - 1) * p ^ k :=
          Nat.mul_le_mul_right (p ^ k) ht
        have hs : (i - p ^ k + 1) + p ^ k < p ^ (k + 1) := by
          have h1 : (i - p ^ k + 1) + p ^ k < (p - 1) * p ^ k + p ^ k := by omega
          have h2 : (p - 1) * p ^ k + p ^ k = p ^ (k + 1) := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos),
              pow_succ']
          omega
        have hieq : i + 1 = (i - p ^ k + 1) + p ^ k := by omega
        rw [hieq, multiplicity_add_pow_eq hp.one_lt hjpos hs]

/-- For a prime `p`, the recursive `padicBlock p x k` equals the explicit `p`-adic valuation
sequence `i ↦ x (multiplicity p (i + 1))` of length `p ^ k - 1`. -/
theorem padicBlock_eq_ofFn {n p : ℕ} (hp : Nat.Prime p) (x : ℕ → (Fin n → ZMod p)) (k : ℕ) :
    padicBlock p x k =
      List.ofFn (fun i : Fin (p ^ k - 1) ↦ x (multiplicity p (i.1 + 1))) := by
  induction k with
  | zero => simp [padicBlock_zero]
  | succ k ih =>
    have hrep := replicate_padicBlock_eq_ofFn hp x ih (p - 1) le_rfl
    have hpow : (p - 1 + 1) * p ^ k - 1 = p ^ (k + 1) - 1 := by
      rw [Nat.sub_add_cancel hp.pos, pow_succ']
    rw [padicBlock_succ, hrep]
    apply List.ext_getElem
    · simp [hpow]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]

/-- For `1 < p` and `i : Fin (p ^ n - 1)`, the `p`-adic multiplicity of `i.1 + 1` is strictly
less than `n`. -/
lemma multiplicity_add_one_lt {p n : ℕ} (hp : 1 < p) (i : Fin (p ^ n - 1)) :
    multiplicity p (i.1 + 1) < n := by
  have hfin : FiniteMultiplicity p (i.1 + 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne', Nat.succ_pos i.1⟩
  rw [hfin.multiplicity_lt_iff_not_dvd]
  have hlt : i.1 + 1 < p ^ n := by omega
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.1) hlt

end PadicBlock

section ExecMovesAPI

private lemma execMoves_append {n m : ℕ} (x : Fin n → ZMod m) :
    ∀ (ms₁ ms₂ : List (Fin n → ZMod m)) (perms : List (Equiv.Perm (Fin n))),
      perms.length = ms₁.length + ms₂.length →
      execMoves x (ms₁ ++ ms₂) perms =
        execMoves (execMoves x ms₁ (perms.take ms₁.length)) ms₂ (perms.drop ms₁.length)
  | [], ms₂, perms, _ => by simp
  | _ :: _, _, [], hlen => by
    simp only [List.length_nil, List.length_cons] at hlen
    omega
  | y :: ys, ms₂, s :: ss, hlen => by
    simp only [List.cons_append, execMoves_cons_cons, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons]
    have hlen' : ss.length = ys.length + ms₂.length := by
      simp only [List.length_cons] at hlen
      omega
    exact execMoves_append (permAct s (x + y)) ys ms₂ ss hlen'

private lemma WinsFrom.map_addMonoidHom {n m₁ m₂ : ℕ} {S : Set (Equiv.Perm (Fin n))}
    (φ : ZMod m₁ →+ ZMod m₂) :
    ∀ {ms : List (Fin n → ZMod m₁)} {a : Fin n → ZMod m₁},
      WinsFrom S a ms → WinsFrom S (fun i ↦ φ (a i)) (ms.map (fun y i ↦ φ (y i)))
  | [], a, ha => by
    rw [winsFrom_nil] at ha
    subst ha
    simp only [List.map_nil, winsFrom_nil]
    ext i
    simp
  | y :: rest, a, ha => by
    rw [winsFrom_cons] at ha
    rw [List.map_cons, winsFrom_cons]
    rcases ha with rfl | hrest
    · exact Or.inl (by ext i; simp)
    · refine Or.inr fun s hs ↦ ?_
      have hstep : (fun i ↦ φ (permAct s (a + y) i)) =
          permAct s ((fun i ↦ φ (a i)) + (fun i ↦ φ (y i))) := by
        ext i
        simp [permAct_apply]
      rw [← hstep]
      exact WinsFrom.map_addMonoidHom φ (hrest s hs)

end ExecMovesAPI

section TriangularStrategy

private def extVec {n p : ℕ} (x : Fin n → (Fin n → ZMod p)) (k : ℕ) : Fin n → ZMod p :=
  if h : k < n then x ⟨k, h⟩ else 0

private lemma extVec_of_lt {n p : ℕ} (x : Fin n → (Fin n → ZMod p)) {k : ℕ} (hk : k < n) :
    extVec x k = x ⟨k, hk⟩ := by
  delta extVec
  split_ifs
  rfl

private lemma extVec_of_not_lt {n p : ℕ} (x : Fin n → (Fin n → ZMod p)) {k : ℕ} (hk : ¬ k < n) :
    extVec x k = 0 := by
  delta extVec
  split_ifs
  rfl

private lemma permAct_sub_extVec_mem {n p : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (x : Fin n → (Fin n → ZMod p))
    (htri : ∀ (j : Fin n) (g : Equiv.Perm (Fin n)), g ∈ G →
      permAct g (x j) - x j ∈
        Submodule.span (ZMod p) ((fun i : Fin n ↦ x i) '' {i | i < j}))
    {k : ℕ} (hk : k < n) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    permAct g (extVec x k) - extVec x k ∈
      Submodule.span (ZMod p) (extVec x '' Set.Iio k) := by
  rw [extVec_of_lt x hk]
  refine Submodule.span_mono ?_ (htri ⟨k, hk⟩ g hg)
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨i.1, hi, ?_⟩
  exact extVec_of_lt x i.2

private lemma permAct_mem_span_Iio {n p : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (x : Fin n → (Fin n → ZMod p))
    (htri : ∀ (j : Fin n) (g : Equiv.Perm (Fin n)), g ∈ G →
      permAct g (x j) - x j ∈
        Submodule.span (ZMod p) ((fun i : Fin n ↦ x i) '' {i | i < j})) :
    ∀ (k : ℕ) (g : Equiv.Perm (Fin n)), g ∈ G →
      ∀ u ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k),
        permAct g u ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k) := by
  intro k g hg u hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨i, hi, rfl⟩
    by_cases hin : i < n
    · have hsub : permAct g (extVec x i) - extVec x i ∈
          Submodule.span (ZMod p) (extVec x '' Set.Iio k) :=
        Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_of_lt hi)))
          (permAct_sub_extVec_mem G x htri hin hg)
      have hx : extVec x i ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k) :=
        Submodule.subset_span ⟨i, hi, rfl⟩
      simpa [sub_add_cancel] using Submodule.add_mem _ hsub hx
    · rw [extVec_of_not_lt x hin, permAct_zero]
      exact Submodule.zero_mem _
  | zero => simp
  | add a b _ _ ha hb =>
    rw [permAct_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [permAct_smul]
    exact Submodule.smul_mem _ c ha

private lemma padicBlock_mem_span_Iio {n p : ℕ} (x : Fin n → (Fin n → ZMod p)) :
    ∀ (k : ℕ) (y : Fin n → ZMod p), y ∈ padicBlock p (extVec x) k →
      y ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k)
  | 0, y, hy => by simp [padicBlock_zero] at hy
  | k + 1, y, hy => by
    rw [padicBlock_succ, List.mem_append] at hy
    rcases hy with hy1 | hy2
    · rw [List.mem_flatten] at hy1
      rcases hy1 with ⟨l, hl1, hl2⟩
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl1
      rw [List.mem_append, List.mem_singleton] at hl2
      rcases hl2 with hyB | rfl
      · exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
          (padicBlock_mem_span_Iio x k y hyB)
      · exact Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩
    · exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
        (padicBlock_mem_span_Iio x k y hy2)

private lemma execMoves_of_mem_span {n p : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (x : Fin n → (Fin n → ZMod p))
    (htri : ∀ (j : Fin n) (g : Equiv.Perm (Fin n)), g ∈ G →
      permAct g (x j) - x j ∈
        Submodule.span (ZMod p) ((fun i : Fin n ↦ x i) '' {i | i < j}))
    {k : ℕ} (hk : k < n) (c : ZMod p) :
    ∀ (ms : List (Fin n → ZMod p)) (w : Fin n → ZMod p) (perms : List (Equiv.Perm (Fin n))),
      (∀ y ∈ ms, y ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k)) →
      w ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k) →
      perms.length = ms.length →
      (∀ s ∈ perms, s ∈ G) →
      ∃ w' ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k),
        execMoves (c • extVec x k + w) ms perms = c • extVec x k + w' := by
  intro ms
  induction ms with
  | nil =>
    intro w perms _ hw _ _
    exact ⟨w, hw, by simp⟩
  | cons y ys ih =>
    intro w perms hms hw hlen hmem
    cases perms with
    | nil => simp at hlen
    | cons s ss =>
      have hsG : s ∈ G := hmem s List.mem_cons_self
      have hyW : y ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k) :=
        hms y List.mem_cons_self
      have hw1 : c • (permAct s (extVec x k) - extVec x k) + permAct s (w + y) ∈
          Submodule.span (ZMod p) (extVec x '' Set.Iio k) :=
        Submodule.add_mem _
          (Submodule.smul_mem _ c (permAct_sub_extVec_mem G x htri hk hsG))
          (permAct_mem_span_Iio G x htri k s hsG _ (Submodule.add_mem _ hw hyW))
      have heq : permAct s ((c • extVec x k + w) + y) =
          c • extVec x k +
            (c • (permAct s (extVec x k) - extVec x k) + permAct s (w + y)) := by
        rw [add_assoc, permAct_add, permAct_smul]
        have hdiff : c • permAct s (extVec x k) =
            c • extVec x k + c • (permAct s (extVec x k) - extVec x k) := by
          rw [← smul_add, add_sub_cancel]
        rw [hdiff, add_assoc]
      rw [execMoves_cons_cons, heq]
      exact ih _ ss
        (fun z hz ↦ hms z (List.mem_cons_of_mem y hz))
        hw1
        (by simpa using hlen)
        (fun t ht ↦ hmem t (List.mem_cons_of_mem s ht))

private lemma execMoves_replicate_padicBlock {n p : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (x : Fin n → (Fin n → ZMod p))
    (htri : ∀ (j : Fin n) (g : Equiv.Perm (Fin n)), g ∈ G →
      permAct g (x j) - x j ∈
        Submodule.span (ZMod p) ((fun i : Fin n ↦ x i) '' {i | i < j}))
    {k : ℕ} (hk : k < n) :
    ∀ (t : ℕ) (c : ZMod p) (w : Fin n → ZMod p) (perms : List (Equiv.Perm (Fin n))),
      w ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k) →
      perms.length =
        (List.replicate t (padicBlock p (extVec x) k ++ [extVec x k])).flatten.length →
      (∀ s ∈ perms, s ∈ G) →
      ∃ w' ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k),
        execMoves (c • extVec x k + w)
          (List.replicate t (padicBlock p (extVec x) k ++ [extVec x k])).flatten perms =
          (c + (t : ZMod p)) • extVec x k + w' := by
  intro t
  induction t with
  | zero =>
    intro c w perms hw _ _
    exact ⟨w, hw, by simp⟩
  | succ t ih =>
    intro c w perms hw hlen hmem
    let B := padicBlock p (extVec x) k
    have hlen' : perms.length =
        (B ++ [extVec x k]).length +
          (List.replicate t (B ++ [extVec x k])).flatten.length := by
      rw [List.replicate_succ, List.flatten_cons, List.length_append] at hlen
      exact hlen
    rw [List.replicate_succ, List.flatten_cons,
      execMoves_append (c • extVec x k + w) (B ++ [extVec x k])
        (List.replicate t (B ++ [extVec x k])).flatten perms hlen']
    have hlen1 :
        (perms.take (B ++ [extVec x k]).length).length = B.length + [extVec x k].length := by
      rw [List.length_take, Nat.min_eq_left (hlen' ▸ Nat.le_add_right _ _)]
      simp
    have hmemTake : ∀ s ∈ perms.take (B ++ [extVec x k]).length, s ∈ G :=
      fun s hs ↦ hmem s (List.mem_of_mem_take hs)
    rw [execMoves_append (c • extVec x k + w) B [extVec x k]
      (perms.take (B ++ [extVec x k]).length) hlen1]
    have htakeB : ((perms.take (B ++ [extVec x k]).length).take B.length).length = B.length := by
      rw [List.length_take, hlen1]
      omega
    obtain ⟨w₁, hw₁, hexB⟩ := execMoves_of_mem_span G x htri hk c B w
      ((perms.take (B ++ [extVec x k]).length).take B.length)
      (padicBlock_mem_span_Iio x k) hw htakeB
      (fun s hs ↦ hmemTake s (List.mem_of_mem_take hs))
    rw [hexB]
    have hdropLen : ((perms.take (B ++ [extVec x k]).length).drop B.length).length = 1 := by
      rw [List.length_drop, hlen1, List.length_singleton]
      omega
    cases hdrop : (perms.take (B ++ [extVec x k]).length).drop B.length with
    | nil =>
      have h0 : ([] : List (Equiv.Perm (Fin n))).length = 1 := hdrop ▸ hdropLen
      simp at h0
    | cons s ss =>
      have hss : ss = [] := by
        have h1 : (s :: ss).length = 1 := hdrop ▸ hdropLen
        exact List.length_eq_zero_iff.mp (by simpa using h1)
      subst hss
      have hsG : s ∈ G := by
        apply hmemTake s
        rw [← List.take_append_drop B.length (perms.take (B ++ [extVec x k]).length), hdrop]
        simp
      have hw₂ : (c + 1) • (permAct s (extVec x k) - extVec x k) + permAct s w₁ ∈
          Submodule.span (ZMod p) (extVec x '' Set.Iio k) :=
        Submodule.add_mem _
          (Submodule.smul_mem _ (c + 1) (permAct_sub_extVec_mem G x htri hk hsG))
          (permAct_mem_span_Iio G x htri k s hsG w₁ hw₁)
      have heqStep : execMoves (c • extVec x k + w₁) [extVec x k] [s] =
          (c + 1) • extVec x k +
            ((c + 1) • (permAct s (extVec x k) - extVec x k) + permAct s w₁) := by
        rw [execMoves_cons_cons, execMoves_nil_left]
        have hadd : (c • extVec x k + w₁) + extVec x k = (c + 1) • extVec x k + w₁ := by
          rw [add_smul, one_smul, add_right_comm]
        rw [hadd, permAct_add, permAct_smul]
        have hdiff : (c + 1) • permAct s (extVec x k) =
            (c + 1) • extVec x k + (c + 1) • (permAct s (extVec x k) - extVec x k) := by
          rw [← smul_add, add_sub_cancel]
        rw [hdiff, add_assoc]
      rw [heqStep]
      have hdropRem : (perms.drop (B ++ [extVec x k]).length).length =
          (List.replicate t (B ++ [extVec x k])).flatten.length := by
        rw [List.length_drop, hlen']
        omega
      obtain ⟨w', hw', hexRem⟩ := ih (c + 1) _ (perms.drop (B ++ [extVec x k]).length)
        hw₂ hdropRem (fun r hr ↦ hmem r (List.mem_of_mem_drop hr))
      refine ⟨w', hw', ?_⟩
      rw [hexRem, Nat.cast_succ, add_assoc, add_comm (t : ZMod p) 1]

private lemma winsFrom_padicBlock_of_mem {n p : ℕ} (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n → (Fin n → ZMod p))
    (htri : ∀ (j : Fin n) (g : Equiv.Perm (Fin n)), g ∈ G →
      permAct g (x j) - x j ∈
        Submodule.span (ZMod p) ((fun i : Fin n ↦ x i) '' {i | i < j})) :
    ∀ k : ℕ, k ≤ n →
      ∀ u ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k),
        WinsFrom (G : Set (Equiv.Perm (Fin n))) u (padicBlock p (extVec x) k)
  | 0, _, u, hu => by
    have hbot : Submodule.span (ZMod p) (extVec x '' Set.Iio 0) = ⊥ := by simp
    rw [hbot, Submodule.mem_bot] at hu
    subst hu
    simp
  | k + 1, hkn, u, hu => by
    have hk : k < n := Nat.lt_of_succ_le hkn
    have ih := winsFrom_padicBlock_of_mem hp G x htri k (Nat.le_of_lt hk)
    have hset : extVec x '' Set.Iio (k + 1) = insert (extVec x k) (extVec x '' Set.Iio k) := by
      have hIio : Set.Iio (k + 1) = insert k (Set.Iio k) := by
        ext i
        simp
      rw [hIio, Set.image_insert_eq]
    rw [hset, Submodule.mem_span_insert] at hu
    rcases hu with ⟨c, w, hw, rfl⟩
    let B := padicBlock p (extVec x) k
    have hne : NeZero p := ⟨hp.ne_zero⟩
    let t : ℕ := (-c).val
    have htlt : t < p := ZMod.val_lt (-c)
    have htle : t ≤ p - 1 := Nat.le_pred_of_lt htlt
    have hct : c + (t : ZMod p) = 0 := by
      simp [t]
    have hrepSplit : List.replicate (p - 1) (B ++ [extVec x k]) =
        List.replicate t (B ++ [extVec x k]) ++
          List.replicate (p - 1 - t) (B ++ [extVec x k]) := by
      rw [← List.replicate_add, Nat.add_sub_cancel' htle]
    have hblockEq : ∃ tail : List (Fin n → ZMod p),
        padicBlock p (extVec x) (k + 1) =
          ((List.replicate t (B ++ [extVec x k])).flatten ++ B) ++ tail := by
      by_cases hteq : t = p - 1
      · refine ⟨[], ?_⟩
        rw [padicBlock_succ, hteq]
        simp [B]
      · have htlt' : t < p - 1 := lt_of_le_of_ne htle hteq
        have hpos : p - 1 - t = (p - 1 - t - 1) + 1 := by omega
        refine ⟨[extVec x k] ++
            (List.replicate (p - 1 - t - 1) (B ++ [extVec x k])).flatten ++ B, ?_⟩
        conv_lhs =>
          rw [padicBlock_succ, hrepSplit, List.flatten_append, hpos, List.replicate_succ,
            List.flatten_cons]
        simp only [List.append_assoc, B]
    obtain ⟨tail, htail⟩ := hblockEq
    rw [htail]
    refine WinsFrom.append_right (G : Set (Equiv.Perm (Fin n))) ?_
    refine WinsFrom.append_of_execMoves (G : Set (Equiv.Perm (Fin n)))
      (P := fun v ↦ v ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio k)) ih ?_
    intro perms hlen hmem
    obtain ⟨w', hw', hex⟩ := execMoves_replicate_padicBlock G x htri hk t c w perms hw hlen hmem
    refine Or.inr ?_
    rw [hex, hct, zero_smul, zero_add]
    exact hw'

/-- Triangular-basis winning theorem: if `x : Fin n → (Fin n → ZMod p)` spans `Fin n → ZMod p`
and every `g ∈ G` satisfies the upper-triangular condition `permAct g (x j) - x j ∈ span {x_0,
..., x_{j-1}}`, then `padicBlock p` built from `x` wins the `(G, p)`-game. -/
theorem wins_padicBlock_of_triangular {n p : ℕ} (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n → (Fin n → ZMod p))
    (hspan : Submodule.span (ZMod p) (Set.range x) = ⊤)
    (htri : ∀ (j : Fin n) (g : Equiv.Perm (Fin n)), g ∈ G →
      permAct g (x j) - x j ∈
        Submodule.span (ZMod p) ((fun i : Fin n ↦ x i) '' {i | i < j})) :
    Wins (G : Set (Equiv.Perm (Fin n)))
      (padicBlock p (fun k ↦ if h : k < n then x ⟨k, h⟩ else 0) n) := by
  intro u
  have him : extVec x '' Set.Iio n = Set.range x := by
    ext v
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, (extVec_of_lt x hk).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, extVec_of_lt x i.2⟩
  have hu : u ∈ Submodule.span (ZMod p) (extVec x '' Set.Iio n) := by
    rw [him, hspan]
    trivial
  exact winsFrom_padicBlock_of_mem hp G x htri n le_rfl u hu

/-- Explicit `p`-adic valuation form of `wins_padicBlock_of_triangular`, matching the sequence
`i ↦ x (multiplicity p (i + 1))` of length `p ^ n - 1`. -/
theorem wins_padicOfFn_of_triangular {n p : ℕ} (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n → (Fin n → ZMod p))
    (hspan : Submodule.span (ZMod p) (Set.range x) = ⊤)
    (htri : ∀ (j : Fin n) (g : Equiv.Perm (Fin n)), g ∈ G →
      permAct g (x j) - x j ∈
        Submodule.span (ZMod p) ((fun i : Fin n ↦ x i) '' {i | i < j})) :
    Wins (G : Set (Equiv.Perm (Fin n)))
      (List.ofFn fun i : Fin (p ^ n - 1) ↦
        x ⟨multiplicity p (i.1 + 1), multiplicity_add_one_lt hp.one_lt i⟩) := by
  have heq : (List.ofFn fun i : Fin (p ^ n - 1) ↦
      x ⟨multiplicity p (i.1 + 1), multiplicity_add_one_lt hp.one_lt i⟩) =
      padicBlock p (extVec x) n := by
    rw [padicBlock_eq_ofFn hp (extVec x) n]
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    exact (extVec_of_lt x (multiplicity_add_one_lt hp.one_lt i)).symm
  rw [heq]
  exact wins_padicBlock_of_triangular hp G x hspan htri

end TriangularStrategy

section PrimePowerLifting

/-- Additive homomorphism `ZMod d →+ ZMod (p * d)` sending `a` to `(p * a.val : ZMod (p * d))`
for `0 < d`. -/
def mulPAddHom (p d : ℕ) (hd : 0 < d) : ZMod d →+ ZMod (p * d) where
  toFun a := ((p * a.val : ℕ) : ZMod (p * d))
  map_zero' := by simp
  map_add' a b := by
    have hdne : NeZero d := ⟨hd.ne'⟩
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) d
    have hmod : p * (a.val + b.val) =
        p * d * ((a.val + b.val) / d) + p * ((a.val + b.val) % d) := by
      calc
        p * (a.val + b.val) = p * (d * ((a.val + b.val) / d) + (a.val + b.val) % d) := by
          rw [hdiv]
        _ = p * d * ((a.val + b.val) / d) + p * ((a.val + b.val) % d) := by
          rw [mul_add, ← mul_assoc]
    have hcast : ((p * (a.val + b.val) : ℕ) : ZMod (p * d)) =
        ((p * ((a.val + b.val) % d) : ℕ) : ZMod (p * d)) := by
      rw [hmod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    simpa [mul_add, Nat.cast_add] using hcast.symm

@[simp]
lemma mulPAddHom_apply (p d : ℕ) (hd : 0 < d) (a : ZMod d) :
    mulPAddHom p d hd a = ((p * a.val : ℕ) : ZMod (p * d)) := rfl

lemma val_mulPAddHom {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (a : ZMod d) :
    (mulPAddHom p d hd a).val = p * a.val := by
  have hdne : NeZero d := ⟨hd.ne'⟩
  rw [mulPAddHom_apply, ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left a.val_lt hp)]

lemma mulPAddHom_injective {p d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    Function.Injective (mulPAddHom p d hd) := by
  intro a b hab
  have hdne : NeZero d := ⟨hd.ne'⟩
  have hval := congrArg ZMod.val hab
  rw [val_mulPAddHom hp hd, val_mulPAddHom hp hd] at hval
  exact ZMod.val_injective d (Nat.mul_left_cancel hp hval)

lemma castHom_mulPAddHom_eq_zero (p d : ℕ) (hd : 0 < d) (a : ZMod d) :
    ZMod.castHom (dvd_mul_right p d) (ZMod p) (mulPAddHom p d hd a) = 0 := by
  simp [mulPAddHom_apply]

lemma exists_eq_mulPAddHom_of_castHom_eq_zero {p d : ℕ} (hp : 0 < p) (hd : 0 < d)
    {w : ZMod (p * d)} (hw : ZMod.castHom (dvd_mul_right p d) (ZMod p) w = 0) :
    ∃ a : ZMod d, mulPAddHom p d hd a = w := by
  have hpd : NeZero (p * d) := ⟨(Nat.mul_pos hp hd).ne'⟩
  have hdne : NeZero d := ⟨hd.ne'⟩
  rw [← ZMod.natCast_zmod_val w, map_natCast, ZMod.natCast_eq_zero_iff] at hw
  have hdiv : w.val / p < d := Nat.div_lt_of_lt_mul (ZMod.val_lt w)
  refine ⟨((w.val / p : ℕ) : ZMod d), ?_⟩
  rw [mulPAddHom_apply, ZMod.val_natCast_of_lt hdiv, Nat.mul_div_cancel' hw, ZMod.natCast_zmod_val]

/-- Inductive lifting of a modulus-`p ^ b` winning move sequence `xMoves` and a modulus-`p`
winning move sequence `yMoves` to a modulus-`p ^ (b + 1)` move sequence:
`xLifted ++ yLifted.flatMap (fun y ↦ y :: xLifted)`. -/
def liftMoves {n : ℕ} (p b : ℕ) (xMoves : List (Fin n → ZMod (p ^ b)))
    (yMoves : List (Fin n → ZMod p)) : List (Fin n → ZMod (p ^ (b + 1))) :=
  let xLifted := xMoves.map (fun x i ↦ ((p * (x i).val : ℕ) : ZMod (p ^ (b + 1))))
  let yLifted := yMoves.map (fun y i ↦ ((y i).val : ZMod (p ^ (b + 1))))
  xLifted ++ yLifted.flatMap (fun y ↦ y :: xLifted)

private lemma length_flatMap_cons {α : Type*} (l₁ l₂ : List α) :
    (l₂.flatMap (fun y ↦ y :: l₁)).length = l₂.length * (l₁.length + 1) := by
  induction l₂ with
  | nil => simp
  | cons y ys ih =>
    simp [List.flatMap_cons, ih, Nat.succ_mul]
    omega

/-- For `p > 0`, lifting a sequence of length `p ^ (b * n) - 1` and a sequence of length
`p ^ n - 1` produces a sequence of length `p ^ ((b + 1) * n) - 1`. -/
theorem liftMoves_length {n p b : ℕ} (hp : 0 < p)
    (xMoves : List (Fin n → ZMod (p ^ b))) (yMoves : List (Fin n → ZMod p))
    (hxLen : xMoves.length = p ^ (b * n) - 1) (hyLen : yMoves.length = p ^ n - 1) :
    (liftMoves p b xMoves yMoves).length = p ^ ((b + 1) * n) - 1 := by
  have hbn : 1 ≤ p ^ (b * n) := Nat.one_le_pow (b * n) p hp
  have hn : 1 ≤ p ^ n := Nat.one_le_pow n p hp
  simp only [liftMoves, List.length_append, length_flatMap_cons, List.length_map, hxLen, hyLen,
    Nat.sub_add_cancel hbn]
  calc
    (p ^ (b * n) - 1) + (p ^ n - 1) * p ^ (b * n) =
        p ^ (b * n) + (p ^ n - 1) * p ^ (b * n) - 1 := by omega
    _ = p ^ n * p ^ (b * n) - 1 := by
        rw [add_comm (p ^ (b * n)), ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    _ = p ^ ((b + 1) * n) - 1 := by
        rw [← pow_add, add_comm n (b * n), ← Nat.succ_mul]

private lemma getElem_flatMap_cons {α : Type*} (l₁ : List α) :
    ∀ (l₂ : List α) (k : ℕ) (hk : k < (l₂.flatMap (fun y ↦ y :: l₁)).length),
      (l₂.flatMap (fun y ↦ y :: l₁))[k] =
        if hdiv : (l₁.length + 1) ∣ k then
          have hkl : k / (l₁.length + 1) < l₂.length := by
            rw [length_flatMap_cons] at hk
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          l₂[k / (l₁.length + 1)]
        else
          have hkm : k % (l₁.length + 1) - 1 < l₁.length := by
            have hnz : 1 ≤ k % (l₁.length + 1) :=
              Nat.pos_of_ne_zero fun h0 ↦ hdiv (Nat.dvd_of_mod_eq_zero h0)
            have hlt : k % (l₁.length + 1) < 1 + l₁.length :=
              Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.succ_pos _)) (add_comm _ 1)
            exact Nat.sub_lt_left_of_lt_add hnz hlt
          l₁[k % (l₁.length + 1) - 1]
  | [], k, hk => by simp at hk
  | y :: ys, k, hk => by
    by_cases hkM : k < l₁.length + 1
    · have hkM' : k < (y :: l₁).length := by simpa using hkM
      simp only [List.flatMap_cons, List.getElem_append_left hkM']
      split_ifs with hdiv
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · exact absurd hdiv (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkM)
      · simp only [Nat.mod_eq_of_lt hkM]
        rcases k with _ | k'
        · exact absurd (dvd_zero _) hdiv
        · simp
    · have hkge : (y :: l₁).length ≤ k := by
        simp only [List.length_cons]
        omega
      simp only [List.flatMap_cons, List.getElem_append_right hkge]
      have hksub : k - (y :: l₁).length < (ys.flatMap (fun z ↦ z :: l₁)).length := by
        have hk' := hk
        rw [List.flatMap_cons, List.length_append] at hk'
        omega
      have ih := getElem_flatMap_cons l₁ ys (k - (y :: l₁).length) hksub
      have hkEq : k = (k - (y :: l₁).length) + (l₁.length + 1) := by
        simp only [List.length_cons] at hkge ⊢
        omega
      have hdvdIff : l₁.length + 1 ∣ k ↔ l₁.length + 1 ∣ k - (y :: l₁).length := by
        conv_lhs => rw [hkEq]
        exact Nat.dvd_add_self_right
      have hdivEq : k / (l₁.length + 1) = (k - (y :: l₁).length) / (l₁.length + 1) + 1 := by
        conv_lhs => rw [hkEq]
        exact Nat.add_div_right _ (Nat.succ_pos _)
      have hmodEq : k % (l₁.length + 1) = (k - (y :: l₁).length) % (l₁.length + 1) := by
        conv_lhs => rw [hkEq]
        exact Nat.add_mod_right _ _
      rw [ih]
      split_ifs with h1 h2 h2
      · simp only [hdivEq, List.getElem_cons_succ]
      · exact (h2 (hdvdIff.mpr h1)).elim
      · exact (h1 (hdvdIff.mp h2)).elim
      · simp only [hmodEq]

private lemma getElem_append_flatMap_cons {α : Type*} (l₁ l₂ : List α) {i : ℕ}
    (hi : i < (l₁ ++ l₂.flatMap (fun y ↦ y :: l₁)).length) :
    (l₁ ++ l₂.flatMap (fun y ↦ y :: l₁))[i] =
      if hdiv : (l₁.length + 1) ∣ i + 1 then
        have hlt : (i + 1) / (l₁.length + 1) - 1 < l₂.length := by
          rw [List.length_append, length_flatMap_cons] at hi
          have hpos : 0 < (i + 1) / (l₁.length + 1) :=
            Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) hdiv) (Nat.succ_pos _)
          have hdivlt : (i + 1) / (l₁.length + 1) < l₂.length + 1 := by
            refine Nat.div_lt_of_lt_mul ?_
            calc
              i + 1 < l₁.length + l₂.length * (l₁.length + 1) + 1 := Nat.succ_lt_succ hi
              _ = (l₁.length + 1) * (l₂.length + 1) := by
                conv_lhs => rw [mul_add, mul_one]
                conv_rhs => rw [mul_comm, add_mul, mul_add, one_mul, mul_one]
                omega
          omega
        l₂[(i + 1) / (l₁.length + 1) - 1]
      else
        have hlt : (i + 1) % (l₁.length + 1) - 1 < l₁.length := by
          have hnz : 1 ≤ (i + 1) % (l₁.length + 1) :=
            Nat.pos_of_ne_zero fun h0 ↦ hdiv (Nat.dvd_of_mod_eq_zero h0)
          have hm : (i + 1) % (l₁.length + 1) < 1 + l₁.length :=
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.succ_pos _)) (add_comm _ 1)
          exact Nat.sub_lt_left_of_lt_add hnz hm
        l₁[(i + 1) % (l₁.length + 1) - 1] := by
  by_cases hil : i < l₁.length
  · rw [List.getElem_append_left hil]
    have hndvd : ¬ (l₁.length + 1) ∣ i + 1 :=
      Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
    split_ifs
    have hmod : (i + 1) % (l₁.length + 1) - 1 = i := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hmod]
  · have hle : l₁.length ≤ i := Nat.le_of_not_lt hil
    rw [List.getElem_append_right hle]
    have hk : i - l₁.length < (l₂.flatMap (fun y ↦ y :: l₁)).length := by
      rw [List.length_append] at hi
      omega
    rw [getElem_flatMap_cons l₁ l₂ (i - l₁.length) hk]
    have hiEq : i + 1 = (i - l₁.length) + (l₁.length + 1) := by omega
    have hdvdIff : l₁.length + 1 ∣ i + 1 ↔ l₁.length + 1 ∣ i - l₁.length := by
      rw [hiEq]
      exact Nat.dvd_add_self_right
    have hdivEq : (i + 1) / (l₁.length + 1) - 1 = (i - l₁.length) / (l₁.length + 1) := by
      rw [hiEq, Nat.add_div_right _ (Nat.succ_pos _), Nat.add_sub_cancel]
    have hmodEq : (i + 1) % (l₁.length + 1) = (i - l₁.length) % (l₁.length + 1) := by
      rw [hiEq, Nat.add_mod_right]
    split_ifs with h1 h2 h2
    · simp only [hdivEq]
    · exact (h2 (hdvdIff.mpr h1)).elim
    · exact (h1 (hdvdIff.mp h2)).elim
    · simp only [hmodEq]

lemma liftMoves_div_sub_one_lt {n p b : ℕ} (hp : 0 < p)
    (xMoves : List (Fin n → ZMod (p ^ b))) (yMoves : List (Fin n → ZMod p))
    (hxLen : xMoves.length = p ^ (b * n) - 1) (hyLen : yMoves.length = p ^ n - 1)
    {i : ℕ} (hi : i < (liftMoves p b xMoves yMoves).length)
    (hdiv : p ^ (b * n) ∣ i + 1) :
    (i + 1) / p ^ (b * n) - 1 < yMoves.length := by
  have hlen : (liftMoves p b xMoves yMoves).length = p ^ ((b + 1) * n) - 1 :=
    liftMoves_length hp xMoves yMoves hxLen hyLen
  rw [hlen] at hi
  have hbn : 0 < p ^ (b * n) := Nat.pow_pos hp
  have hpos : 0 < (i + 1) / p ^ (b * n) := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) hdiv) hbn
  have hlt : (i + 1) / p ^ (b * n) < p ^ n := by
    refine Nat.div_lt_of_lt_mul ?_
    have hmul : p ^ (b * n) * p ^ n = p ^ ((b + 1) * n) := by
      rw [← pow_add, Nat.succ_mul]
    rw [hmul]
    have hpow : 1 ≤ p ^ ((b + 1) * n) := Nat.one_le_pow _ p hp
    omega
  omega

lemma liftMoves_mod_sub_one_lt {n p b : ℕ} (hp : 0 < p)
    (xMoves : List (Fin n → ZMod (p ^ b)))
    (hxLen : xMoves.length = p ^ (b * n) - 1)
    {i : ℕ} (hndvd : ¬ p ^ (b * n) ∣ i + 1) :
    (i + 1) % p ^ (b * n) - 1 < xMoves.length := by
  have hbn : 0 < p ^ (b * n) := Nat.pow_pos hp
  have hnz : (i + 1) % p ^ (b * n) ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hlt : (i + 1) % p ^ (b * n) < p ^ (b * n) := Nat.mod_lt _ hbn
  omega

/-- Element-wise characterization of `liftMoves`: for 1-based index `i + 1`, entries where
`p ^ (b * n) ∣ i + 1` lift `yMoves[(i + 1) / p ^ (b * n) - 1]`, and all other entries lift
`p * xMoves[(i + 1) % p ^ (b * n) - 1]`. -/
theorem liftMoves_getElem {n p b : ℕ} (hp : 0 < p)
    (xMoves : List (Fin n → ZMod (p ^ b))) (yMoves : List (Fin n → ZMod p))
    (hxLen : xMoves.length = p ^ (b * n) - 1) (hyLen : yMoves.length = p ^ n - 1)
    {i : ℕ} (hi : i < (liftMoves p b xMoves yMoves).length) :
    (liftMoves p b xMoves yMoves)[i] =
      if hdiv : p ^ (b * n) ∣ i + 1 then
        have hy : (i + 1) / p ^ (b * n) - 1 < yMoves.length :=
          liftMoves_div_sub_one_lt hp xMoves yMoves hxLen hyLen hi hdiv
        fun j ↦ ((yMoves[(i + 1) / p ^ (b * n) - 1] j).val : ZMod (p ^ (b + 1)))
      else
        have hx : (i + 1) % p ^ (b * n) - 1 < xMoves.length :=
          liftMoves_mod_sub_one_lt hp xMoves hxLen hdiv
        fun j ↦ ((p * (xMoves[(i + 1) % p ^ (b * n) - 1] j).val : ℕ) : ZMod (p ^ (b + 1))) := by
  let xLifted := xMoves.map (fun x k ↦ ((p * (x k).val : ℕ) : ZMod (p ^ (b + 1))))
  let yLifted := yMoves.map (fun y k ↦ ((y k).val : ZMod (p ^ (b + 1))))
  have hM : xLifted.length + 1 = p ^ (b * n) := by
    have hbn : 1 ≤ p ^ (b * n) := Nat.one_le_pow _ p hp
    simp [xLifted, hxLen, Nat.sub_add_cancel hbn]
  change (xLifted ++ yLifted.flatMap (fun y ↦ y :: xLifted))[i] = _
  rw [getElem_append_flatMap_cons xLifted yLifted hi]
  split_ifs with h1 h2 h2
  · simp only [yLifted, List.getElem_map, hM]
  · exact (h2 (hM ▸ h1)).elim
  · exact (h1 (hM ▸ h2)).elim
  · simp only [xLifted, List.getElem_map, hM]

private def mulPowAddHom (p b : ℕ) (hp : 0 < p) :
    ZMod (p ^ b) →+ ZMod (p ^ (b + 1)) :=
  (ZMod.ringEquivCongr (pow_succ' p b).symm).toAddMonoidHom.comp
    (mulPAddHom p (p ^ b) (Nat.pow_pos hp))

private lemma mulPowAddHom_apply {p b : ℕ} (hp : 0 < p) (a : ZMod (p ^ b)) :
    mulPowAddHom p b hp a = ((p * a.val : ℕ) : ZMod (p ^ (b + 1))) := by
  simp [mulPowAddHom, mulPAddHom_apply]

private lemma exists_eq_mulPowAddHom {p b : ℕ} (hp : 0 < p) {w : ZMod (p ^ (b + 1))}
    (hw : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero b)) (ZMod p) w = 0) :
    ∃ a : ZMod (p ^ b), mulPowAddHom p b hp a = w := by
  let w' : ZMod (p * p ^ b) := ZMod.ringEquivCongr (pow_succ' p b) w
  have hw' : ZMod.castHom (dvd_mul_right p (p ^ b)) (ZMod p) w' = 0 := by
    have hcomp :
        (ZMod.castHom (dvd_mul_right p (p ^ b)) (ZMod p)).comp
            (ZMod.ringEquivCongr (pow_succ' p b)).toRingHom =
          ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero b)) (ZMod p) :=
      RingHom.ext_zmod _ _
    have happ := DFunLike.congr_fun hcomp w
    simpa [w'] using happ.trans hw
  obtain ⟨a, ha⟩ := exists_eq_mulPAddHom_of_castHom_eq_zero hp (Nat.pow_pos hp) hw'
  refine ⟨a, ?_⟩
  have heq := congrArg (ZMod.ringEquivCongr (pow_succ' p b).symm) ha
  simpa [mulPowAddHom, w', ZMod.ringEquivCongr_ringEquivCongr_apply,
    ZMod.ringEquivCongr_refl_apply] using heq

private def modPProj {n p b : ℕ} (u : Fin n → ZMod (p ^ (b + 1))) : Fin n → ZMod p :=
  fun i ↦ ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero b)) (ZMod p) (u i)

private lemma modPProj_add {n p b : ℕ} (u v : Fin n → ZMod (p ^ (b + 1))) :
    modPProj (u + v) = modPProj u + modPProj v := by
  ext i
  simp [modPProj]

private lemma modPProj_permAct {n p b : ℕ} (g : Equiv.Perm (Fin n))
    (u : Fin n → ZMod (p ^ (b + 1))) :
    modPProj (permAct g u) = permAct g (modPProj u) := by
  ext i
  simp [modPProj, permAct_apply]

private lemma modPProj_liftX {n p b : ℕ} (x : Fin n → ZMod (p ^ b)) :
    modPProj (fun i ↦ ((p * (x i).val : ℕ) : ZMod (p ^ (b + 1)))) = 0 := by
  ext i
  simp [modPProj]

private lemma modPProj_liftY {n p b : ℕ} (y : Fin n → ZMod p) (hp : 0 < p) :
    modPProj (fun i ↦ ((y i).val : ZMod (p ^ (b + 1)))) = y := by
  have hne : NeZero p := ⟨hp.ne'⟩
  ext i
  simp [modPProj]

private lemma modPProj_execMoves_of_zero {n p b : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    ∀ (ms : List (Fin n → ZMod (p ^ (b + 1)))) (u : Fin n → ZMod (p ^ (b + 1)))
      (perms : List (Equiv.Perm (Fin n))),
      (∀ z ∈ ms, modPProj z = 0) →
      perms.length = ms.length →
      (∀ s ∈ perms, s ∈ G) →
      ∃ g ∈ G, modPProj (execMoves u ms perms) = permAct g (modPProj u)
  | [], u, _, _, _, _ => ⟨1, G.one_mem, by simp⟩
  | z :: zs, u, [], _, hlen, _ => by simp at hlen
  | z :: zs, u, s :: ss, hms, hlen, hmem => by
    have hz : modPProj z = 0 := hms z List.mem_cons_self
    have hs : s ∈ G := hmem s List.mem_cons_self
    obtain ⟨h, hh, heq⟩ := modPProj_execMoves_of_zero G zs (permAct s (u + z)) ss
      (fun w hw ↦ hms w (List.mem_cons_of_mem z hw))
      (by simpa using hlen)
      (fun t ht ↦ hmem t (List.mem_cons_of_mem s ht))
    refine ⟨h * s, G.mul_mem hh hs, ?_⟩
    rw [execMoves_cons_cons, heq, modPProj_permAct, modPProj_add, hz, add_zero, permAct_mul]

private lemma winsFrom_xLifted_of_modPProj_eq_zero {n p b : ℕ} (hp : 0 < p)
    (G : Subgroup (Equiv.Perm (Fin n))) {xMoves : List (Fin n → ZMod (p ^ b))}
    (hx : Wins (G : Set (Equiv.Perm (Fin n))) xMoves)
    {u : Fin n → ZMod (p ^ (b + 1))} (hu : modPProj u = 0) :
    WinsFrom (G : Set (Equiv.Perm (Fin n))) u
      (xMoves.map (fun x i ↦ ((p * (x i).val : ℕ) : ZMod (p ^ (b + 1))))) := by
  have hlift : ∀ i : Fin n, ∃ a : ZMod (p ^ b), mulPowAddHom p b hp a = u i := fun i ↦
    exists_eq_mulPowAddHom hp (congrFun hu i)
  choose a ha using hlift
  have hau : (fun i ↦ mulPowAddHom p b hp (a i)) = u := funext ha
  have hmap : xMoves.map (fun x i ↦ ((p * (x i).val : ℕ) : ZMod (p ^ (b + 1)))) =
      xMoves.map (fun x i ↦ mulPowAddHom p b hp (x i)) := by
    refine List.map_congr_left fun x _ ↦ funext fun i ↦ ?_
    exact (mulPowAddHom_apply hp (x i)).symm
  rw [← hau, hmap]
  exact WinsFrom.map_addMonoidHom (mulPowAddHom p b hp) (hx a)

private lemma winsFrom_flatMap_of_modPProj_ne_zero {n p b : ℕ} (hp : 0 < p)
    (G : Subgroup (Equiv.Perm (Fin n))) {xMoves : List (Fin n → ZMod (p ^ b))}
    (hx : Wins (G : Set (Equiv.Perm (Fin n))) xMoves) :
    ∀ (ys : List (Fin n → ZMod p)) (w : Fin n → ZMod (p ^ (b + 1))),
      modPProj w ≠ 0 →
      WinsFrom (G : Set (Equiv.Perm (Fin n))) (modPProj w) ys →
      WinsFrom (G : Set (Equiv.Perm (Fin n))) w
        ((ys.map (fun y i ↦ ((y i).val : ZMod (p ^ (b + 1))))).flatMap
          (fun y ↦ y :: xMoves.map (fun x i ↦ ((p * (x i).val : ℕ) : ZMod (p ^ (b + 1))))))
  | [], w, hw0, hw => by
    rw [winsFrom_nil] at hw
    exact (hw0 hw).elim
  | y :: ys, w, hw0, hw => by
    let xLifted := xMoves.map (fun x i ↦ ((p * (x i).val : ℕ) : ZMod (p ^ (b + 1))))
    rw [winsFrom_cons] at hw
    have hstep : ∀ s ∈ G, WinsFrom (G : Set (Equiv.Perm (Fin n))) (permAct s (modPProj w + y)) ys :=
      hw.resolve_left hw0
    rw [List.map_cons, List.flatMap_cons, List.cons_append, winsFrom_cons]
    refine Or.inr fun s hs ↦ ?_
    let w' := permAct s (w + fun i ↦ ((y i).val : ZMod (p ^ (b + 1))))
    have hw'mod : modPProj w' = permAct s (modPProj w + y) := by
      simp [w', modPProj_permAct, modPProj_add, modPProj_liftY y hp]
    by_cases hw'0 : modPProj w' = 0
    · exact WinsFrom.append_right (G : Set (Equiv.Perm (Fin n)))
        (winsFrom_xLifted_of_modPProj_eq_zero hp G hx hw'0)
    · refine WinsFrom.append_of_execMoves (G : Set (Equiv.Perm (Fin n)))
        (P := fun v ↦ modPProj v ≠ 0 ∧ WinsFrom (G : Set (Equiv.Perm (Fin n))) (modPProj v) ys)
        (fun v ⟨hv0, hv⟩ ↦ winsFrom_flatMap_of_modPProj_ne_zero hp G hx ys v hv0 hv) ?_
      intro perms hlen hmem
      have hzero : ∀ z ∈ xLifted, modPProj z = 0 := by
        intro z hz
        rw [List.mem_map] at hz
        rcases hz with ⟨x, _, rfl⟩
        exact modPProj_liftX x
      obtain ⟨g, hgG, hmod⟩ := modPProj_execMoves_of_zero G xLifted w' perms hzero hlen hmem
      refine Or.inr ⟨?_, ?_⟩
      · rw [ne_eq, hmod, permAct_eq_zero_iff]
        exact hw'0
      · rw [hmod, hw'mod, ← permAct_mul]
        exact hstep (g * s) (G.mul_mem hgG hs)

/-- Inductive winning theorem for `liftMoves`: if `p` is prime and `G` is a subgroup of `S_n`,
lifting a winning sequence `xMoves` mod `p ^ b` and a winning sequence `yMoves` mod `p` produces
a winning sequence mod `p ^ (b + 1)`. -/
theorem wins_liftMoves {n p b : ℕ} (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n)))
    {xMoves : List (Fin n → ZMod (p ^ b))} {yMoves : List (Fin n → ZMod p)}
    (hx : Wins (G : Set (Equiv.Perm (Fin n))) xMoves)
    (hy : Wins (G : Set (Equiv.Perm (Fin n))) yMoves) :
    Wins (G : Set (Equiv.Perm (Fin n))) (liftMoves p b xMoves yMoves) := by
  intro u
  let xLifted := xMoves.map (fun x i ↦ ((p * (x i).val : ℕ) : ZMod (p ^ (b + 1))))
  change WinsFrom (G : Set (Equiv.Perm (Fin n))) u
    (xLifted ++ (yMoves.map (fun y i ↦ ((y i).val : ZMod (p ^ (b + 1))))).flatMap
      (fun y ↦ y :: xLifted))
  by_cases hu0 : modPProj u = 0
  · exact WinsFrom.append_right (G : Set (Equiv.Perm (Fin n)))
      (winsFrom_xLifted_of_modPProj_eq_zero hp.pos G hx hu0)
  · refine WinsFrom.append_of_execMoves (G : Set (Equiv.Perm (Fin n)))
      (P := fun v ↦ modPProj v ≠ 0 ∧ WinsFrom (G : Set (Equiv.Perm (Fin n))) (modPProj v) yMoves)
      (fun v ⟨hv0, hv⟩ ↦ winsFrom_flatMap_of_modPProj_ne_zero hp.pos G hx yMoves v hv0 hv) ?_
    intro perms hlen hmem
    have hzero : ∀ z ∈ xLifted, modPProj z = 0 := by
      intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨x, _, rfl⟩
      exact modPProj_liftX x
    obtain ⟨g, _, hmod⟩ := modPProj_execMoves_of_zero G xLifted u perms hzero hlen hmem
    refine Or.inr ⟨?_, hy _⟩
    rw [ne_eq, hmod, permAct_eq_zero_iff]
    exact hu0

/-- Given a prime `p`, a subgroup `G ≤ S_n`, and a winning sequence `yMoves` mod `p` of length
`p ^ n - 1`, for every `b : ℕ` there exists a winning sequence mod `p ^ b` of length
`(p ^ b) ^ n - 1`. -/
theorem exists_wins_pow_of_wins_prime {n p : ℕ} (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n))) {yMoves : List (Fin n → ZMod p)}
    (hy : Wins (G : Set (Equiv.Perm (Fin n))) yMoves) (hyLen : yMoves.length = p ^ n - 1)
    (b : ℕ) :
    ∃ moves : List (Fin n → ZMod (p ^ b)),
      Wins (G : Set (Equiv.Perm (Fin n))) moves ∧ moves.length = (p ^ b) ^ n - 1 := by
  induction b with
  | zero =>
    refine ⟨[], fun x ↦ ?_, by simp⟩
    rw [winsFrom_nil]
    have hne : NeZero (p ^ 0) := ⟨(Nat.pow_pos hp.pos).ne'⟩
    ext i
    have hlt : (x i).val < 1 := by simpa [pow_zero] using ZMod.val_lt (x i)
    exact (ZMod.val_eq_zero (x i)).mp (by omega)
  | succ b ih =>
    obtain ⟨xMoves, hx, hxLen⟩ := ih
    rw [← pow_mul] at hxLen
    refine ⟨liftMoves p b xMoves yMoves, wins_liftMoves hp G hx hy, ?_⟩
    rw [liftMoves_length hp.pos xMoves yMoves hxLen hyLen, ← pow_mul]

end PrimePowerLifting

end Papers.arxiv_2112_04965

end
