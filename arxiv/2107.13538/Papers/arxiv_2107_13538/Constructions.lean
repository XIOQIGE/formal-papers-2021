module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Kutsenko, "On constructions and properties of self-dual generalized bent functions",
arXiv:2107.13538 (v1), https://arxiv.org/abs/2107.13538. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2107_13538.Basic
public import Papers.arxiv_2107_13538.Symmetries

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Direct Sum, Maiorana–McFarland, and Iterative Constructions of Self-Dual Gbent Functions

This module formalizes Subsections 3.1, 3.2, and 3.4 of Section 3 (``)
of arXiv:2107.13538v1:

1. **Direct sum construction (Subsection 3.1, Proposition)**:
   For a finite family of generalized Boolean functions $f_k \in \mathcal{GF}_{n_k}^q$
   ($k \in \mathrm{Fin}\,r$), their direct sum $f(x^{(1)}, \dots, x^{(r)}) = \sum_k f_k(x^{(k)})$
   has multiplicative Walsh–Hadamard transform $H_f(y) = \prod_k H_{f_k}(y^{(k)})$. If each
   $f_k$ satisfies $\widetilde{f}_k = f_k + c_k (q / 2)$ with $c_k \in \mathbb{F}_2$ and an even
   number of nonzero $c_k$, then $f$ is self-dual gbent (and if an odd number of $c_k$ are
   nonzero, $f$ is anti-self-dual gbent).
2. **Generalized Maiorana–McFarland class (Subsection 3.2, Theorem
   `` and Corollary)**:
   For $k \in \mathbb{N}$ (representing $n = 2k$ variables), a permutation $\pi$ on
   $\mathbb{F}_2^k$, and $g \in \mathcal{GF}_k^q$, the generalized Maiorana–McFarland function
   $f(x, y) = \frac{q}{2}\langle x, \pi(y) \rangle + g(y)$ is regular gbent with dual
   $\widetilde{f}(x, y) = \frac{q}{2}\langle \pi^{-1}(x), y \rangle + g(\pi^{-1}(x))$.
   We prove the exact characterization (Theorem ``): $f$ is
   self-dual (respectively, anti-self-dual) gbent if and only if there exist $L \in \mathcal{O}_k$,
   $b \in \mathbb{F}_2^k$ of even (respectively, odd) Hamming weight, and $d \in \mathbb{Z}_q$ such
   that $\pi(y) = L(y + b)$ and $g(y) = \frac{q}{2}\langle b, y \rangle + d$ for all
   $y \in \mathbb{F}_2^k$. We also prove the exact cardinality formula (Section 3.2 Corollary):
   $$|\mathrm{SB}_{\mathcal{GM}^q}^+(2k)| = |\mathrm{SB}_{\mathcal{GM}^q}^-(2k)| =
   q \cdot 2^{k - 1} |\mathcal{O}_k| \qquad (k \ge 1).$$
3. **Iterative concatenation construction (Subsection 3.4, Proposition
   ``)**:
   Concatenating four functions $(f_0, f_1, f_2, f_3)$ on $\mathbb{F}_2^n$ into a function on
   $\mathbb{F}_2^{n+2}$ obeys the block Hadamard identity
   $\mathcal{H}_{n+2} = \frac{1}{2} H_2 \otimes \mathcal{H}_n$. Consequently:
   - (Part 1) If $f$ is regular gbent with dual $\widetilde{f}$, then the concatenation
     $(f, \widetilde{f}, \widetilde{f}, f + q/2)$ (sign vector
     $(F, \widetilde{F}, \widetilde{F}, -F)$) is self-dual gbent in $n + 2$ variables.
   - (Part 2) If $f$ is self-dual gbent and $g$ is anti-self-dual gbent, then the concatenation
     $(f, g, g + q/2, f)$ (sign vector $(F, G, -G, F)$) is self-dual gbent (and in particular
     gbent) in $n + 2$ variables.

## Main declarations

- `Papers.arxiv_2107_13538.directSumList`: direct sum of a finite list of generalized Boolean
  functions.
- `Papers.arxiv_2107_13538.isSelfDualGbent_directSum`: Section 3.1 Proposition (direct sum of
  (anti-)self-dual gbent functions with an even number of anti-self-dual summands is self-dual).
- `Papers.arxiv_2107_13538.splitHalfEquiv`, `Papers.arxiv_2107_13538.genMMFun`,
  `Papers.arxiv_2107_13538.genMMDualFun`, `Papers.arxiv_2107_13538.isDualGbent_genMMFun`:
  generalized Maiorana–McFarland functions and their duals.
- `Papers.arxiv_2107_13538.isSelfDualGbent_genMMFun_iff`,
  `Papers.arxiv_2107_13538.isAntiSelfDualGbent_genMMFun_iff`: Theorem
  ``.
- `Papers.arxiv_2107_13538.selfDualMMSet`, `Papers.arxiv_2107_13538.antiSelfDualMMSet`,
  `Papers.arxiv_2107_13538.card_selfDualMMSet`,
  `Papers.arxiv_2107_13538.card_antiSelfDualMMSet`: Section 3.2 Corollary (exact cardinality of
  $\mathrm{SB}_{\mathcal{GM}^q}^\pm(2k)$).
- `Papers.arxiv_2107_13538.concatFour`, `Papers.arxiv_2107_13538.normHadamard_concatFourVec`:
  four-block concatenation and block Hadamard transform identity.
- `Papers.arxiv_2107_13538.isSelfDualGbent_iterative_one`,
  `Papers.arxiv_2107_13538.isSelfDualGbent_iterative_two`,
  `Papers.arxiv_2107_13538.isGbent_iterative_two`: Proposition ``.

## Source correspondence

Section 3 (``), Subsections 3.1, 3.2, and 3.4 of Aleksandr Kutsenko,
*On constructions and properties of self-dual generalized bent functions* (`arXiv:2107.13538v1`):
- Subsection 3.1 Proposition (lines 156–168): `isSelfDualGbent_directSum`.
- Subsection 3.2 Theorem `` (lines 193–247):
  `isSelfDualGbent_genMMFun_iff`, `isAntiSelfDualGbent_genMMFun_iff`.
- Subsection 3.2 Corollary (lines 251–256): `card_selfDualMMSet`, `card_antiSelfDualMMSet`.
- Subsection 3.4 Proposition `` (lines 295–380):
  `isSelfDualGbent_iterative_one`, `isSelfDualGbent_iterative_two`, `isGbent_iterative_two`.

## Formalization Notes

None for the stated results (in Proposition `` part 2, the concatenated
function with sign vector $(F, G, -G, F)$ is in fact self-dual gbent, strengthening the stated
gbent conclusion).
-/

@[expose] public section

namespace Papers.arxiv_2107_13538

open scoped BigOperators Matrix

/-! ### Subsection 3.1: Direct Sum Construction -/

/-- Binary direct sum of two generalized Boolean functions $f_1 \in \mathcal{GF}_{n_1}^q$ and
$f_2 \in \mathcal{GF}_{n_2}^q$, giving a function in $\mathcal{GF}_{n_1 + n_2}^q$. -/
def directSumTwo {n₁ n₂ q : ℕ} (f₁ : GenBoolFun n₁ q) (f₂ : GenBoolFun n₂ q) :
    GenBoolFun (n₁ + n₂) q :=
  fun x ↦ f₁ (fun i ↦ x (Fin.castAdd n₂ i)) + f₂ (fun j ↦ x (Fin.natAdd n₁ j))

/-- Definitional unfolding of `directSumTwo`. -/
lemma directSumTwo_def {n₁ n₂ q : ℕ} (f₁ : GenBoolFun n₁ q) (f₂ : GenBoolFun n₂ q)
    (x : Fin (n₁ + n₂) → ZMod 2) :
    directSumTwo f₁ f₂ x =
      f₁ (fun i ↦ x (Fin.castAdd n₂ i)) + f₂ (fun j ↦ x (Fin.natAdd n₁ j)) :=
  rfl

/-- Splitting equivalence $(\mathbb{F}_2^{n_1} \times \mathbb{F}_2^{n_2}) \simeq
\mathbb{F}_2^{n_1 + n_2}$. -/
def splitAddEquiv (n₁ n₂ : ℕ) :
    ((Fin n₁ → ZMod 2) × (Fin n₂ → ZMod 2)) ≃ (Fin (n₁ + n₂) → ZMod 2) where
  toFun p := Fin.addCases p.1 p.2
  invFun x := (fun i ↦ x (Fin.castAdd n₂ i), fun j ↦ x (Fin.natAdd n₁ j))
  left_inv p := by
    ext i
    · dsimp only; exact Fin.addCases_left i
    · dsimp only; exact Fin.addCases_right i
  right_inv x := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · dsimp only; exact Fin.addCases_left i
    · dsimp only; exact Fin.addCases_right j

/-- Binary Walsh character factors across `Fin (n₁ + n₂)`. -/
lemma walshChar_splitAdd {n₁ n₂ : ℕ} (x y : Fin (n₁ + n₂) → ZMod 2) :
    walshChar x y =
      walshChar (fun i ↦ x (Fin.castAdd n₂ i)) (fun i ↦ y (Fin.castAdd n₂ i)) *
        walshChar (fun j ↦ x (Fin.natAdd n₁ j)) (fun j ↦ y (Fin.natAdd n₁ j)) := by
  rw [walshChar_def, walshChar_def, walshChar_def, ← neg_one_pow_zmod2_add]
  congr 2
  exact Fin.sum_univ_add (fun k ↦ x k * y k)

/-- Multiplicativity of the generalized Walsh–Hadamard transform on a binary direct sum. -/
theorem genWalshHadamard_directSumTwo {n₁ n₂ q : ℕ} [NeZero q]
    (f₁ : GenBoolFun n₁ q) (f₂ : GenBoolFun n₂ q) (y : Fin (n₁ + n₂) → ZMod 2) :
    genWalshHadamard (directSumTwo f₁ f₂) y =
      genWalshHadamard f₁ (fun i ↦ y (Fin.castAdd n₂ i)) *
        genWalshHadamard f₂ (fun j ↦ y (Fin.natAdd n₁ j)) := by
  rw [genWalshHadamard_def, genWalshHadamard_def, genWalshHadamard_def]
  rw [← Equiv.sum_comp (splitAddEquiv n₁ n₂)
    (fun x ↦ signFun (directSumTwo f₁ f₂) x * walshChar x y)]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  change signFun (directSumTwo f₁ f₂) (Fin.addCases x₁ x₂) *
    walshChar (Fin.addCases x₁ x₂) y = _
  rw [signFun_def, directSumTwo_def, walshChar_splitAdd]
  have h1 : (fun i ↦ Fin.addCases x₁ x₂ (Fin.castAdd n₂ i)) = x₁ :=
    funext fun i ↦ Fin.addCases_left i
  have h2 : (fun j ↦ Fin.addCases x₁ x₂ (Fin.natAdd n₁ j)) = x₂ :=
    funext fun j ↦ Fin.addCases_right j
  rw [h1, h2, omega_pow_zmod_add, signFun_def, signFun_def]
  ring

/-- Multiplicativity of `normHadamard` on a binary direct sum. -/
theorem normHadamard_directSumTwo {n₁ n₂ q : ℕ} [NeZero q]
    (f₁ : GenBoolFun n₁ q) (f₂ : GenBoolFun n₂ q) (y : Fin (n₁ + n₂) → ZMod 2) :
    normHadamard (signFun (directSumTwo f₁ f₂)) y =
      normHadamard (signFun f₁) (fun i ↦ y (Fin.castAdd n₂ i)) *
        normHadamard (signFun f₂) (fun j ↦ y (Fin.natAdd n₁ j)) := by
  rw [normHadamard_signFun, normHadamard_signFun, normHadamard_signFun,
    genWalshHadamard_directSumTwo]
  have hrpow : (2 : ℝ) ^ (-((n₁ + n₂ : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ (-(n₁ : ℝ) / 2) * (2 : ℝ) ^ (-(n₂ : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hc : (((2 : ℝ) ^ (-((n₁ + n₂ : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-(n₁ : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(n₂ : ℝ) / 2) : ℝ) : ℂ) := by
    exact_mod_cast hrpow
  rw [hc]
  ring

/-- General $r$-fold direct sum of generalized Boolean functions $f_k \in \mathcal{GF}_{n_k}^q$
($k : \mathrm{Fin}\,r$), represented on $\prod_{k : \mathrm{Fin}\,r} (\mathrm{Fin}\,(n_k) \to
\mathbb{Z}_2)$ (canonically equivalent to $\mathbb{F}_2^{\sum_k n_k}$). -/
def directSumList {q : ℕ} :
    (ns : List ℕ) → ((i : Fin ns.length) → GenBoolFun (ns.get i) q) → GenBoolFun ns.sum q
  | [], _ => fun _ ↦ 0
  | n₁ :: ns, fs =>
    directSumTwo (fs ⟨0, by simp⟩) (directSumList ns (fun i ↦ fs i.succ))

/-- Definitional base case of `directSumList`. -/
@[simp, grind =]
lemma directSumList_nil {q : ℕ} (fs : (i : Fin ([] : List ℕ).length) → GenBoolFun ([].get i) q) :
    directSumList [] fs = fun _ ↦ 0 :=
  rfl

/-- Definitional recursive step of `directSumList`. -/
@[simp, grind =]
lemma directSumList_cons {q : ℕ} (n₁ : ℕ) (ns : List ℕ)
    (fs : (i : Fin (n₁ :: ns).length) → GenBoolFun ((n₁ :: ns).get i) q) :
    directSumList (n₁ :: ns) fs =
      directSumTwo (fs ⟨0, by simp⟩) (directSumList ns (fun i ↦ fs i.succ)) :=
  rfl

/-- Auxiliary induction for Section 3.1 Proposition: for any list of dimensions `ns`, functions
`fs`, and binary parities `cs : Fin ns.length → ZMod 2` such that each `fs k` has dual
`fs k + (q/2) * cs k`, the direct sum `directSumList ns fs` has dual
`directSumList ns fs + (q/2) * (∑ k, cs k)`. -/
theorem isDualGbent_directSumList {q : ℕ} [NeZero q] (heven : Even q) :
    ∀ (ns : List ℕ) (fs : (i : Fin ns.length) → GenBoolFun (ns.get i) q)
      (cs : Fin ns.length → ZMod 2),
      (∀ i : Fin ns.length,
        IsDualGbent (fs i) (fun y ↦ fs i y + ((q / 2 : ℕ) : ZMod q) * ((cs i).val : ZMod q))) →
      IsDualGbent (directSumList ns fs)
        (fun y ↦ directSumList ns fs y +
          ((q / 2 : ℕ) : ZMod q) * ((∑ i : Fin ns.length, cs i).val : ZMod q))
  | [], fs, cs, _ => by
    rw [isDualGbent_iff_normHadamard]
    funext y
    have hy0 : (∑ i : Fin ([] : List ℕ).length, cs i) = 0 := by simp
    rw [hy0]
    simp only [directSumList_nil, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
    rw [normHadamard_def, signFun_def]
    simp only [List.sum_nil, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      Complex.ofReal_one, one_mul, signFun_def, ZMod.val_zero, pow_zero]
    rw [Finset.sum_eq_single (0 : Fin 0 → ZMod 2)]
    · exact walshChar_zero_left _
    · intro x _ hx
      exact (hx (Subsingleton.elim x 0)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | n₁ :: ns, fs, cs, hdual => by
    have h0 := hdual ⟨0, by simp⟩
    have htail := isDualGbent_directSumList heven ns (fun i ↦ fs i.succ) (fun i ↦ cs i.succ)
      (fun i ↦ hdual i.succ)
    rw [isDualGbent_iff_normHadamard] at h0 htail ⊢
    funext y
    have h1 := normHadamard_directSumTwo (fs ⟨0, by simp⟩)
      (directSumList ns (fun i ↦ fs i.succ)) y
    change normHadamard (signFun (directSumTwo (fs ⟨0, by simp⟩)
      (directSumList ns (fun i ↦ fs i.succ)))) y =
      signFun (fun y ↦ directSumTwo (fs ⟨0, by simp⟩) (directSumList ns (fun i ↦ fs i.succ)) y +
        ((q / 2 : ℕ) : ZMod q) * ((∑ i : Fin (n₁ :: ns).length, cs i).val : ZMod q)) y
    rw [h1, h0, htail]
    have hds : omega q ^ (directSumTwo (fs ⟨0, by simp⟩)
        (directSumList ns (fun i ↦ fs i.succ)) y).val =
        omega q ^ (fs ⟨0, by simp⟩ (fun i ↦ y (Fin.castAdd ns.sum i))).val *
          omega q ^ (directSumList ns (fun i ↦ fs i.succ)
            (fun j ↦ y (Fin.natAdd ((n₁ :: ns).get ⟨0, by simp⟩) j))).val :=
      omega_pow_zmod_add _ _
    simp only [signFun_def, omega_pow_zmod_add, omega_pow_half_mul_zmod2 heven]
    rw [hds]
    have hsum : (∑ i : Fin (n₁ :: ns).length, cs i) =
        cs ⟨0, by simp⟩ + ∑ i : Fin ns.length, cs i.succ :=
      Fin.sum_univ_succ cs
    rw [hsum, neg_one_pow_zmod2_add]
    ac_rfl

/-- **Section 3.1 Proposition**: Let $n = n_1 + \cdots + n_r$, and let
$f_k \in \mathcal{GF}_{n_k}^q$ ($k = 1, \dots, r$) be regular gbent functions satisfying
$\widetilde{f}_k = f_k + c_k (q / 2)$ with $c_k \in \mathbb{F}_2$. If there is an even number of
nonzero coefficients $c_k$, then their direct sum is a self-dual gbent function in $n$ variables.
(Note: the proof does not even require the individual $n_k$ to be even.) -/
theorem isSelfDualGbent_directSum {q : ℕ} [NeZero q] (heven : Even q)
    (ns : List ℕ) (fs : (i : Fin ns.length) → GenBoolFun (ns.get i) q)
    (cs : Fin ns.length → ZMod 2)
    (hdual : ∀ i : Fin ns.length,
      IsDualGbent (fs i) (fun y ↦ fs i y + ((q / 2 : ℕ) : ZMod q) * ((cs i).val : ZMod q)))
    (hcs : Even (Finset.univ.filter (fun i : Fin ns.length ↦ cs i ≠ 0)).card) :
    IsSelfDualGbent (directSumList ns fs) := by
  have h := isDualGbent_directSumList heven ns fs cs hdual
  have hsum_zero : (∑ i : Fin ns.length, cs i) = 0 := by
    have hcast : (∑ i : Fin ns.length, cs i) =
        ((Finset.univ.filter (fun i : Fin ns.length ↦ cs i ≠ 0)).card : ZMod 2) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod2_eq_zero_or_one (cs i) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcast, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp hcs
  simpa [isSelfDualGbent_def, hsum_zero] using h

/-! ### Subsection 3.2: Generalized Maiorana–McFarland Class -/

/-- Equivalence splitting $\mathbb{F}_2^{2k} = \mathbb{F}_2^{k + k}$ into pairs
$(x, y) \in \mathbb{F}_2^k \times \mathbb{F}_2^k$. -/
def splitHalfEquiv (k : ℕ) :
    ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ≃ (Fin (k + k) → ZMod 2) :=
  splitAddEquiv k k

/-- Left half projection of $z \in \mathbb{F}_2^{k + k}$. -/
def fstHalf {k : ℕ} (z : Fin (k + k) → ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ z (Fin.castAdd k i)

/-- Definitional unfolding of `fstHalf`. -/
lemma fstHalf_def {k : ℕ} (z : Fin (k + k) → ZMod 2) (i : Fin k) :
    fstHalf z i = z (Fin.castAdd k i) :=
  rfl

/-- Right half projection of $z \in \mathbb{F}_2^{k + k}$. -/
def sndHalf {k : ℕ} (z : Fin (k + k) → ZMod 2) : Fin k → ZMod 2 :=
  fun j ↦ z (Fin.natAdd k j)

/-- Definitional unfolding of `sndHalf`. -/
lemma sndHalf_def {k : ℕ} (z : Fin (k + k) → ZMod 2) (j : Fin k) :
    sndHalf z j = z (Fin.natAdd k j) :=
  rfl

/-- Left half of `splitHalfEquiv k (x, y)` is `x`. -/
@[simp, grind =]
lemma fstHalf_splitHalfEquiv {k : ℕ} (x y : Fin k → ZMod 2) :
    fstHalf (splitHalfEquiv k (x, y)) = x := by
  funext i
  change Fin.addCases x y (Fin.castAdd k i) = x i
  exact Fin.addCases_left i

/-- Right half of `splitHalfEquiv k (x, y)` is `y`. -/
@[simp, grind =]
lemma sndHalf_splitHalfEquiv {k : ℕ} (x y : Fin k → ZMod 2) :
    sndHalf (splitHalfEquiv k (x, y)) = y := by
  funext j
  change Fin.addCases x y (Fin.natAdd k j) = y j
  exact Fin.addCases_right j

/-- A generalized Maiorana–McFarland function in $2k$ variables over $\mathbb{Z}_q$:
$f(x, y) = \frac{q}{2}\langle x, \pi(y) \rangle + g(y)$, where $\pi$ is a permutation of
$\mathbb{F}_2^k$ and $g \in \mathcal{GF}_k^q$. -/
def genMMFun {k q : ℕ} (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q) :
    GenBoolFun (k + k) q :=
  fun z ↦ ((q / 2 : ℕ) : ZMod q) * (((fstHalf z) ⬝ᵥ π (sndHalf z)).val : ZMod q) + g (sndHalf z)

/-- Definitional unfolding of `genMMFun`. -/
lemma genMMFun_def {k q : ℕ} (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q)
    (z : Fin (k + k) → ZMod 2) :
    genMMFun π g z =
      ((q / 2 : ℕ) : ZMod q) * (((fstHalf z) ⬝ᵥ π (sndHalf z)).val : ZMod q) + g (sndHalf z) :=
  rfl

/-- Evaluation of `genMMFun` on a split pair `(x, y)`. -/
@[simp, grind =]
lemma genMMFun_split {k q : ℕ} (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q)
    (x y : Fin k → ZMod 2) :
    genMMFun π g (splitHalfEquiv k (x, y)) =
      ((q / 2 : ℕ) : ZMod q) * ((x ⬝ᵥ π y).val : ZMod q) + g y := by
  rw [genMMFun_def, fstHalf_splitHalfEquiv, sndHalf_splitHalfEquiv]

/-- The dual of a generalized Maiorana–McFarland function:
$\widetilde{f}(x, y) = \frac{q}{2}\langle \pi^{-1}(x), y \rangle + g(\pi^{-1}(x))$. -/
def genMMDualFun {k q : ℕ} (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q) :
    GenBoolFun (k + k) q :=
  fun z ↦
    ((q / 2 : ℕ) : ZMod q) * (((π.symm (fstHalf z)) ⬝ᵥ sndHalf z).val : ZMod q) +
      g (π.symm (fstHalf z))

/-- Evaluation of `genMMDualFun` on a split pair `(x, y)`. -/
@[simp, grind =]
lemma genMMDualFun_split {k q : ℕ} (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q)
    (x y : Fin k → ZMod 2) :
    genMMDualFun π g (splitHalfEquiv k (x, y)) =
      ((q / 2 : ℕ) : ZMod q) * ((π.symm x ⬝ᵥ y).val : ZMod q) + g (π.symm x) := by
  simp only [genMMDualFun, fstHalf_splitHalfEquiv, sndHalf_splitHalfEquiv]

/-- Every generalized Maiorana–McFarland function (for even $q > 0$) is regular gbent with dual
`genMMDualFun π g`. -/
theorem isDualGbent_genMMFun {k q : ℕ} [NeZero q] (heven : Even q)
    (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q) :
    IsDualGbent (genMMFun π g) (genMMDualFun π g) := by
  intro w
  rw [genWalshHadamard_def]
  rw [← Equiv.sum_comp (splitHalfEquiv k) (fun z ↦ signFun (genMMFun π g) z * walshChar z w)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  set u := fstHalf w
  set v := sndHalf w
  have hinner : ∀ y : Fin k → ZMod 2,
      (∑ x : Fin k → ZMod 2,
          signFun (genMMFun π g) (splitHalfEquiv k (x, y)) *
            walshChar (splitHalfEquiv k (x, y)) w) =
        signFun g y * walshChar y v * if π y = u then (2 : ℂ) ^ k else 0 := by
    intro y
    have hterm : ∀ x : Fin k → ZMod 2,
        signFun (genMMFun π g) (splitHalfEquiv k (x, y)) *
          walshChar (splitHalfEquiv k (x, y)) w =
        signFun g y * walshChar y v * (walshChar x (π y) * walshChar x u) := by
      intro x
      rw [signFun_def, genMMFun_split, omega_pow_zmod_add, omega_pow_half_mul_dotProduct heven,
        walshChar_splitAdd]
      change walshChar x (π y) * omega q ^ (g y).val *
        (walshChar (fstHalf (splitHalfEquiv k (x, y))) u *
          walshChar (sndHalf (splitHalfEquiv k (x, y))) v) = _
      rw [fstHalf_splitHalfEquiv, sndHalf_splitHalfEquiv, signFun_def]
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_walshChar_mul]
  simp_rw [hinner]
  have huniq :
      (∑ y : Fin k → ZMod 2, signFun g y * walshChar y v * if π y = u then (2 : ℂ) ^ k else 0) =
        signFun g (π.symm u) * walshChar (π.symm u) v * (2 : ℂ) ^ k := by
    rw [Finset.sum_eq_single (π.symm u)]
    · simp
    · intro y _ hy
      have hne : π y ≠ u := fun h ↦ hy (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [huniq]
  have hrpow : (((2 : ℝ) ^ (((k + k : ℕ) : ℝ) / 2) : ℝ) : ℂ) = (2 : ℂ) ^ k := by
    have hreal : (2 : ℝ) ^ (((k + k : ℕ) : ℝ) / 2) = (2 : ℝ) ^ k := by
      have hexp : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    exact_mod_cast hreal
  rw [hrpow]
  have hdual_val : signFun (genMMDualFun π g) w =
      signFun g (π.symm u) * walshChar (π.symm u) v := by
    rw [signFun_def, genMMDualFun, omega_pow_zmod_add, omega_pow_half_mul_dotProduct heven,
      signFun_def]
    ring
  rw [hdual_val]
  ring

/-- Helper: injectivity of multiplication by $(q / 2 : \mathbb{Z}_q)$ on `ZMod 2` when $q \ge 2$
is even. -/
private lemma half_zmod_mul_inj {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    {a b : ZMod 2}
    (h : ((q / 2 : ℕ) : ZMod q) * (a.val : ZMod q) =
      ((q / 2 : ℕ) : ZMod q) * (b.val : ZMod q)) : a = b := by
  have hne := half_zmod_ne_zero hq2 heven
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, ZMod.val_one, Nat.cast_one, mul_one] at h
    exact (hne h.symm).elim
  · simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, ZMod.val_one, Nat.cast_one, mul_one] at h
    exact (hne h).elim
  · rfl

/-- Helper: for even $q \ge 2$, `half_zmod` commutes with addition in `ZMod 2`. -/
private lemma half_zmod_mul_add {q : ℕ} (heven : Even q) (a b : ZMod 2) :
    ((q / 2 : ℕ) : ZMod q) * ((a + b).val : ZMod q) =
      ((q / 2 : ℕ) : ZMod q) * (a.val : ZMod q) + ((q / 2 : ℕ) : ZMod q) * (b.val : ZMod q) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      half_zmod_add_self heven]

/-- Unified characterization of (anti-)self-duality of a generalized Maiorana–McFarland function
with parity parameter $c \in \mathbb{F}_2$ ($c = 0$ for self-dual, $c = 1$ for anti-self-dual). -/
theorem isDualGbent_genMMFun_shift_iff {k q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q) (c : ZMod 2) :
    IsDualGbent (genMMFun π g)
        (fun z ↦ genMMFun π g z + ((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q)) ↔
      ∃ (L : Matrix (Fin k) (Fin k) (ZMod 2)) (_ : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2))
        (b : Fin k → ZMod 2) (_ : b ⬝ᵥ b = c) (d : ZMod q),
        (∀ y : Fin k → ZMod 2, π y = L.mulVec (y + b)) ∧
        (∀ y : Fin k → ZMod 2, g y = ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ y).val : ZMod q) + d) := by
  constructor
  · intro hdual
    have heq_fun : genMMDualFun π g =
        fun z ↦ genMMFun π g z + ((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q) :=
      (isDualGbent_genMMFun heven π g).unique hdual
    have hxy : ∀ x y : Fin k → ZMod 2,
        ((q / 2 : ℕ) : ZMod q) * ((x ⬝ᵥ π y).val : ZMod q) + g y +
          ((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q) =
        ((q / 2 : ℕ) : ZMod q) * ((π.symm x ⬝ᵥ y).val : ZMod q) + g (π.symm x) := by
      intro x y
      have h := congrFun heq_fun (splitHalfEquiv k (x, y))
      rw [genMMDualFun_split, genMMFun_split] at h
      exact h.symm
    set b : Fin k → ZMod 2 := π.symm 0
    set d : ZMod q := g b - ((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q)
    have hg : ∀ y : Fin k → ZMod 2,
        g y = ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ y).val : ZMod q) + d := by
      intro y
      have h0 := hxy 0 y
      simp only [zero_dotProduct, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add] at h0
      dsimp only [b, d]
      linear_combination h0
    have hbin : ∀ x y : Fin k → ZMod 2,
        x ⬝ᵥ π y + b ⬝ᵥ y + c = π.symm x ⬝ᵥ y + b ⬝ᵥ π.symm x := by
      intro x y
      have h := hxy x y
      rw [hg y, hg (π.symm x)] at h
      have hcancel :
          ((q / 2 : ℕ) : ZMod q) * ((x ⬝ᵥ π y + b ⬝ᵥ y + c).val : ZMod q) =
            ((q / 2 : ℕ) : ZMod q) * ((π.symm x ⬝ᵥ y + b ⬝ᵥ π.symm x).val : ZMod q) := by
        rw [half_zmod_mul_add heven, half_zmod_mul_add heven, half_zmod_mul_add heven]
        linear_combination h
      exact half_zmod_mul_inj hq2 heven hcancel
    have hy0 : ∀ x : Fin k → ZMod 2, x ⬝ᵥ π 0 + c = b ⬝ᵥ π.symm x := by
      intro x
      have h := hbin x 0
      simpa only [dotProduct_zero, add_zero, zero_add] using h
    have hbb : b ⬝ᵥ b = c := by
      have h := hy0 0
      simpa only [zero_dotProduct, zero_add] using h.symm
    have hbilin : ∀ x y : Fin k → ZMod 2,
        x ⬝ᵥ (π y + π 0) = (π.symm x + b) ⬝ᵥ y := by
      intro x y
      have h := hbin x y
      have h0 := hy0 x
      rw [dotProduct_add, add_dotProduct]
      have hsum : (x ⬝ᵥ π y + b ⬝ᵥ y + c) + (x ⬝ᵥ π 0 + c) =
          (π.symm x ⬝ᵥ y + b ⬝ᵥ π.symm x) + b ⬝ᵥ π.symm x := by
        rw [h, h0]
      have h2z : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
      have hL : (x ⬝ᵥ π y + b ⬝ᵥ y + c) + (x ⬝ᵥ π 0 + c) =
          x ⬝ᵥ π y + x ⬝ᵥ π 0 + b ⬝ᵥ y := by
        calc
          (x ⬝ᵥ π y + b ⬝ᵥ y + c) + (x ⬝ᵥ π 0 + c)
            = x ⬝ᵥ π y + x ⬝ᵥ π 0 + b ⬝ᵥ y + (c + c) := by ring
          _ = x ⬝ᵥ π y + x ⬝ᵥ π 0 + b ⬝ᵥ y := by rw [h2z, add_zero]
      have hR : (π.symm x ⬝ᵥ y + b ⬝ᵥ π.symm x) + b ⬝ᵥ π.symm x = π.symm x ⬝ᵥ y := by
        rw [add_assoc, h2z, add_zero]
      rw [hL, hR] at hsum
      have hadd : (x ⬝ᵥ π y + x ⬝ᵥ π 0 + b ⬝ᵥ y) + b ⬝ᵥ y = π.symm x ⬝ᵥ y + b ⬝ᵥ y :=
        congrArg (· + b ⬝ᵥ y) hsum
      rw [add_assoc, h2z, add_zero] at hadd
      exact hadd
    let Lfn : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun y ↦ π y + π 0
    have hLfn_add : ∀ y₁ y₂, Lfn (y₁ + y₂) = Lfn y₁ + Lfn y₂ := by
      intro y₁ y₂
      funext i
      have hdot : (Pi.single i (1 : ZMod 2)) ⬝ᵥ Lfn (y₁ + y₂) =
          (Pi.single i (1 : ZMod 2)) ⬝ᵥ (Lfn y₁ + Lfn y₂) := by
        rw [hbilin, dotProduct_add, ← hbilin, ← hbilin, ← dotProduct_add]
      simpa only [single_dotProduct, one_mul, Pi.add_apply] using hdot
    let L : Matrix (Fin k) (Fin k) (ZMod 2) :=
      Matrix.of fun i j ↦ Lfn (Pi.single j 1) i
    have hL_mulVec : ∀ y : Fin k → ZMod 2, L.mulVec y = Lfn y := by
      intro y
      have hy_decomp : y = ∑ j : Fin k, y j • Pi.single j (1 : ZMod 2) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      have hLfn_sum : ∀ (s : Finset (Fin k)) (f : Fin k → Fin k → ZMod 2),
          Lfn (∑ j ∈ s, f j) = ∑ j ∈ s, Lfn (f j) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, Lfn, add_self_zmod2_vec]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, hLfn_add, ih, Finset.sum_insert ha]
      have hLfn_smul : ∀ (a : ZMod 2) (v : Fin k → ZMod 2), Lfn (a • v) = a • Lfn v := by
        intro a v
        rcases zmod2_eq_zero_or_one a with rfl | rfl
        · simp [Lfn, add_self_zmod2_vec]
        · simp
      conv_rhs => rw [hy_decomp]
      rw [hLfn_sum]
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, hLfn_smul, Pi.smul_apply,
        smul_eq_mul, L, Matrix.of_apply, mul_comm]
    have hπ : ∀ y : Fin k → ZMod 2, π y = L.mulVec (y + b) := by
      intro y
      rw [hL_mulVec]
      have hLb : Lfn b = π 0 := by
        change π (π.symm 0) + π 0 = π 0
        rw [Equiv.apply_symm_apply, zero_add]
      rw [hLfn_add, hLb]
      symm
      change π y + π 0 + π 0 = π y
      rw [add_assoc, add_self_zmod2_vec, add_zero]
    have hLT_eq : ∀ x : Fin k → ZMod 2, Lᵀ.mulVec x = π.symm x + b := by
      intro x
      funext j
      have hdot : (Lᵀ.mulVec x) ⬝ᵥ Pi.single j (1 : ZMod 2) =
          (π.symm x + b) ⬝ᵥ Pi.single j (1 : ZMod 2) := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hL_mulVec, hbilin]
      simpa only [dotProduct_single, mul_one] using hdot
    have hL_orth : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2) := by
      rw [Matrix.mem_orthogonalGroup_iff]
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hLT_eq]
      have h1 := hπ (π.symm (Pi.single j (1 : ZMod 2)))
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    exact ⟨L, hL_orth, b, hbb, d, hπ, hg⟩
  · rintro ⟨L, hL, b, hbb, d, hπ, hg⟩
    have heq_fun : genMMDualFun π g =
        fun z ↦ genMMFun π g z + ((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q) := by
      funext z
      have hz : z = splitHalfEquiv k (fstHalf z, sndHalf z) :=
        ((splitHalfEquiv k).right_inv z).symm
      rw [hz, genMMDualFun_split, genMMFun_split]
      set x := fstHalf z
      set y := sndHalf z
      have hπ_symm : π.symm x = Lᵀ.mulVec x + b := by
        apply π.injective
        rw [Equiv.apply_symm_apply, hπ, add_assoc, add_self_zmod2_vec, add_zero,
          orth_mulVec_transpose hL]
      rw [hπ, hπ_symm, hg, hg]
      have hdot1 : x ⬝ᵥ L.mulVec (y + b) = Lᵀ.mulVec x ⬝ᵥ y + Lᵀ.mulVec x ⬝ᵥ b := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_add]
      have hdot2 : (Lᵀ.mulVec x + b) ⬝ᵥ y = Lᵀ.mulVec x ⬝ᵥ y + b ⬝ᵥ y := add_dotProduct _ _ _
      have hdot3 : b ⬝ᵥ (Lᵀ.mulVec x + b) = Lᵀ.mulVec x ⬝ᵥ b + c := by
        rw [dotProduct_add, dotProduct_comm b (Lᵀ.mulVec x), hbb]
      rw [hdot1, hdot2, hdot3, half_zmod_mul_add heven, half_zmod_mul_add heven,
        half_zmod_mul_add heven]
      ring
    rw [← heq_fun]
    exact isDualGbent_genMMFun heven π g

/-- **Theorem `` (self-dual case)**: A generalized
Maiorana–McFarland bent function $f(x, y) = \frac{q}{2}\langle x, \pi(y) \rangle + g(y)$
(for even $q \ge 2$) is self-dual gbent if and only if there exist $L \in \mathcal{O}_k$,
$b \in \mathbb{F}_2^k$ of even Hamming weight, and $d \in \mathbb{Z}_q$ such that
$\pi(y) = L(y + b)$ and $g(y) = \frac{q}{2}\langle b, y \rangle + d$ for all
$y \in \mathbb{F}_2^k$. -/
theorem isSelfDualGbent_genMMFun_iff {k q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q) :
    IsSelfDualGbent (genMMFun π g) ↔
      ∃ (L : Matrix (Fin k) (Fin k) (ZMod 2)) (_ : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2))
        (b : Fin k → ZMod 2) (_ : Even (hammingNorm b)) (d : ZMod q),
        (∀ y : Fin k → ZMod 2, π y = L.mulVec (y + b)) ∧
        (∀ y : Fin k → ZMod 2, g y = ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ y).val : ZMod q) + d) := by
  have h := isDualGbent_genMMFun_shift_iff hq2 heven π g 0
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero,
    dotProduct_self_eq_zero_iff_even] at h
  exact h

/-- **Theorem `` (anti-self-dual case)**: A generalized
Maiorana–McFarland bent function $f(x, y) = \frac{q}{2}\langle x, \pi(y) \rangle + g(y)$
(for even $q \ge 2$) is anti-self-dual gbent if and only if there exist $L \in \mathcal{O}_k$,
$b \in \mathbb{F}_2^k$ of odd Hamming weight, and $d \in \mathbb{Z}_q$ such that
$\pi(y) = L(y + b)$ and $g(y) = \frac{q}{2}\langle b, y \rangle + d$ for all
$y \in \mathbb{F}_2^k$. -/
theorem isAntiSelfDualGbent_genMMFun_iff {k q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    (π : Equiv.Perm (Fin k → ZMod 2)) (g : GenBoolFun k q) :
    IsAntiSelfDualGbent (genMMFun π g) ↔
      ∃ (L : Matrix (Fin k) (Fin k) (ZMod 2)) (_ : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2))
        (b : Fin k → ZMod 2) (_ : Odd (hammingNorm b)) (d : ZMod q),
        (∀ y : Fin k → ZMod 2, π y = L.mulVec (y + b)) ∧
        (∀ y : Fin k → ZMod 2, g y = ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ y).val : ZMod q) + d) := by
  have h := isDualGbent_genMMFun_shift_iff hq2 heven π g 1
  simp only [ZMod.val_one, Nat.cast_one, mul_one,
    dotProduct_self_eq_one_iff_odd] at h
  exact h

/-- The parametrized generalized Maiorana–McFarland function
$f_{L, b, d}(x, y) = \frac{q}{2}\langle x, L(y + b) \rangle +
\frac{q}{2}\langle b, y \rangle + d$. -/
def genMMParamFun {k q : ℕ} (L : Matrix (Fin k) (Fin k) (ZMod 2))
    (b : Fin k → ZMod 2) (d : ZMod q) : GenBoolFun (k + k) q :=
  fun z ↦
    ((q / 2 : ℕ) : ZMod q) * (((fstHalf z) ⬝ᵥ L.mulVec (sndHalf z + b)).val : ZMod q) +
      ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ sndHalf z).val : ZMod q) + d

/-- Definitional unfolding of `genMMParamFun`. -/
lemma genMMParamFun_def {k q : ℕ} (L : Matrix (Fin k) (Fin k) (ZMod 2))
    (b : Fin k → ZMod 2) (d : ZMod q) (z : Fin (k + k) → ZMod 2) :
    genMMParamFun L b d z =
      ((q / 2 : ℕ) : ZMod q) * (((fstHalf z) ⬝ᵥ L.mulVec (sndHalf z + b)).val : ZMod q) +
        ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ sndHalf z).val : ZMod q) + d :=
  rfl

/-- Evaluation of `genMMParamFun` on a split pair `(x, y)`. -/
@[simp, grind =]
lemma genMMParamFun_split {k q : ℕ} (L : Matrix (Fin k) (Fin k) (ZMod 2))
    (b : Fin k → ZMod 2) (d : ZMod q) (x y : Fin k → ZMod 2) :
    genMMParamFun L b d (splitHalfEquiv k (x, y)) =
      ((q / 2 : ℕ) : ZMod q) * ((x ⬝ᵥ L.mulVec (y + b)).val : ZMod q) +
        ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ y).val : ZMod q) + d := by
  simp only [genMMParamFun, fstHalf_splitHalfEquiv, sndHalf_splitHalfEquiv]

/-- The set $\mathrm{SB}_{\mathcal{GM}^q}^+(2k)$ of self-dual generalized Maiorana–McFarland
bent functions in $2k$ variables over $\mathbb{Z}_q$. -/
def selfDualMMSet (k q : ℕ) : Set (GenBoolFun (k + k) q) :=
  {f | (∃ π g, f = genMMFun π g) ∧ IsSelfDualGbent f}

/-- The set $\mathrm{SB}_{\mathcal{GM}^q}^-(2k)$ of anti-self-dual generalized Maiorana–McFarland
bent functions in $2k$ variables over $\mathbb{Z}_q$. -/
def antiSelfDualMMSet (k q : ℕ) : Set (GenBoolFun (k + k) q) :=
  {f | (∃ π g, f = genMMFun π g) ∧ IsAntiSelfDualGbent f}

/-- Membership characterization for `selfDualMMSet`. -/
lemma mem_selfDualMMSet_iff {k q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    {f : GenBoolFun (k + k) q} :
    f ∈ selfDualMMSet k q ↔
      ∃ (L : Matrix (Fin k) (Fin k) (ZMod 2)) (_ : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2))
        (b : Fin k → ZMod 2) (_ : Even (hammingNorm b)) (d : ZMod q),
        f = genMMParamFun L b d := by
  constructor
  · rintro ⟨⟨π, g, rfl⟩, hf⟩
    rcases (isSelfDualGbent_genMMFun_iff hq2 heven π g).mp hf with
      ⟨L, hL, b, hb, d, hπ, hg⟩
    refine ⟨L, hL, b, hb, d, ?_⟩
    funext z
    rw [genMMFun_def, hπ, hg, genMMParamFun, add_assoc]
  · rintro ⟨L, hL, b, hb, d, rfl⟩
    let π := orthAffineEquiv hL b
    let g : GenBoolFun k q := fun y ↦ ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ y).val : ZMod q) + d
    have hfg : genMMParamFun L b d = genMMFun π g := by
      funext z
      simp only [genMMParamFun, genMMFun_def, π, orthAffineEquiv_apply, g, add_assoc]
    rw [hfg]
    refine ⟨⟨π, g, rfl⟩, (isSelfDualGbent_genMMFun_iff hq2 heven π g).mpr ?_⟩
    exact ⟨L, hL, b, hb, d, fun y ↦ rfl, fun y ↦ rfl⟩

/-- Membership characterization for `antiSelfDualMMSet`. -/
lemma mem_antiSelfDualMMSet_iff {k q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    {f : GenBoolFun (k + k) q} :
    f ∈ antiSelfDualMMSet k q ↔
      ∃ (L : Matrix (Fin k) (Fin k) (ZMod 2)) (_ : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2))
        (b : Fin k → ZMod 2) (_ : Odd (hammingNorm b)) (d : ZMod q),
        f = genMMParamFun L b d := by
  constructor
  · rintro ⟨⟨π, g, rfl⟩, hf⟩
    rcases (isAntiSelfDualGbent_genMMFun_iff hq2 heven π g).mp hf with
      ⟨L, hL, b, hb, d, hπ, hg⟩
    refine ⟨L, hL, b, hb, d, ?_⟩
    funext z
    rw [genMMFun_def, hπ, hg, genMMParamFun, add_assoc]
  · rintro ⟨L, hL, b, hb, d, rfl⟩
    let π := orthAffineEquiv hL b
    let g : GenBoolFun k q := fun y ↦ ((q / 2 : ℕ) : ZMod q) * ((b ⬝ᵥ y).val : ZMod q) + d
    have hfg : genMMParamFun L b d = genMMFun π g := by
      funext z
      simp only [genMMParamFun, genMMFun_def, π, orthAffineEquiv_apply, g, add_assoc]
    rw [hfg]
    refine ⟨⟨π, g, rfl⟩, (isAntiSelfDualGbent_genMMFun_iff hq2 heven π g).mpr ?_⟩
    exact ⟨L, hL, b, hb, d, fun y ↦ rfl, fun y ↦ rfl⟩

/-- Injectivity of the parametrization $(L, b, d) \mapsto f_{L, b, d}$ for even $q \ge 2$:
distinct triples $(L, b, d)$ give distinct generalized Boolean functions. -/
theorem genMMParamFun_injective {k q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    {L₁ L₂ : Matrix (Fin k) (Fin k) (ZMod 2)} {b₁ b₂ : Fin k → ZMod 2} {d₁ d₂ : ZMod q}
    (h : genMMParamFun L₁ b₁ d₁ = genMMParamFun L₂ b₂ d₂) :
    L₁ = L₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  have hd : d₁ = d₂ := by
    have h0 := congrFun h (splitHalfEquiv k (0, 0))
    simpa only [genMMParamFun_split, zero_dotProduct, dotProduct_zero, ZMod.val_zero,
      Nat.cast_zero, mul_zero, zero_add] using h0
  subst hd
  have hb : b₁ = b₂ := by
    funext j
    have hy := congrFun h (splitHalfEquiv k (0, Pi.single j 1))
    simp only [genMMParamFun_split, zero_dotProduct, ZMod.val_zero, Nat.cast_zero, mul_zero,
      zero_add] at hy
    have hdot := half_zmod_mul_inj hq2 heven (add_right_cancel hy)
    simpa only [dotProduct_single, mul_one] using hdot
  subst hb
  have hL : L₁ = L₂ := by
    ext i j
    have hxy := congrFun h (splitHalfEquiv k (Pi.single i 1, Pi.single j 1))
    have hx0 := congrFun h (splitHalfEquiv k (Pi.single i 1, 0))
    simp only [genMMParamFun_split, zero_add, dotProduct_zero, ZMod.val_zero, Nat.cast_zero,
      mul_zero, add_zero] at hx0
    simp only [genMMParamFun_split] at hxy
    have hdot1 : (Pi.single i (1 : ZMod 2)) ⬝ᵥ L₁.mulVec (Pi.single j 1 + b₁) =
        (Pi.single i (1 : ZMod 2)) ⬝ᵥ L₂.mulVec (Pi.single j 1 + b₁) :=
      half_zmod_mul_inj hq2 heven (add_right_cancel (add_right_cancel hxy))
    have hdot0 : (Pi.single i (1 : ZMod 2)) ⬝ᵥ L₁.mulVec b₁ =
        (Pi.single i (1 : ZMod 2)) ⬝ᵥ L₂.mulVec b₁ :=
      half_zmod_mul_inj hq2 heven (add_right_cancel hx0)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add, hdot0] at hdot1
    have hdot' := add_right_cancel hdot1
    simpa only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply] using hdot'
  exact ⟨hL, rfl, rfl⟩

/-- Number of vectors in $\mathbb{F}_2^k$ of even Hamming weight is $2^{k - 1}$ for $k \ge 1$. -/
private lemma card_even_hammingNorm {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {b : Fin k → ZMod 2 // Even (hammingNorm b)} = 2 ^ (k - 1) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let e : Fin k → ZMod 2 := Pi.single i₀ 1
  have he_odd : Odd (hammingNorm e) := by
    rw [← dotProduct_self_eq_one_iff_odd, dotProduct, Finset.sum_eq_single i₀]
    · simp [e]
    · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hflip : ∀ b : Fin k → ZMod 2, Even (hammingNorm (b + e)) ↔ Odd (hammingNorm b) := by
    intro b
    rw [← dotProduct_self_eq_zero_iff_even, ← dotProduct_self_eq_one_iff_odd,
      add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm e b]
    have h2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
    have hee : e ⬝ᵥ e = 1 := (dotProduct_self_eq_one_iff_odd e).mpr he_odd
    have hsimp : b ⬝ᵥ b + b ⬝ᵥ e + (b ⬝ᵥ e + e ⬝ᵥ e) = b ⬝ᵥ b + 1 := by
      calc
        b ⬝ᵥ b + b ⬝ᵥ e + (b ⬝ᵥ e + e ⬝ᵥ e)
          = b ⬝ᵥ b + (b ⬝ᵥ e + b ⬝ᵥ e) + e ⬝ᵥ e := by ring
        _ = b ⬝ᵥ b + 1 := by rw [h2, add_zero, hee]
    rw [hsimp]
    rcases zmod2_eq_zero_or_one (b ⬝ᵥ b) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  let equivEvenOdd :
      {b : Fin k → ZMod 2 // Even (hammingNorm b)} ≃
        {b : Fin k → ZMod 2 // Odd (hammingNorm b)} :=
    { toFun := fun b ↦ ⟨b.1 + e, by
        rw [← Nat.not_even_iff_odd, hflip, Nat.not_odd_iff_even]
        exact b.2⟩
      invFun := fun b ↦ ⟨b.1 + e, (hflip b.1).mpr b.2⟩
      left_inv := fun b ↦ Subtype.ext (by
        dsimp only
        rw [add_assoc, add_self_zmod2_vec, add_zero])
      right_inv := fun b ↦ Subtype.ext (by
        dsimp only
        rw [add_assoc, add_self_zmod2_vec, add_zero]) }
  have hsum :
      Nat.card {b : Fin k → ZMod 2 // Even (hammingNorm b)} +
        Nat.card {b : Fin k → ZMod 2 // Odd (hammingNorm b)} = 2 ^ k := by
    have hsplit : (Fin k → ZMod 2) ≃
        {b : Fin k → ZMod 2 // Even (hammingNorm b)} ⊕
          {b : Fin k → ZMod 2 // Odd (hammingNorm b)} :=
      { toFun := fun b ↦
          if h : Even (hammingNorm b) then Sum.inl ⟨b, h⟩
          else Sum.inr ⟨b, Nat.not_even_iff_odd.mp h⟩
        invFun := fun s ↦ match s with | Sum.inl b => b.1 | Sum.inr b => b.1
        left_inv := fun b ↦ by by_cases h : Even (hammingNorm b) <;> simp [h]
        right_inv := fun s ↦ by
          rcases s with ⟨b, hb⟩ | ⟨b, hb⟩
          · simp [hb]
          · simp [Nat.not_even_iff_odd.mpr hb] }
    have hcard_total : Nat.card (Fin k → ZMod 2) = 2 ^ k := by
      simp [Nat.card_eq_fintype_card]
    rw [← hcard_total, Nat.card_congr hsplit, Nat.card_sum]
  have heq_cards :
      Nat.card {b : Fin k → ZMod 2 // Even (hammingNorm b)} =
        Nat.card {b : Fin k → ZMod 2 // Odd (hammingNorm b)} :=
    Nat.card_congr equivEvenOdd
  rw [← heq_cards] at hsum
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Number of vectors in $\mathbb{F}_2^k$ of odd Hamming weight is $2^{k - 1}$ for $k \ge 1$. -/
private lemma card_odd_hammingNorm {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {b : Fin k → ZMod 2 // Odd (hammingNorm b)} = 2 ^ (k - 1) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let e : Fin k → ZMod 2 := Pi.single i₀ 1
  have he_odd : Odd (hammingNorm e) := by
    rw [← dotProduct_self_eq_one_iff_odd, dotProduct, Finset.sum_eq_single i₀]
    · simp [e]
    · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hflip : ∀ b : Fin k → ZMod 2, Even (hammingNorm (b + e)) ↔ Odd (hammingNorm b) := by
    intro b
    rw [← dotProduct_self_eq_zero_iff_even, ← dotProduct_self_eq_one_iff_odd,
      add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm e b]
    have h2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
    have hee : e ⬝ᵥ e = 1 := (dotProduct_self_eq_one_iff_odd e).mpr he_odd
    have hsimp : b ⬝ᵥ b + b ⬝ᵥ e + (b ⬝ᵥ e + e ⬝ᵥ e) = b ⬝ᵥ b + 1 := by
      calc
        b ⬝ᵥ b + b ⬝ᵥ e + (b ⬝ᵥ e + e ⬝ᵥ e)
          = b ⬝ᵥ b + (b ⬝ᵥ e + b ⬝ᵥ e) + e ⬝ᵥ e := by ring
        _ = b ⬝ᵥ b + 1 := by rw [h2, add_zero, hee]
    rw [hsimp]
    rcases zmod2_eq_zero_or_one (b ⬝ᵥ b) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  let equivOddEven :
      {b : Fin k → ZMod 2 // Odd (hammingNorm b)} ≃
        {b : Fin k → ZMod 2 // Even (hammingNorm b)} :=
    { toFun := fun b ↦ ⟨b.1 + e, (hflip b.1).mpr b.2⟩
      invFun := fun b ↦ ⟨b.1 + e, by
        rw [← Nat.not_even_iff_odd, hflip, Nat.not_odd_iff_even]
        exact b.2⟩
      left_inv := fun b ↦ Subtype.ext (by
        dsimp only
        rw [add_assoc, add_self_zmod2_vec, add_zero])
      right_inv := fun b ↦ Subtype.ext (by
        dsimp only
        rw [add_assoc, add_self_zmod2_vec, add_zero]) }
  rw [Nat.card_congr equivOddEven, card_even_hammingNorm hk]

/-- **Section 3.2 Corollary (self-dual case)**: for $k \ge 1$ and even $q \ge 2$,
$|\mathrm{SB}_{\mathcal{GM}^q}^+(2k)| = q \cdot 2^{k - 1} \cdot |\mathcal{O}_k|$. -/
theorem card_selfDualMMSet {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq2 : 2 ≤ q) (heven : Even q) :
    Nat.card (selfDualMMSet k q) =
      q * 2 ^ (k - 1) * Nat.card (Matrix.orthogonalGroup (Fin k) (ZMod 2)) := by
  let param :
      (Matrix.orthogonalGroup (Fin k) (ZMod 2) ×
        {b : Fin k → ZMod 2 // Even (hammingNorm b)} × ZMod q) →
        selfDualMMSet k q :=
    fun ⟨L, b, d⟩ ↦ ⟨genMMParamFun L.1 b.1 d,
      (mem_selfDualMMSet_iff hq2 heven).mpr ⟨L.1, L.2, b.1, b.2, d, rfl⟩⟩
  have hbij : Function.Bijective param := by
    constructor
    · rintro ⟨L₁, b₁, d₁⟩ ⟨L₂, b₂, d₂⟩ h
      have hfun : genMMParamFun L₁.1 b₁.1 d₁ = genMMParamFun L₂.1 b₂.1 d₂ :=
        congrArg Subtype.val h
      rcases genMMParamFun_injective hq2 heven hfun with ⟨hL, hb, hd⟩
      exact Prod.ext (Subtype.ext hL) (Prod.ext (Subtype.ext hb) hd)
    · rintro ⟨f, hf⟩
      rcases (mem_selfDualMMSet_iff hq2 heven).mp hf with ⟨L, hL, b, hb, d, rfl⟩
      exact ⟨⟨⟨L, hL⟩, ⟨b, hb⟩, d⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective param hbij), Nat.card_prod, Nat.card_prod,
    card_even_hammingNorm hk, Nat.card_zmod]
  ring

/-- **Section 3.2 Corollary (anti-self-dual case)**: for $k \ge 1$ and even $q \ge 2$,
$|\mathrm{SB}_{\mathcal{GM}^q}^-(2k)| = q \cdot 2^{k - 1} \cdot |\mathcal{O}_k|$. -/
theorem card_antiSelfDualMMSet {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq2 : 2 ≤ q) (heven : Even q) :
    Nat.card (antiSelfDualMMSet k q) =
      q * 2 ^ (k - 1) * Nat.card (Matrix.orthogonalGroup (Fin k) (ZMod 2)) := by
  let param :
      (Matrix.orthogonalGroup (Fin k) (ZMod 2) ×
        {b : Fin k → ZMod 2 // Odd (hammingNorm b)} × ZMod q) →
        antiSelfDualMMSet k q :=
    fun ⟨L, b, d⟩ ↦ ⟨genMMParamFun L.1 b.1 d,
      (mem_antiSelfDualMMSet_iff hq2 heven).mpr ⟨L.1, L.2, b.1, b.2, d, rfl⟩⟩
  have hbij : Function.Bijective param := by
    constructor
    · rintro ⟨L₁, b₁, d₁⟩ ⟨L₂, b₂, d₂⟩ h
      have hfun : genMMParamFun L₁.1 b₁.1 d₁ = genMMParamFun L₂.1 b₂.1 d₂ :=
        congrArg Subtype.val h
      rcases genMMParamFun_injective hq2 heven hfun with ⟨hL, hb, hd⟩
      exact Prod.ext (Subtype.ext hL) (Prod.ext (Subtype.ext hb) hd)
    · rintro ⟨f, hf⟩
      rcases (mem_antiSelfDualMMSet_iff hq2 heven).mp hf with ⟨L, hL, b, hb, d, rfl⟩
      exact ⟨⟨⟨L, hL⟩, ⟨b, hb⟩, d⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective param hbij), Nat.card_prod, Nat.card_prod,
    card_odd_hammingNorm hk, Nat.card_zmod]
  ring

/-! ### Subsection 3.4: Four-Block Concatenation and Iterative Construction -/

/-- Splitting equivalence $(\mathbb{F}_2 \times \mathbb{F}_2) \times \mathbb{F}_2^n \simeq
\mathbb{F}_2^{2 + n}$ putting the two leading selector bits first. -/
def splitTwoEquiv (n : ℕ) :
    ((ZMod 2 × ZMod 2) × (Fin n → ZMod 2)) ≃ (Fin (2 + n) → ZMod 2) where
  toFun p := Fin.addCases (fun i : Fin 2 ↦ if i = 0 then p.1.1 else p.1.2) p.2
  invFun z := ((z ⟨0, by omega⟩, z ⟨1, by omega⟩), fun j ↦ z (Fin.natAdd 2 j))
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, x⟩
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun j ↦ ?_)
    · change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.castAdd n 0) = a
      rw [Fin.addCases_left]; simp
    · change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.castAdd n 1) = b
      rw [Fin.addCases_left]; simp
    · change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.natAdd 2 j) = x j
      exact Fin.addCases_right j
  right_inv z := by
    funext k
    change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then z ⟨0, by omega⟩ else z ⟨1, by omega⟩)
      (fun j ↦ z (Fin.natAdd 2 j)) k = z k
    by_cases hk : k.val < 2
    · have hk' : k = Fin.castAdd n ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk', Fin.addCases_left]
      by_cases h0 : k.val = 0
      · have hzero : (⟨k.val, hk⟩ : Fin 2) = 0 := Fin.ext h0
        simp only [hzero, ↓reduceIte]
        rfl
      · have h1 : k.val = 1 := by omega
        have hone : (⟨k.val, hk⟩ : Fin 2) ≠ 0 := by
          intro h; exact h0 (congrArg Fin.val h)
        simp only [hone, ↓reduceIte]
        exact congrArg z (Fin.ext h1.symm)
    · have hk' : k = Fin.natAdd 2 ⟨k.val - 2, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk', Fin.addCases_right]

/-- Concatenation of four complex-valued functions $(F_{00}, F_{01}, F_{10}, F_{11})$ on
$\mathbb{F}_2^n$ into a function on $\mathbb{F}_2^{2 + n}$ indexed by the first two coordinates
$(z_0, z_1) \in \mathbb{F}_2^2$. -/
def concatFourVec {n : ℕ} (F00 F01 F10 F11 : (Fin n → ZMod 2) → ℂ) :
    (Fin (2 + n) → ZMod 2) → ℂ :=
  fun z ↦
    let x : Fin n → ZMod 2 := fun j ↦ z (Fin.natAdd 2 j)
    if z ⟨0, by omega⟩ = 0 then
      if z ⟨1, by omega⟩ = 0 then F00 x else F01 x
    else
      if z ⟨1, by omega⟩ = 0 then F10 x else F11 x

/-- Definitional unfolding of `concatFourVec`. -/
lemma concatFourVec_def {n : ℕ} (F00 F01 F10 F11 : (Fin n → ZMod 2) → ℂ)
    (z : Fin (2 + n) → ZMod 2) :
    concatFourVec F00 F01 F10 F11 z =
      if z ⟨0, by omega⟩ = 0 then
        if z ⟨1, by omega⟩ = 0 then F00 (fun j ↦ z (Fin.natAdd 2 j))
        else F01 (fun j ↦ z (Fin.natAdd 2 j))
      else
        if z ⟨1, by omega⟩ = 0 then F10 (fun j ↦ z (Fin.natAdd 2 j))
        else F11 (fun j ↦ z (Fin.natAdd 2 j)) :=
  rfl

/-- Concatenation of four generalized Boolean functions $(f_0, f_1, f_2, f_3)$ on $\mathbb{F}_2^n$
into a generalized Boolean function on $\mathbb{F}_2^{2 + n}$. -/
def concatFour {n q : ℕ} (f0 f1 f2 f3 : GenBoolFun n q) : GenBoolFun (2 + n) q :=
  fun z ↦
    let x : Fin n → ZMod 2 := fun j ↦ z (Fin.natAdd 2 j)
    if z ⟨0, by omega⟩ = 0 then
      if z ⟨1, by omega⟩ = 0 then f0 x else f1 x
    else
      if z ⟨1, by omega⟩ = 0 then f2 x else f3 x

/-- Definitional unfolding of `concatFour`. -/
lemma concatFour_def {n q : ℕ} (f0 f1 f2 f3 : GenBoolFun n q) (z : Fin (2 + n) → ZMod 2) :
    concatFour f0 f1 f2 f3 z =
      if z ⟨0, by omega⟩ = 0 then
        if z ⟨1, by omega⟩ = 0 then f0 (fun j ↦ z (Fin.natAdd 2 j))
        else f1 (fun j ↦ z (Fin.natAdd 2 j))
      else
        if z ⟨1, by omega⟩ = 0 then f2 (fun j ↦ z (Fin.natAdd 2 j))
        else f3 (fun j ↦ z (Fin.natAdd 2 j)) :=
  rfl

/-- Sign function of `concatFour` is `concatFourVec` of the four sign functions. -/
lemma signFun_concatFour {n q : ℕ} (f0 f1 f2 f3 : GenBoolFun n q) :
    signFun (concatFour f0 f1 f2 f3) =
      concatFourVec (signFun f0) (signFun f1) (signFun f2) (signFun f3) := by
  funext z
  simp only [signFun_def, concatFour, concatFourVec]
  split_ifs <;> rfl

/-- Evaluation of `concatFourVec` on a split input `((a, b), x)`. -/
lemma concatFourVec_split {n : ℕ} (F00 F01 F10 F11 : (Fin n → ZMod 2) → ℂ)
    (a b : ZMod 2) (x : Fin n → ZMod 2) :
    concatFourVec F00 F01 F10 F11 (splitTwoEquiv n ((a, b), x)) =
      if a = 0 then (if b = 0 then F00 x else F01 x)
      else (if b = 0 then F10 x else F11 x) := by
  have h0 : splitTwoEquiv n ((a, b), x) ⟨0, by omega⟩ = a := by
    change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.castAdd n 0) = a
    rw [Fin.addCases_left]; simp
  have h1 : splitTwoEquiv n ((a, b), x) ⟨1, by omega⟩ = b := by
    change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.castAdd n 1) = b
    rw [Fin.addCases_left]; simp
  have hx : (fun j ↦ splitTwoEquiv n ((a, b), x) (Fin.natAdd 2 j)) = x := by
    funext j
    change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.natAdd 2 j) = x j
    exact Fin.addCases_right j
  simp only [concatFourVec, h0, h1, hx]

/-- Block Hadamard identity $\mathcal{H}_{n+2} = \frac{1}{2} H_2 \otimes \mathcal{H}_n$ on four
concatenated blocks $(F_{00}, F_{01}, F_{10}, F_{11})$. -/
theorem normHadamard_concatFourVec {n : ℕ} (F00 F01 F10 F11 : (Fin n → ZMod 2) → ℂ) :
    normHadamard (concatFourVec F00 F01 F10 F11) =
      concatFourVec
        (fun y ↦ (1 / 2 : ℂ) * (normHadamard F00 y + normHadamard F01 y +
          normHadamard F10 y + normHadamard F11 y))
        (fun y ↦ (1 / 2 : ℂ) * (normHadamard F00 y - normHadamard F01 y +
          normHadamard F10 y - normHadamard F11 y))
        (fun y ↦ (1 / 2 : ℂ) * (normHadamard F00 y + normHadamard F01 y -
          normHadamard F10 y - normHadamard F11 y))
        (fun y ↦ (1 / 2 : ℂ) * (normHadamard F00 y - normHadamard F01 y -
          normHadamard F10 y + normHadamard F11 y)) := by
  funext w
  set u := w ⟨0, by omega⟩
  set v := w ⟨1, by omega⟩
  set y : Fin n → ZMod 2 := fun j ↦ w (Fin.natAdd 2 j)
  have hw : w = splitTwoEquiv n ((u, v), y) := ((splitTwoEquiv n).right_inv w).symm
  rw [hw, concatFourVec_split, normHadamard_def]
  rw [← Equiv.sum_comp (splitTwoEquiv n)
    (fun z ↦ concatFourVec F00 F01 F10 F11 z * walshChar z (splitTwoEquiv n ((u, v), y)))]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hchar : ∀ (a b : ZMod 2) (x : Fin n → ZMod 2),
      walshChar (splitTwoEquiv n ((a, b), x)) (splitTwoEquiv n ((u, v), y)) =
        (-1 : ℂ) ^ (a * u).val * (-1 : ℂ) ^ (b * v).val * walshChar x y := by
    intro a b x
    rw [walshChar_splitAdd]
    have hleft :
        walshChar (fun i : Fin 2 ↦ splitTwoEquiv n ((a, b), x) (Fin.castAdd n i))
          (fun i : Fin 2 ↦ splitTwoEquiv n ((u, v), y) (Fin.castAdd n i)) =
          (-1 : ℂ) ^ (a * u).val * (-1 : ℂ) ^ (b * v).val := by
      rw [walshChar_def, dotProduct, Fin.sum_univ_two, neg_one_pow_zmod2_add]
      have h0a : splitTwoEquiv n ((a, b), x) (Fin.castAdd n 0) = a := by
        change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.castAdd n 0) = a
        rw [Fin.addCases_left]; simp
      have h1b : splitTwoEquiv n ((a, b), x) (Fin.castAdd n 1) = b := by
        change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.castAdd n 1) = b
        rw [Fin.addCases_left]; simp
      have h0u : splitTwoEquiv n ((u, v), y) (Fin.castAdd n 0) = u := by
        change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then u else v) y (Fin.castAdd n 0) = u
        rw [Fin.addCases_left]; simp
      have h1v : splitTwoEquiv n ((u, v), y) (Fin.castAdd n 1) = v := by
        change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then u else v) y (Fin.castAdd n 1) = v
        rw [Fin.addCases_left]; simp
      rw [h0a, h1b, h0u, h1v]
    have hright :
        walshChar (fun j ↦ splitTwoEquiv n ((a, b), x) (Fin.natAdd 2 j))
          (fun j ↦ splitTwoEquiv n ((u, v), y) (Fin.natAdd 2 j)) = walshChar x y := by
      have hx : (fun j ↦ splitTwoEquiv n ((a, b), x) (Fin.natAdd 2 j)) = x := by
        funext j
        change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then a else b) x (Fin.natAdd 2 j) = x j
        exact Fin.addCases_right j
      have hy' : (fun j ↦ splitTwoEquiv n ((u, v), y) (Fin.natAdd 2 j)) = y := by
        funext j
        change Fin.addCases (fun i : Fin 2 ↦ if i = 0 then u else v) y (Fin.natAdd 2 j) = y j
        exact Fin.addCases_right j
      rw [hx, hy']
    rw [hleft, hright]
  have hsum2 : ∀ (g : ZMod 2 → ℂ), (∑ a : ZMod 2, g a) = g 0 + g 1 := by
    intro g
    exact Fin.sum_univ_two g
  simp_rw [hsum2, concatFourVec_split, hchar]
  have hpull : ∀ (c : ℂ) (F : (Fin n → ZMod 2) → ℂ),
      (∑ x : Fin n → ZMod 2, F x * (c * walshChar x y)) =
        c * ∑ x : Fin n → ZMod 2, F x * walshChar x y := by
    intro c F
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hscale : (((2 : ℝ) ^ (-((2 + n : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
    have hreal : (2 : ℝ) ^ (-((2 + n : ℕ) : ℝ) / 2) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
      have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hc := congrArg ((↑) : ℝ → ℂ) hreal
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using hc
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [↓reduceIte, h01, zero_mul, one_mul, ZMod.val_zero, pow_zero, one_mul, hpull,
    normHadamard_def, hscale]
  rcases zmod2_eq_zero_or_one u with hu | hu <;>
    rcases zmod2_eq_zero_or_one v with hv | hv <;>
    simp only [hu, hv, ↓reduceIte, h01, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] <;>
    ring

/-- **Proposition `` Part 1**: If $f \in \mathcal{GF}_n^q$ (for even
$q > 0$) is a regular gbent function with dual $\widetilde{f}$, then the concatenated function
$(f, \widetilde{f}, \widetilde{f}, f + q/2)$ — whose sign vector is
$(F, \widetilde{F}, \widetilde{F}, -F)$ — is a self-dual gbent function in $n + 2$ variables. -/
theorem isSelfDualGbent_iterative_one {n q : ℕ} [NeZero q] (heven : Even q)
    {f fDual : GenBoolFun n q} (hdual : IsDualGbent f fDual) :
    IsSelfDualGbent (concatFour f fDual fDual (fun x ↦ f x + ((q / 2 : ℕ) : ZMod q))) := by
  rw [isSelfDualGbent_iff_normHadamard, signFun_concatFour, normHadamard_concatFourVec]
  have hneg : signFun (fun x ↦ f x + ((q / 2 : ℕ) : ZMod q)) = -signFun f := by
    funext x
    exact omega_pow_add_half heven (f x)
  rw [hneg]
  have h1 : normHadamard (signFun f) = signFun fDual :=
    isDualGbent_iff_normHadamard.mp hdual
  have h2 : normHadamard (signFun fDual) = signFun f := by
    rw [← h1, normHadamard_involutive]
  have h3 : normHadamard (-signFun f) = -signFun fDual := by
    have : -signFun f = (-1 : ℂ) • signFun f := by funext x; simp
    rw [this, normHadamard_smul, h1]
    funext x; simp
  rw [h1, h2, h3]
  congr 1 <;> (funext y; simp only [Pi.neg_apply]; ring)

/-- **Proposition `` Part 2 (self-dual sign calculation)**: If
$f \in \mathcal{GF}_n^q$ is self-dual gbent and $g \in \mathcal{GF}_n^q$ is anti-self-dual gbent
(for even $q > 0$), then the concatenated function $(f, g, g + q/2, f)$ — whose sign vector is
$(F, G, -G, F)$ — is a self-dual gbent function in $n + 2$ variables
($\mathcal{H}_{n+2}(F, G, -G, F) = (F, G, -G, F)$). -/
theorem isSelfDualGbent_iterative_two {n q : ℕ} [NeZero q] (heven : Even q)
    {f g : GenBoolFun n q} (hf : IsSelfDualGbent f) (hg : IsAntiSelfDualGbent g) :
    IsSelfDualGbent (concatFour f g (fun x ↦ g x + ((q / 2 : ℕ) : ZMod q)) f) := by
  rw [isSelfDualGbent_iff_normHadamard, signFun_concatFour, normHadamard_concatFourVec]
  have hneg : signFun (fun x ↦ g x + ((q / 2 : ℕ) : ZMod q)) = -signFun g := by
    funext x
    exact omega_pow_add_half heven (g x)
  rw [hneg]
  have h1 : normHadamard (signFun f) = signFun f :=
    isSelfDualGbent_iff_normHadamard.mp hf
  have h2 : normHadamard (signFun g) = -signFun g :=
    (isAntiSelfDualGbent_iff_normHadamard heven).mp hg
  have h3 : normHadamard (-signFun g) = signFun g := by
    have : -signFun g = (-1 : ℂ) • signFun g := by
      funext x; rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    rw [this, normHadamard_smul, h2]
    funext x; rw [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_one_mul, neg_neg]
  rw [h1, h2, h3]
  congr 1 <;> (funext y; simp only [Pi.neg_apply]; ring)

/-- **Proposition `` Part 2 (gbent form)**: Under the hypotheses of
Part 2, the concatenated function $(f, g, g + q/2, f)$ with sign vector $(F, G, -G, F)$ is a gbent
function in $n + 2$ variables. -/
theorem isGbent_iterative_two {n q : ℕ} [NeZero q] (heven : Even q)
    {f g : GenBoolFun n q} (hf : IsSelfDualGbent f) (hg : IsAntiSelfDualGbent g) :
    IsGbent (concatFour f g (fun x ↦ g x + ((q / 2 : ℕ) : ZMod q)) f) :=
  (isSelfDualGbent_iterative_two heven hf hg).isGbent

end Papers.arxiv_2107_13538
