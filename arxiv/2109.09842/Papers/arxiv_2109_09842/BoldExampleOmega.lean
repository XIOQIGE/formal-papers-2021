module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Muranov, Anna Szczepkowska, Vladimir
   Vershinin, "Path homology of directed hypergraphs", arXiv:2109.09842,
   https://arxiv.org/abs/2109.09842. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2109_09842.BoldExample

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Explicit $\Omega_n$ Bases, Boundary Matrix, and Ranks for Example 3.9

This module completes the chain-level calculation of Example 3.9 (``, lines 586–662)
of `arXiv:2109.09842v1` under standard Lean axioms:

1. Explicit bases `example39Omega1Basis` ($8$ elements), `example39Omega2Basis` ($9$ elements), and
   `example39OmegaSucc3Basis m` ($8$ elements for all $m \ge 0$, covering $\Omega_3, \Omega_4$);
2. Exact equality of $\Omega_2(\mathfrak{B}(\mathrm{example34G}); R)$ and
   $\Omega_{m + 3}(\mathfrak{B}(\mathrm{example34G}); R)$ with the free `R`-submodules spanned by
   those bases over any commutative ring `R`;
3. Explicit $9 \times 8$ matrix `example39BoundaryMatrix2` of $\partial : \Omega_2 \to \Omega_1$;
4. Exact image and kernel dimensions of $\partial : \Omega_{n + 1} \to \Omega_n$ over $\mathbb{R}$
   for $0 \le n \le 3$: `(3, 5)`, `(5, 4)`, `(4, 4)`, and `(4, 4)`.

## Main declarations

- `Papers.arxiv_2109_09842.example39Omega1Basis`,
  `Papers.arxiv_2109_09842.example39Omega2Basis`,
  `Papers.arxiv_2109_09842.omegaSubmodule_bold_example34G_two_eq`,
  `Papers.arxiv_2109_09842.finrank_omega_bold_example34G_two`
- `Papers.arxiv_2109_09842.example39BoundaryMatrix2`,
  `Papers.arxiv_2109_09842.regBoundary_example39Omega2Basis_apply`
- `Papers.arxiv_2109_09842.example39OmegaSucc3Basis`,
  `Papers.arxiv_2109_09842.omegaSubmodule_bold_example34G_add_three_eq`,
  `Papers.arxiv_2109_09842.finrank_omega_bold_example34G_add_three`
- `Papers.arxiv_2109_09842.finrank_range_and_ker_omegaBoundary_bold_example34G_zero`,
  `Papers.arxiv_2109_09842.finrank_range_and_ker_omegaBoundary_bold_example34G_one`,
  `Papers.arxiv_2109_09842.finrank_range_and_ker_omegaBoundary_bold_example34G_two`,
  `Papers.arxiv_2109_09842.finrank_range_and_ker_omegaBoundary_bold_example34G_three`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Section 3.2, lines 586–662):
  - ``: `example39Omega1Basis`, `example39Omega2Basis`,
    `omegaSubmodule_bold_example34G_two_eq`, `example39BoundaryMatrix2`,
    `regBoundary_example39Omega2Basis_apply`, `example39OmegaSucc3Basis`,
    `omegaSubmodule_bold_example34G_add_three_eq`,
    `finrank_range_and_ker_omegaBoundary_bold_example34G_zero` through
    `finrank_range_and_ker_omegaBoundary_bold_example34G_three`.
-/

public section

open Set

namespace Papers.arxiv_2109_09842

/-! ## 1. Basis of $\Omega_2$ and $9 \times 8$ Boundary Matrix (``) -/

section OmegaTwoAndMatrix

/-- Ordered $8$-element basis of $\Omega_1(\mathfrak{B}(\mathrm{example34G}); R)$:
$e_{12}, e_{13}, e_{23}, e_{24}, e_{32}, e_{34}, e_{43}, e_{41}$. -/
def example39Omega1Basis : Fin 8 → RegPath (Fin 4) 1
  | 0 => ⟨![0, 1], by intro k; fin_cases k; decide⟩
  | 1 => ⟨![0, 2], by intro k; fin_cases k; decide⟩
  | 2 => ⟨![1, 2], by intro k; fin_cases k; decide⟩
  | 3 => ⟨![1, 3], by intro k; fin_cases k; decide⟩
  | 4 => ⟨![2, 1], by intro k; fin_cases k; decide⟩
  | 5 => ⟨![2, 3], by intro k; fin_cases k; decide⟩
  | 6 => ⟨![3, 2], by intro k; fin_cases k; decide⟩
  | 7 => ⟨![3, 0], by intro k; fin_cases k; decide⟩

/-- Ordered $9$-element basis of $\Omega_2(\mathfrak{B}(\mathrm{example34G}); R)$:
$e_{123}, e_{132}, e_{232}, e_{234}, e_{243}, e_{323}, e_{343}, e_{434}, e_{413}$. -/
def example39Omega2Basis : Fin 9 → RegPath (Fin 4) 2
  | 0 => ⟨![0, 1, 2], by intro k; fin_cases k <;> decide⟩
  | 1 => ⟨![0, 2, 1], by intro k; fin_cases k <;> decide⟩
  | 2 => ⟨![1, 2, 1], by intro k; fin_cases k <;> decide⟩
  | 3 => ⟨![1, 2, 3], by intro k; fin_cases k <;> decide⟩
  | 4 => ⟨![1, 3, 2], by intro k; fin_cases k <;> decide⟩
  | 5 => ⟨![2, 1, 2], by intro k; fin_cases k <;> decide⟩
  | 6 => ⟨![2, 3, 2], by intro k; fin_cases k <;> decide⟩
  | 7 => ⟨![3, 2, 3], by intro k; fin_cases k <;> decide⟩
  | 8 => ⟨![3, 0, 2], by intro k; fin_cases k <;> decide⟩

/-- `example39Omega2Basis` is injective. -/
theorem example39Omega2Basis_injective : Function.Injective example39Omega2Basis := by
  intro i j h
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 := congrFun (congrArg Subtype.val h) 1
  have h2 := congrFun (congrArg Subtype.val h) 2
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [example39Omega2Basis] at h0 h1 h2)

private lemma regBoundary_apply_unique {R : Type*} [CommRing R] {V : Type*} {n : ℕ}
    (x : RegChain R V (n + 1)) (q : RegPath V (n + 1)) (r : Fin (n + 2))
    (f₀ : RegPath V n) (hf₀ : facePath r q.1 = f₀.1)
    (huniq : ∀ q' ∈ x.support, ∀ r' : Fin (n + 2), facePath r' q'.1 = f₀.1 → q' = q ∧ r' = r) :
    regBoundary R V n x f₀ = (-1 : R) ^ (r : ℕ) * x q := by
  classical
  change Finsupp.lapply (R := R) f₀.1 (allBoundary R V n (ofRegChain R V (n + 1) x)) = _
  conv_lhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum, ofRegChain_single, allBoundary_single,
    Finsupp.lapply_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hq : q ∈ x.support
  · rw [Finset.sum_eq_single q
      (fun q' hq' hne ↦ Finset.sum_eq_zero fun r' _ ↦ by
        rw [Finsupp.single_apply, ite_eq_right_iff]
        exact fun hf ↦ False.elim (hne (huniq q' hq' r' hf).1)) (fun hnot ↦ False.elim (hnot hq)),
      Finset.sum_eq_single r (fun r' _ hne ↦ by
        rw [Finsupp.single_apply, ite_eq_right_iff]
        exact fun hf ↦ False.elim (hne (huniq q hq r' hf).2))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ r)))]
    simp [hf₀]
  · rw [Finsupp.notMem_support_iff.mp hq, mul_zero]
    refine Finset.sum_eq_zero fun q' hq' ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right_iff]
    exact fun hf ↦ False.elim (hq ((huniq q' hq' r' hf).1 ▸ hq'))

private lemma example39_allowed_two_vec_cases (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c)
    (hp : isExample39RegBoldPred ![a, b, c]) :
    (∃ i : Fin 9, (example39Omega2Basis i).1 = ![a, b, c]) ∨
    ![a, b, c] = ![0, 1, 3] ∨ ![a, b, c] = ![1, 3, 0] ∨ ![a, b, c] = ![3, 0, 1] := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd hp (by decide)
    | (right; decide)
    | (left; first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
        | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
        | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩)

private lemma example39_allowed_two_cases {p : RegPath (Fin 4) 2}
    (hp : p.1 ∈ (boldPathComplex example34G).paths 2) :
    (∃ i : Fin 9, p = example39Omega2Basis i) ∨
    p.1 = ![0, 1, 3] ∨ p.1 = ![1, 3, 0] ∨ p.1 = ![3, 0, 1] := by
  have hp_eq : p.1 = ![p.1 0, p.1 1, p.1 2] := funext fun i ↦ by fin_cases i <;> rfl
  have hp' : isExample39RegBoldPred ![p.1 0, p.1 1, p.1 2] :=
    hp_eq ▸ (mem_boldPathComplex_example34G_succ_iff p).mp hp
  rcases example39_allowed_two_vec_cases (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) hp' with
    ⟨i, hi⟩ | h | h | h
  · exact Or.inl ⟨i, Subtype.ext (hp_eq.trans hi.symm)⟩
  · exact Or.inr (Or.inl (hp_eq.trans h))
  · exact Or.inr (Or.inr (Or.inl (hp_eq.trans h)))
  · exact Or.inr (Or.inr (Or.inr (hp_eq.trans h)))

private lemma facePath_two_eq_pair_iff (r : Fin 3) (q : Fin 3 → Fin 4) (u v : Fin 4)
    (h : facePath r q = ![u, v]) :
    (r = 0 ∧ q 1 = u ∧ q 2 = v) ∨
    (r = 1 ∧ q 0 = u ∧ q 2 = v) ∨
    (r = 2 ∧ q 0 = u ∧ q 1 = v) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases r
  · exact Or.inl ⟨rfl, h0, h1⟩
  · exact Or.inr (Or.inl ⟨rfl, h0, h1⟩)
  · exact Or.inr (Or.inr ⟨rfl, h0, h1⟩)

private lemma example39Omega2Basis_face_ne (idx : Fin 9) (r' : Fin 3) (u v : Fin 4)
    (huv : (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 3 ∧ v = 1)) :
    ¬ ((r' = 0 ∧ (example39Omega2Basis idx).1 1 = u ∧ (example39Omega2Basis idx).1 2 = v) ∨
       (r' = 1 ∧ (example39Omega2Basis idx).1 0 = u ∧ (example39Omega2Basis idx).1 2 = v) ∨
       (r' = 2 ∧ (example39Omega2Basis idx).1 0 = u ∧ (example39Omega2Basis idx).1 1 = v)) := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases idx <;> fin_cases r' <;> decide

private lemma example39Omega2Basis_mem_bold (i : Fin 9) :
    isExample39RegBoldPred (example39Omega2Basis i).1 := by
  fin_cases i <;> decide

private lemma example39Omega2Basis_face_adj (i : Fin 9) (q : Fin 3) :
    facePath q (example39Omega2Basis i).1 0 = facePath q (example39Omega2Basis i).1 1 ∨
      example39Digraph.Adj (facePath q (example39Omega2Basis i).1 0)
        (facePath q (example39Omega2Basis i).1 1) := by
  fin_cases i <;> fin_cases q <;> decide

/-- Over any commutative ring `R`, $\Omega_2(\mathfrak{B}(\mathrm{example34G}); R)$ is the free
submodule supported on the $9$-element basis `example39Omega2Basis`. -/
theorem omegaSubmodule_bold_example34G_two_eq (R : Type*) [CommRing R] :
    omegaSubmodule R (boldPathComplex example34G) 2 =
      Finsupp.supported R R (Set.range example39Omega2Basis) := by
  classical
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Finsupp.mem_supported]
    intro p hp
    rcases example39_allowed_two_cases
        ((mem_allowedRegSubmodule_iff R _ 2 x).mp hx.1 p hp) with
      ⟨i, rfl⟩ | h013 | h130 | h301
    · exact ⟨i, rfl⟩
    · exfalso
      let f₀ : RegPath (Fin 4) 1 := ⟨![0, 3], by intro k; fin_cases k; decide⟩
      have hf₀_not : f₀.1 ∉ (boldPathComplex example34G).paths 1 := by
        rw [mem_boldPathComplex_example34G_one_iff]
        change ¬ ((0 : Fin 4) = 3 ∨ example39Digraph.Adj 0 3)
        decide
      have hbd0 : regBoundary R (Fin 4) 1 x f₀ = 0 := by
        by_contra hnz
        exact hf₀_not ((mem_allowedRegSubmodule_iff R _ 1 _).mp hx.2 f₀
          (Finsupp.mem_support_iff.mpr hnz))
      have hval := regBoundary_apply_unique x p 1 f₀
        (by rw [h013]; funext i; fin_cases i <;> rfl)
        (fun q' hq' r' hf ↦ by
          have hf' := facePath_two_eq_pair_iff r' q'.1 0 3 hf
          have hq'_mem := (mem_allowedRegSubmodule_iff R _ 2 x).mp hx.1 q' hq'
          rcases example39_allowed_two_cases hq'_mem with ⟨idx, rfl⟩ | h1 | h2 | h3
          · exact absurd hf' (example39Omega2Basis_face_ne idx r' 0 3 (Or.inl ⟨rfl, rfl⟩))
          · rw [h1] at hf'
            refine ⟨Subtype.ext (h1.trans h013.symm), ?_⟩
            fin_cases r' <;> simp at hf' ⊢
          · exfalso; rw [h2] at hf'; fin_cases r' <;> simp at hf'
          · exfalso; rw [h3] at hf'; fin_cases r' <;> simp at hf')
      rw [hbd0, Fin.val_one, pow_one, neg_one_mul, eq_comm, neg_eq_zero] at hval
      exact Finsupp.mem_support_iff.mp hp hval
    · exfalso
      let f₀ : RegPath (Fin 4) 1 := ⟨![1, 0], by intro k; fin_cases k; decide⟩
      have hf₀_not : f₀.1 ∉ (boldPathComplex example34G).paths 1 := by
        rw [mem_boldPathComplex_example34G_one_iff]
        change ¬ ((1 : Fin 4) = 0 ∨ example39Digraph.Adj 1 0)
        decide
      have hbd0 : regBoundary R (Fin 4) 1 x f₀ = 0 := by
        by_contra hnz
        exact hf₀_not ((mem_allowedRegSubmodule_iff R _ 1 _).mp hx.2 f₀
          (Finsupp.mem_support_iff.mpr hnz))
      have hval := regBoundary_apply_unique x p 1 f₀
        (by rw [h130]; funext i; fin_cases i <;> rfl)
        (fun q' hq' r' hf ↦ by
          have hf' := facePath_two_eq_pair_iff r' q'.1 1 0 hf
          have hq'_mem := (mem_allowedRegSubmodule_iff R _ 2 x).mp hx.1 q' hq'
          rcases example39_allowed_two_cases hq'_mem with ⟨idx, rfl⟩ | h1 | h2 | h3
          · exact absurd hf' (example39Omega2Basis_face_ne idx r' 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exfalso; rw [h1] at hf'; fin_cases r' <;> simp at hf'
          · rw [h2] at hf'
            refine ⟨Subtype.ext (h2.trans h130.symm), ?_⟩
            fin_cases r' <;> simp at hf' ⊢
          · exfalso; rw [h3] at hf'; fin_cases r' <;> simp at hf')
      rw [hbd0, Fin.val_one, pow_one, neg_one_mul, eq_comm, neg_eq_zero] at hval
      exact Finsupp.mem_support_iff.mp hp hval
    · exfalso
      let f₀ : RegPath (Fin 4) 1 := ⟨![3, 1], by intro k; fin_cases k; decide⟩
      have hf₀_not : f₀.1 ∉ (boldPathComplex example34G).paths 1 := by
        rw [mem_boldPathComplex_example34G_one_iff]
        change ¬ ((3 : Fin 4) = 1 ∨ example39Digraph.Adj 3 1)
        decide
      have hbd0 : regBoundary R (Fin 4) 1 x f₀ = 0 := by
        by_contra hnz
        exact hf₀_not ((mem_allowedRegSubmodule_iff R _ 1 _).mp hx.2 f₀
          (Finsupp.mem_support_iff.mpr hnz))
      have hval := regBoundary_apply_unique x p 1 f₀
        (by rw [h301]; funext i; fin_cases i <;> rfl)
        (fun q' hq' r' hf ↦ by
          have hf' := facePath_two_eq_pair_iff r' q'.1 3 1 hf
          have hq'_mem := (mem_allowedRegSubmodule_iff R _ 2 x).mp hx.1 q' hq'
          rcases example39_allowed_two_cases hq'_mem with ⟨idx, rfl⟩ | h1 | h2 | h3
          · exact absurd hf'
              (example39Omega2Basis_face_ne idx r' 3 1 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exfalso; rw [h1] at hf'; fin_cases r' <;> simp at hf'
          · exfalso; rw [h2] at hf'; fin_cases r' <;> simp at hf'
          · rw [h3] at hf'
            refine ⟨Subtype.ext (h3.trans h301.symm), ?_⟩
            fin_cases r' <;> simp at hf' ⊢)
      rw [hbd0, Fin.val_one, pow_one, neg_one_mul, eq_comm, neg_eq_zero] at hval
      exact Finsupp.mem_support_iff.mp hp hval
  · intro x hx
    rw [Finsupp.mem_supported] at hx
    rw [← x.sum_single]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    obtain ⟨i, rfl⟩ := hx hp
    rw [← Finsupp.smul_single_one]
    refine Submodule.smul_mem _ (x (example39Omega2Basis i)) ?_
    refine ⟨single_mem_allowedRegSubmodule R _ ?_ 1, ?_⟩
    · rw [mem_boldPathComplex_example34G_succ_iff]
      exact example39Omega2Basis_mem_bold i
    · change regBoundary R (Fin 4) 1 (Finsupp.single (example39Omega2Basis i) 1) ∈
        allowedRegSubmodule R (boldPathComplex example34G) 1
      rw [mem_allowedRegSubmodule_iff]
      intro f hf
      rw [regBoundary_single, allBoundary_single_one, map_sum] at hf
      obtain ⟨q, _, hfq⟩ := Finsupp.mem_support_finsetSum f hf
      rw [map_smul, toRegChain_single] at hfq
      split_ifs at hfq with hreg
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hfq)),
          mem_boldPathComplex_example34G_one_iff]
        exact example39Omega2Basis_face_adj i q
      · simp at hfq

/-- Over any field `K`, $\dim_K \Omega_2(\mathfrak{B}(\mathrm{example34G}); K) = 9$. -/
theorem finrank_omega_bold_example34G_two (K : Type*) [Field K] :
    Module.finrank K (omegaSubmodule K (boldPathComplex example34G) 2) = 9 := by
  classical
  let s : Set (RegPath (Fin 4) 2) := Set.range example39Omega2Basis
  rw [omegaSubmodule_bold_example34G_two_eq K,
    (Finsupp.supportedEquivFinsupp (M := K) (R := K) s).finrank_eq,
    Module.finrank_finsupp_self,
    ← Fintype.card_congr (Equiv.ofInjective example39Omega2Basis example39Omega2Basis_injective),
    Fintype.card_fin]

/-- The $9 \times 8$ integer matrix of $\partial : \Omega_2 \to \Omega_1$ on
$\mathfrak{B}(\mathrm{example34G})$ in the bases `example39Omega2Basis` and `example39Omega1Basis`.
-/
def example39BoundaryMatrix2 : Matrix (Fin 9) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 1
    | 1, 0 => -1 | 1, 1 => 1 | 1, 4 => 1
    | 2, 2 => 1 | 2, 4 => 1
    | 3, 2 => 1 | 3, 3 => -1 | 3, 5 => 1
    | 4, 2 => -1 | 4, 3 => 1 | 4, 6 => 1
    | 5, 2 => 1 | 5, 4 => 1
    | 6, 5 => 1 | 6, 6 => 1
    | 7, 5 => 1 | 7, 6 => 1
    | 8, 1 => 1 | 8, 6 => -1 | 8, 7 => 1
    | _, _ => 0

private lemma toRegChain_single_apply_one (R : Type*) [CommRing R]
    (f : Fin 2 → Fin 4) (e : RegPath (Fin 4) 1) :
    toRegChain R (Fin 4) 1 (Finsupp.single f (1 : R)) e =
      ((if f 0 = e.1 0 ∧ f 1 = e.1 1 then (1 : ℤ) else 0) : R) := by
  classical
  rw [toRegChain_single]
  by_cases hfe : f 0 = e.1 0 ∧ f 1 = e.1 1
  · have hfun : f = e.1 := funext fun k ↦ by fin_cases k <;> [exact hfe.1; exact hfe.2]
    subst hfun
    rw [dite_eq_left e.2, ite_eq_left hfe, Finsupp.single_eq_same, Int.cast_one]
  · rw [ite_eq_right hfe]
    split_ifs with hreg
    · rw [Finsupp.single_apply, ite_eq_right]
      intro heq
      have hval := congrArg Subtype.val heq
      exact hfe ⟨congrFun hval 0, congrFun hval 1⟩
    · rfl

private lemma regBoundary_single_two_apply (R : Type*) [CommRing R]
    (p : RegPath (Fin 4) 2) (e : RegPath (Fin 4) 1) :
    regBoundary R (Fin 4) 1 (Finsupp.single p 1) e =
      (((if p.1 1 = e.1 0 ∧ p.1 2 = e.1 1 then (1 : ℤ) else 0) -
        (if p.1 0 = e.1 0 ∧ p.1 2 = e.1 1 then (1 : ℤ) else 0) +
        (if p.1 0 = e.1 0 ∧ p.1 1 = e.1 1 then (1 : ℤ) else 0) : ℤ) : R) := by
  classical
  rw [regBoundary_single, allBoundary_single_one, Fin.sum_univ_three,
    map_add, map_add, map_smul, map_smul, map_smul,
    Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, neg_one_sq, one_smul,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.neg_apply,
    toRegChain_single_apply_one, toRegChain_single_apply_one, toRegChain_single_apply_one,
    Int.cast_add, Int.cast_sub, sub_eq_add_neg]
  simp [facePath_apply, Fin.succAbove]

private lemma example39BoundaryMatrix2_eq (i : Fin 9) (j : Fin 8) :
    (if (example39Omega2Basis i).1 1 = (example39Omega1Basis j).1 0 ∧
        (example39Omega2Basis i).1 2 = (example39Omega1Basis j).1 1 then (1 : ℤ) else 0) -
      (if (example39Omega2Basis i).1 0 = (example39Omega1Basis j).1 0 ∧
        (example39Omega2Basis i).1 2 = (example39Omega1Basis j).1 1 then (1 : ℤ) else 0) +
      (if (example39Omega2Basis i).1 0 = (example39Omega1Basis j).1 0 ∧
        (example39Omega2Basis i).1 1 = (example39Omega1Basis j).1 1 then (1 : ℤ) else 0) =
      example39BoundaryMatrix2 i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit matrix formula for $\partial : \Omega_2 \to \Omega_1$ on `example39Omega2Basis` against
`example39Omega1Basis`. -/
theorem regBoundary_example39Omega2Basis_apply (R : Type*) [CommRing R] (i : Fin 9) (j : Fin 8) :
    regBoundary R (Fin 4) 1 (Finsupp.single (example39Omega2Basis i) 1)
      (example39Omega1Basis j) = (example39BoundaryMatrix2 i j : R) := by
  rw [regBoundary_single_two_apply, example39BoundaryMatrix2_eq]

end OmegaTwoAndMatrix

/-! ## 2. Bases of $\Omega_{m + 3}$ and Boundary Ranks ($0 \le n \le 3$) -/

section OmegaHigherAndRanks

private def altPairPath (k : ℕ) (a b : Fin 4) (i : Fin (k + 1)) : Fin 4 :=
  if i.1 % 2 = 0 then a else b

private lemma isRegularPath_altPairPath (k : ℕ) {a b : Fin 4} (hab : a ≠ b) :
    IsRegularPath (altPairPath k a b) := by
  intro j; dsimp [altPairPath]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj
  · simp [hj, show (j.1 + 1) % 2 = 1 by omega, hab]
  · simp [hj, show (j.1 + 1) % 2 = 0 by omega, hab.symm]

private lemma isRegularPath_cons_altPairPath (k : ℕ) {u a b : Fin 4} (hua : u ≠ a) (hab : a ≠ b) :
    IsRegularPath (Fin.cons u (altPairPath k a b)) := by
  intro j
  cases j using Fin.cases with
  | zero => exact hua
  | succ j' => exact isRegularPath_altPairPath k hab j'

/-- Ordered $8$-element basis of $\Omega_{m + 3}(\mathfrak{B}(\mathrm{example34G}); R)$ for every
`m : ℕ` (`m = 0` is degree `3`; `m = 1` is degree `4`):
$e_{1232\dots}, e_{1323\dots}, e_{2323\dots}, e_{2343\dots}, e_{2434\dots}, e_{3232\dots},
e_{3434\dots}, e_{4343\dots}$. -/
def example39OmegaSucc3Basis (m : ℕ) : Fin 8 → RegPath (Fin 4) (m + 3)
  | 0 => ⟨Fin.cons 0 (altPairPath (m + 2) 1 2),
          isRegularPath_cons_altPairPath (m + 2) (by decide) (by decide)⟩
  | 1 => ⟨Fin.cons 0 (altPairPath (m + 2) 2 1),
          isRegularPath_cons_altPairPath (m + 2) (by decide) (by decide)⟩
  | 2 => ⟨altPairPath (m + 3) 1 2, isRegularPath_altPairPath (m + 3) (by decide)⟩
  | 3 => ⟨Fin.cons 1 (altPairPath (m + 2) 2 3),
          isRegularPath_cons_altPairPath (m + 2) (by decide) (by decide)⟩
  | 4 => ⟨Fin.cons 1 (altPairPath (m + 2) 3 2),
          isRegularPath_cons_altPairPath (m + 2) (by decide) (by decide)⟩
  | 5 => ⟨altPairPath (m + 3) 2 1, isRegularPath_altPairPath (m + 3) (by decide)⟩
  | 6 => ⟨altPairPath (m + 3) 2 3, isRegularPath_altPairPath (m + 3) (by decide)⟩
  | 7 => ⟨altPairPath (m + 3) 3 2, isRegularPath_altPairPath (m + 3) (by decide)⟩

/-- `example39OmegaSucc3Basis m` is injective for every `m : ℕ`. -/
theorem example39OmegaSucc3Basis_injective (m : ℕ) :
    Function.Injective (example39OmegaSucc3Basis m) := by
  intro i j h
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 := congrFun (congrArg Subtype.val h) (⟨0, by omega⟩ : Fin (m + 3)).succ
  have h2 := congrFun (congrArg Subtype.val h) (⟨0, by omega⟩ : Fin (m + 2)).succ.succ
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (simp only [example39OmegaSucc3Basis, Fin.cons_zero, Fin.cons_succ, altPairPath,
        Fin.val_succ] at h0 h1 h2
       simp at h0 h1 h2)

private lemma example39_step_allowed {m : ℕ} {p : RegPath (Fin 4) (m + 1)}
    (hp : p.1 ∈ (boldPathComplex example34G).paths (m + 1)) (k : Fin (m + 1)) :
    example39Digraph.Adj (p.1 k.castSucc) (p.1 k.succ) := by
  have hne : p.1 k.castSucc ≠ p.1 k.succ := p.2 k
  rcases (mem_boldPathComplex_example34G_succ_iff p).mp hp with h12 | h23 | ⟨r, hpre, htail⟩
  · rcases h12 k.castSucc with ha | ha <;> rcases h12 k.succ with hb | hb <;>
      simp_all [example39Digraph_adj_iff]
  · rcases h23 k.castSucc with ha | ha <;> rcases h23 k.succ with hb | hb <;>
      simp_all [example39Digraph_adj_iff]
  · by_cases hlt : k.1 < r.1
    · rcases hpre k hlt with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp [ha, hb, example39Digraph_adj_iff]
    · by_cases heq : k.1 = r.1
      · have hkr : k = r := Fin.ext heq
        subst hkr
        rcases htail with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩
        · rcases hs k.succ (Nat.le_refl _) with hb | hb <;>
            simp [ha, hb, example39Digraph_adj_iff]
        · rcases hs k.succ (Nat.le_refl _) with hb | hb <;>
            simp [ha, hb, example39Digraph_adj_iff]
        · have hb := hs k.succ (Nat.le_refl _); simp [ha, hb, example39Digraph_adj_iff]
      · have hgt : r.1 + 1 ≤ k.castSucc.1 := by simp; omega
        have hgt' : r.1 + 1 ≤ k.succ.1 := by simp; omega
        rcases htail with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
        · rcases hs k.castSucc hgt with ha | ha <;> rcases hs k.succ hgt' with hb | hb <;>
            simp_all [example39Digraph_adj_iff]
        · rcases hs k.castSucc hgt with ha | ha <;> rcases hs k.succ hgt' with hb | hb <;>
            simp_all [example39Digraph_adj_iff]
        · exact absurd ((hs k.castSucc hgt).trans (hs k.succ hgt').symm) hne

private lemma eq_altPairPath_of_mem_pair {k : ℕ} {q : Fin (k + 1) → Fin 4}
    (hreg : IsRegularPath q) {a b : Fin 4} (hab : a ≠ b)
    (hmem : ∀ i : Fin (k + 1), q i = a ∨ q i = b) :
    q = altPairPath k a b ∨ q = altPairPath k b a := by
  have hrec : ∀ {c d : Fin 4}, c ≠ d → (∀ i : Fin (k + 1), q i = c ∨ q i = d) →
      q 0 = c → q = altPairPath k c d := by
    intro c d _ hm h0
    refine funext fun ⟨i, hi⟩ ↦ ?_
    induction i with
    | zero => exact h0
    | succ i' ih =>
      have hi' : i' < k + 1 := Nat.lt_of_succ_lt hi
      have hprev := ih hi'
      have hne : q ⟨i', hi'⟩ ≠ q ⟨i' + 1, hi⟩ := hreg ⟨i', Nat.lt_of_succ_lt_succ hi⟩
      rw [hprev] at hne
      dsimp [altPairPath] at hne ⊢
      rcases Nat.mod_two_eq_zero_or_one i' with hmod | hmod
      · rw [ite_eq_left hmod] at hne
        rw [ite_eq_right (by omega)]
        exact (hm ⟨i' + 1, hi⟩).resolve_left (fun h ↦ hne h.symm)
      · rw [ite_eq_right (by omega)] at hne
        rw [ite_eq_left (by omega)]
        exact (hm ⟨i' + 1, hi⟩).resolve_right (fun h ↦ hne h.symm)
  rcases hmem 0 with h0 | h0
  · exact Or.inl (hrec hab hmem h0)
  · exact Or.inr (hrec hab.symm (fun i ↦ (hmem i).symm) h0)

private lemma not_bold_reg_of_start_02_has_3 {k : ℕ} (q : RegPath (Fin 4) (k + 2))
    (hq : q.1 ∈ (boldPathComplex example34G).paths (k + 2))
    (h0 : q.1 0 = 0) (h1 : q.1 ⟨1, by omega⟩ = 2) {j : Fin (k + 3)} (hj : q.1 j = 3) :
    False := by
  rcases (mem_boldPathComplex_example34G_succ_iff q).mp hq with h12 | h23 | ⟨r, hpre, htail⟩
  · rcases h12 0 with h | h <;> rw [h0] at h <;> exact absurd h (by decide)
  · rcases h23 0 with h | h <;> rw [h0] at h <;> exact absurd h (by decide)
  · by_cases hr0 : r.1 = 0
    · have hr_cs : r.castSucc = 0 := Fin.ext (by simp [hr0])
      have hj_pos : 1 ≤ j.1 := by
        by_contra h0j
        have hj0 : j = 0 := Fin.ext (show j.1 = 0 by omega)
        rw [hj0, h0] at hj; exact absurd hj (by decide)
      rcases htail with ⟨_, hsuf⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
      · rcases hsuf j (by omega) with h | h <;> rw [hj] at h <;> exact absurd h (by decide)
      · rw [hr_cs, h0] at hc; exact absurd hc (by decide)
      · rw [hr_cs, h0] at hc; exact absurd hc (by decide)
    · rcases hpre 0 (Nat.pos_of_ne_zero hr0) with ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
      · change q.1 ⟨1, by omega⟩ = 1 at hb; rw [h1] at hb; exact absurd hb (by decide)
      · change q.1 0 = 1 at ha; rw [h0] at ha; exact absurd ha (by decide)
      · change q.1 0 = 3 at ha; rw [h0] at ha; exact absurd ha (by decide)

private lemma not_bold_reg_of_start_32_has_1 {k : ℕ} (q : RegPath (Fin 4) (k + 2))
    (hq : q.1 ∈ (boldPathComplex example34G).paths (k + 2))
    (h0 : q.1 0 = 3) (h1 : q.1 ⟨1, by omega⟩ = 2) {j : Fin (k + 3)} (hj : q.1 j = 1) :
    False := by
  rcases (mem_boldPathComplex_example34G_succ_iff q).mp hq with h12 | h23 | ⟨r, hpre, htail⟩
  · rcases h12 0 with h | h <;> rw [h0] at h <;> exact absurd h (by decide)
  · rcases h23 j with h | h <;> rw [hj] at h <;> exact absurd h (by decide)
  · by_cases hr0 : r.1 = 0
    · have hr_cs : r.castSucc = 0 := Fin.ext (by simp [hr0])
      rcases htail with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hsuf⟩
      · rw [hr_cs, h0] at hc; exact absurd hc (by decide)
      · rw [hr_cs, h0] at hc; exact absurd hc (by decide)
      · have h1_zero := hsuf ⟨1, by omega⟩ (by simp [hr0])
        rw [h1] at h1_zero; exact absurd h1_zero (by decide)
    · rcases hpre 0 (Nat.pos_of_ne_zero hr0) with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩
      · change q.1 0 = 0 at ha; rw [h0] at ha; exact absurd ha (by decide)
      · change q.1 0 = 1 at ha; rw [h0] at ha; exact absurd ha (by decide)
      · change q.1 ⟨1, by omega⟩ = 0 at hb; rw [h1] at hb; exact absurd hb (by decide)

private lemma example39_allowed_add_three_cases {m : ℕ} {p : RegPath (Fin 4) (m + 3)}
    (hp : p.1 ∈ (boldPathComplex example34G).paths (m + 3)) :
    (∃ i : Fin 8, p = example39OmegaSucc3Basis m i) ∨
    (p.1 0 = 0 ∧ p.1 ⟨1, by omega⟩ = 1 ∧ p.1 ⟨2, by omega⟩ = 3) ∨
    (p.1 0 = 1 ∧ p.1 ⟨1, by omega⟩ = 3 ∧ p.1 ⟨2, by omega⟩ = 0) ∨
    (p.1 0 = 3 ∧ p.1 ⟨1, by omega⟩ = 0 ∧ p.1 ⟨2, by omega⟩ = 1) ∨
    (p.1 0 = 3 ∧ p.1 ⟨1, by omega⟩ = 0 ∧ p.1 ⟨2, by omega⟩ = 2 ∧ p.1 ⟨3, by omega⟩ = 1) ∨
    (p.1 0 = 0 ∧ p.1 ⟨1, by omega⟩ = 1 ∧ p.1 ⟨2, by omega⟩ = 2 ∧ p.1 ⟨3, by omega⟩ = 3) := by
  rcases (mem_boldPathComplex_example34G_succ_iff p).mp hp with h12 | h23 | ⟨r, hpre, htail⟩
  · rcases eq_altPairPath_of_mem_pair p.2 (by decide : (1 : Fin 4) ≠ 2) h12 with h | h
    · exact Or.inl ⟨2, Subtype.ext (by simpa [example39OmegaSucc3Basis] using h)⟩
    · exact Or.inl ⟨5, Subtype.ext (by simpa [example39OmegaSucc3Basis] using h)⟩
  · rcases eq_altPairPath_of_mem_pair p.2 (by decide : (2 : Fin 4) ≠ 3) h23 with h | h
    · exact Or.inl ⟨6, Subtype.ext (by simpa [example39OmegaSucc3Basis] using h)⟩
    · exact Or.inl ⟨7, Subtype.ext (by simpa [example39OmegaSucc3Basis] using h)⟩
  · by_cases hr0 : r.1 = 0
    · have hr_cs : r.castSucc = 0 := Fin.ext (by simp [hr0])
      let tail : Fin (m + 3) → Fin 4 := dropFirst p.1
      have htail_reg : IsRegularPath tail := fun k ↦ p.2 k.succ
      rcases htail with ⟨hp0, hsuf⟩ | ⟨hp0, hsuf⟩ | ⟨_, hsuf⟩
      · rw [hr_cs] at hp0
        rcases eq_altPairPath_of_mem_pair htail_reg (by decide : (1 : Fin 4) ≠ 2)
            (fun j ↦ hsuf j.succ (by simp [hr0])) with ht | ht
        · refine Or.inl ⟨0, Subtype.ext (funext fun i ↦ ?_)⟩
          cases i using Fin.cases with
          | zero => exact hp0
          | succ j =>
            have htj := congrFun ht j; dsimp [tail, dropFirst_apply] at htj
            simpa [example39OmegaSucc3Basis] using htj
        · refine Or.inl ⟨1, Subtype.ext (funext fun i ↦ ?_)⟩
          cases i using Fin.cases with
          | zero => exact hp0
          | succ j =>
            have htj := congrFun ht j; dsimp [tail, dropFirst_apply] at htj
            simpa [example39OmegaSucc3Basis] using htj
      · rw [hr_cs] at hp0
        rcases eq_altPairPath_of_mem_pair htail_reg (by decide : (2 : Fin 4) ≠ 3)
            (fun j ↦ hsuf j.succ (by simp [hr0])) with ht | ht
        · refine Or.inl ⟨3, Subtype.ext (funext fun i ↦ ?_)⟩
          cases i using Fin.cases with
          | zero => exact hp0
          | succ j =>
            have htj := congrFun ht j; dsimp [tail, dropFirst_apply] at htj
            simpa [example39OmegaSucc3Basis] using htj
        · refine Or.inl ⟨4, Subtype.ext (funext fun i ↦ ?_)⟩
          cases i using Fin.cases with
          | zero => exact hp0
          | succ j =>
            have htj := congrFun ht j; dsimp [tail, dropFirst_apply] at htj
            simpa [example39OmegaSucc3Basis] using htj
      · have h1 := hsuf ⟨1, by omega⟩ (by simp [hr0])
        have h2 := hsuf ⟨2, by omega⟩ (by simp [hr0])
        exact absurd (h1.trans h2.symm) (p.2 ⟨1, by omega⟩)
    · have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero hr0
      have hs0 := hpre 0 hr_pos
      change (p.1 0 = 0 ∧ p.1 ⟨1, by omega⟩ = 1) ∨
        (p.1 0 = 1 ∧ p.1 ⟨1, by omega⟩ = 3) ∨
        (p.1 0 = 3 ∧ p.1 ⟨1, by omega⟩ = 0) at hs0
      by_cases hr1 : r.1 = 1
      · have hr_cs : r.castSucc = ⟨1, by omega⟩ := Fin.ext hr1
        rcases hs0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rcases htail with ⟨hc, _⟩ | ⟨_, hsuf⟩ | ⟨hc, _⟩
          · rw [hr_cs, h1] at hc; simp at hc
          · rcases hsuf ⟨2, by omega⟩ (by simp [hr1]) with h2 | h2
            · have h3 : p.1 ⟨3, by omega⟩ = 3 := by
                rcases hsuf ⟨3, by omega⟩ (by simp [hr1]) with h3 | h3
                · exact absurd (h2.trans h3.symm) (p.2 ⟨2, by omega⟩)
                · exact h3
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3⟩))))
            · exact Or.inr (Or.inl ⟨h0, h1, h2⟩)
          · rw [hr_cs, h1] at hc; simp at hc
        · rcases htail with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hsuf⟩
          · rw [hr_cs, h1] at hc; simp at hc
          · rw [hr_cs, h1] at hc; simp at hc
          · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, hsuf ⟨2, by omega⟩ (by simp [hr1])⟩))
        · rcases htail with ⟨_, hsuf⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
          · rcases hsuf ⟨2, by omega⟩ (by simp [hr1]) with h2 | h2
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩)))
            · have h3 : p.1 ⟨3, by omega⟩ = 1 := by
                rcases hsuf ⟨3, by omega⟩ (by simp [hr1]) with h3 | h3
                · exact h3
                · exact absurd (h2.trans h3.symm) (p.2 ⟨2, by omega⟩)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))
          · rw [hr_cs, h1] at hc; simp at hc
          · rw [hr_cs, h1] at hc; simp at hc
      · have hr_gt1 : 1 < r.1 := by omega
        have hs1 := hpre ⟨1, by omega⟩ hr_gt1
        change (p.1 ⟨1, by omega⟩ = 0 ∧ p.1 ⟨2, by omega⟩ = 1) ∨
          (p.1 ⟨1, by omega⟩ = 1 ∧ p.1 ⟨2, by omega⟩ = 3) ∨
          (p.1 ⟨1, by omega⟩ = 3 ∧ p.1 ⟨2, by omega⟩ = 0) at hs1
        rcases hs0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
          rcases hs1 with ⟨h1', h2⟩ | ⟨h1', h2⟩ | ⟨h1', h2⟩ <;> simp_all

private lemma isRegularPath_facePath_one {m : ℕ} (p : RegPath (Fin 4) (m + 3))
    (h02_ne : p.1 0 ≠ p.1 ⟨2, by omega⟩) :
    IsRegularPath (facePath ⟨1, by omega⟩ p.1) := fun k ↦ by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have hsa1 : (⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
      Fin.ext (by simp [Fin.succAbove])
    change p.1 0 ≠ p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩)
    rw [hsa1]; exact h02_ne
  · change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove j.succ.castSucc) ≠
      p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove j.succ.succ)
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp)),
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))]
    exact p.2 j.succ.succ

private lemma coeff_zero_of_face_one_forbidden {R : Type*} [CommRing R] {m : ℕ}
    {x : RegChain R (Fin 4) (m + 3)}
    (hx : x ∈ omegaSubmodule R (boldPathComplex example34G) (m + 3))
    {p : RegPath (Fin 4) (m + 3)} (hp : p ∈ x.support)
    (h02_ne : p.1 0 ≠ p.1 ⟨2, by omega⟩)
    (hf_not : facePath ⟨1, by omega⟩ p.1 ∉ (boldPathComplex example34G).paths (m + 2))
    (huniq_r : ∀ q' ∈ x.support, ∀ r' : Fin (m + 4),
      facePath r' q'.1 = facePath ⟨1, by omega⟩ p.1 → q' = p ∧ r' = ⟨1, by omega⟩) : False := by
  classical
  let f₀ : RegPath (Fin 4) (m + 2) := ⟨facePath ⟨1, by omega⟩ p.1,
    isRegularPath_facePath_one p h02_ne⟩
  have hbd0 : regBoundary R (Fin 4) (m + 2) x f₀ = 0 := by
    by_contra hnz
    exact hf_not ((mem_allowedRegSubmodule_iff R _ (m + 2) _).mp hx.2 f₀
      (Finsupp.mem_support_iff.mpr hnz))
  have hval := regBoundary_apply_unique x p ⟨1, by omega⟩ f₀ rfl huniq_r
  have hpow : ((-1 : R) ^ ((⟨1, by omega⟩ : Fin (m + 4)) : ℕ)) = -1 := pow_one (-1)
  rw [hbd0, hpow, neg_one_mul, eq_comm, neg_eq_zero] at hval
  exact Finsupp.mem_support_iff.mp hp hval

private lemma eq_of_facePath_one_eq_and_at_one {m : ℕ} {q' p : RegPath (Fin 4) (m + 3)}
    (hf : facePath ⟨1, by omega⟩ q'.1 = facePath ⟨1, by omega⟩ p.1)
    (h1 : q'.1 ⟨1, by omega⟩ = p.1 ⟨1, by omega⟩) : q' = p := by
  refine Subtype.ext (funext fun ⟨k, hk⟩ ↦ ?_)
  match k with
  | 0 => exact congrFun hf 0
  | 1 => exact h1
  | k' + 2 =>
    let j : Fin (m + 3) := ⟨k' + 1, by omega⟩
    have hj := congrFun hf j
    have hsa : (⟨1, by omega⟩ : Fin (m + 4)).succAbove j = ⟨k' + 2, hk⟩ :=
      Fin.ext (by simp [Fin.succAbove, j])
    change (facePath ⟨1, by omega⟩ q'.1) j = (facePath ⟨1, by omega⟩ p.1) j at hj
    simpa only [facePath_apply, hsa] using hj

private lemma r_eq_one_of_not_adj_02 {m : ℕ} {q' p : RegPath (Fin 4) (m + 3)}
    (hq' : q'.1 ∈ (boldPathComplex example34G).paths (m + 3))
    (hnot_adj : ¬ example39Digraph.Adj (p.1 0) (p.1 ⟨2, by omega⟩))
    (r' : Fin (m + 4)) (hf : facePath r' q'.1 = facePath ⟨1, by omega⟩ p.1) :
    r' = ⟨1, by omega⟩ := by
  have hsa1 : (⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
    Fin.ext (by simp [Fin.succAbove])
  have hf0 : facePath ⟨1, by omega⟩ p.1 0 = p.1 0 := rfl
  have hf1 : facePath ⟨1, by omega⟩ p.1 ⟨1, by omega⟩ = p.1 ⟨2, by omega⟩ := congrArg p.1 hsa1
  by_cases hr0 : r'.1 = 0
  · exfalso
    have hr0' : r' = 0 := Fin.ext hr0
    subst hr0'
    have ha : q'.1 ⟨1, by omega⟩ = p.1 0 := (congrFun hf 0).trans hf0
    have hb : q'.1 ⟨2, by omega⟩ = p.1 ⟨2, by omega⟩ := (congrFun hf ⟨1, by omega⟩).trans hf1
    have hadj := example39_step_allowed hq' ⟨1, by omega⟩
    change example39Digraph.Adj (q'.1 ⟨1, by omega⟩) (q'.1 ⟨2, by omega⟩) at hadj
    rw [ha, hb] at hadj
    exact hnot_adj hadj
  · by_cases hr1 : r'.1 = 1
    · exact Fin.ext hr1
    · exfalso
      have hr_ge : 2 ≤ r'.1 := by omega
      have ha : q'.1 0 = p.1 0 := by
        have h := congrFun hf 0
        rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
          (Fin.lt_def.mpr (show ((0 : Fin (m + 3)).castSucc : ℕ) < r'.1 by
            change 0 < r'.1; omega))] at h
        exact h.trans hf0
      have hb : q'.1 ⟨1, by omega⟩ = p.1 ⟨2, by omega⟩ := by
        have h := congrFun hf ⟨1, by omega⟩
        rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
          (Fin.lt_def.mpr (by simp; omega))] at h
        exact h.trans hf1
      have hadj := example39_step_allowed hq' 0
      change example39Digraph.Adj (q'.1 0) (q'.1 ⟨1, by omega⟩) at hadj
      rw [ha, hb] at hadj
      exact hnot_adj hadj

/-- Over any commutative ring `R` and `m : ℕ`,
$\Omega_{m + 3}(\mathfrak{B}(\mathrm{example34G}); R)$ is the free submodule supported on the
$8$-element basis `example39OmegaSucc3Basis m`. -/
theorem omegaSubmodule_bold_example34G_add_three_eq (R : Type*) [CommRing R] (m : ℕ) :
    omegaSubmodule R (boldPathComplex example34G) (m + 3) =
      Finsupp.supported R R (Set.range (example39OmegaSucc3Basis m)) := by
  classical
  have hsa1 : (⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
    Fin.ext (by simp [Fin.succAbove])
  have hsa2 : (⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨2, by omega⟩ = ⟨3, by omega⟩ :=
    Fin.ext (by simp [Fin.succAbove])
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Finsupp.mem_supported]
    intro p hp
    have hp_mem := (mem_allowedRegSubmodule_iff R _ (m + 3) x).mp hx.1 p hp
    rcases example39_allowed_add_three_cases hp_mem with
      ⟨i, rfl⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact ⟨i, rfl⟩
    · exfalso
      refine coeff_zero_of_face_one_forbidden hx hp (by rw [h0, h2]; decide)
        (fun hf_mem ↦ ?_) (fun q' hq' r' hf ↦ ?_)
      · let f_reg : RegPath (Fin 4) (m + 2) :=
          ⟨facePath ⟨1, by omega⟩ p.1, isRegularPath_facePath_one p (by rw [h0, h2]; decide)⟩
        have hadj := example39_step_allowed (p := f_reg) hf_mem 0
        change example39Digraph.Adj (p.1 0)
          (p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩)) at hadj
        rw [hsa1, h0, h2] at hadj
        exact absurd hadj (by decide)
      · have hq'_mem := (mem_allowedRegSubmodule_iff R _ (m + 3) x).mp hx.1 q' hq'
        have hr' := r_eq_one_of_not_adj_02 hq'_mem (by rw [h0, h2]; decide) r' hf
        subst hr'
        have hq0 : q'.1 0 = 0 := (congrFun hf 0).trans h0
        have hq2 : q'.1 ⟨2, by omega⟩ = 3 :=
          (congrArg q'.1 hsa1).symm.trans
            ((congrFun hf ⟨1, by omega⟩).trans ((congrArg p.1 hsa1).trans h2))
        have hadj0 := example39_step_allowed hq'_mem 0
        have hadj1 := example39_step_allowed hq'_mem ⟨1, by omega⟩
        change example39Digraph.Adj (q'.1 0) (q'.1 ⟨1, by omega⟩) at hadj0
        change example39Digraph.Adj (q'.1 ⟨1, by omega⟩) (q'.1 ⟨2, by omega⟩) at hadj1
        rw [hq0] at hadj0; rw [hq2] at hadj1
        have hnot023 : q'.1 ⟨1, by omega⟩ ≠ 2 := fun hv1 ↦
          not_bold_reg_of_start_02_has_3 q' hq'_mem hq0 hv1 (j := ⟨2, by omega⟩) hq2
        have hq1 : q'.1 ⟨1, by omega⟩ = 1 := by
          generalize q'.1 ⟨1, by omega⟩ = v1 at hadj0 hadj1 hnot023
          fin_cases v1 <;> simp [example39Digraph_adj_iff] at hadj0 hadj1 hnot023 ⊢
        exact ⟨eq_of_facePath_one_eq_and_at_one hf (hq1.trans h1.symm), rfl⟩
    · exfalso
      refine coeff_zero_of_face_one_forbidden hx hp (by rw [h0, h2]; decide)
        (fun hf_mem ↦ ?_) (fun q' hq' r' hf ↦ ?_)
      · let f_reg : RegPath (Fin 4) (m + 2) :=
          ⟨facePath ⟨1, by omega⟩ p.1, isRegularPath_facePath_one p (by rw [h0, h2]; decide)⟩
        have hadj := example39_step_allowed (p := f_reg) hf_mem 0
        change example39Digraph.Adj (p.1 0)
          (p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩)) at hadj
        rw [hsa1, h0, h2] at hadj
        exact absurd hadj (by decide)
      · have hq'_mem := (mem_allowedRegSubmodule_iff R _ (m + 3) x).mp hx.1 q' hq'
        have hr' := r_eq_one_of_not_adj_02 hq'_mem (by rw [h0, h2]; decide) r' hf
        subst hr'
        have hq0 : q'.1 0 = 1 := (congrFun hf 0).trans h0
        have hq2 : q'.1 ⟨2, by omega⟩ = 0 :=
          (congrArg q'.1 hsa1).symm.trans
            ((congrFun hf ⟨1, by omega⟩).trans ((congrArg p.1 hsa1).trans h2))
        have hadj0 := example39_step_allowed hq'_mem 0
        have hadj1 := example39_step_allowed hq'_mem ⟨1, by omega⟩
        change example39Digraph.Adj (q'.1 0) (q'.1 ⟨1, by omega⟩) at hadj0
        change example39Digraph.Adj (q'.1 ⟨1, by omega⟩) (q'.1 ⟨2, by omega⟩) at hadj1
        rw [hq0] at hadj0; rw [hq2] at hadj1
        have hq1 : q'.1 ⟨1, by omega⟩ = 3 := by
          generalize q'.1 ⟨1, by omega⟩ = v1 at hadj0 hadj1
          fin_cases v1 <;> simp [example39Digraph_adj_iff] at hadj0 hadj1 ⊢
        exact ⟨eq_of_facePath_one_eq_and_at_one hf (hq1.trans h1.symm), rfl⟩
    · exfalso
      refine coeff_zero_of_face_one_forbidden hx hp (by rw [h0, h2]; decide)
        (fun hf_mem ↦ ?_) (fun q' hq' r' hf ↦ ?_)
      · let f_reg : RegPath (Fin 4) (m + 2) :=
          ⟨facePath ⟨1, by omega⟩ p.1, isRegularPath_facePath_one p (by rw [h0, h2]; decide)⟩
        have hadj := example39_step_allowed (p := f_reg) hf_mem 0
        change example39Digraph.Adj (p.1 0)
          (p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩)) at hadj
        rw [hsa1, h0, h2] at hadj
        exact absurd hadj (by decide)
      · have hq'_mem := (mem_allowedRegSubmodule_iff R _ (m + 3) x).mp hx.1 q' hq'
        have hr' := r_eq_one_of_not_adj_02 hq'_mem (by rw [h0, h2]; decide) r' hf
        subst hr'
        have hq0 : q'.1 0 = 3 := (congrFun hf 0).trans h0
        have hq2 : q'.1 ⟨2, by omega⟩ = 1 :=
          (congrArg q'.1 hsa1).symm.trans
            ((congrFun hf ⟨1, by omega⟩).trans ((congrArg p.1 hsa1).trans h2))
        have hadj0 := example39_step_allowed hq'_mem 0
        have hadj1 := example39_step_allowed hq'_mem ⟨1, by omega⟩
        change example39Digraph.Adj (q'.1 0) (q'.1 ⟨1, by omega⟩) at hadj0
        change example39Digraph.Adj (q'.1 ⟨1, by omega⟩) (q'.1 ⟨2, by omega⟩) at hadj1
        rw [hq0] at hadj0; rw [hq2] at hadj1
        have hnot321 : q'.1 ⟨1, by omega⟩ ≠ 2 := fun hv1 ↦
          not_bold_reg_of_start_32_has_1 q' hq'_mem hq0 hv1 (j := ⟨2, by omega⟩) hq2
        have hq1 : q'.1 ⟨1, by omega⟩ = 0 := by
          generalize q'.1 ⟨1, by omega⟩ = v1 at hadj0 hadj1 hnot321
          fin_cases v1 <;> simp [example39Digraph_adj_iff] at hadj0 hadj1 hnot321 ⊢
        exact ⟨eq_of_facePath_one_eq_and_at_one hf (hq1.trans h1.symm), rfl⟩
    · exfalso
      let f_reg : RegPath (Fin 4) (m + 2) :=
        ⟨facePath ⟨1, by omega⟩ p.1, isRegularPath_facePath_one p (by rw [h0, h2]; decide)⟩
      refine coeff_zero_of_face_one_forbidden hx hp (by rw [h0, h2]; decide)
        (fun hf_mem ↦ not_bold_reg_of_start_32_has_1 f_reg hf_mem h0
          (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩) = 2
              rw [hsa1, h2])
          (j := ⟨2, by omega⟩)
          (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨2, by omega⟩) = 1
              rw [hsa2, h3]))
        (fun q' hq' r' hf ↦ ?_)
      have hq'_mem := (mem_allowedRegSubmodule_iff R _ (m + 3) x).mp hx.1 q' hq'
      have hr' : r' = ⟨1, by omega⟩ := by
        by_cases hr0 : r'.1 = 0
        · exfalso
          have hr0' : r' = 0 := Fin.ext hr0
          subst hr0'
          have hd : dropFirst q'.1 ∈ (boldPathComplex example34G).paths (m + 2) :=
            (boldPathComplex example34G).dropFirst_mem hq'_mem
          have hdf : dropFirst q'.1 = f_reg.1 := hf
          rw [hdf] at hd
          exact not_bold_reg_of_start_32_has_1 f_reg hd h0
            (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩) = 2
                rw [hsa1, h2])
            (j := ⟨2, by omega⟩)
            (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨2, by omega⟩) = 1
                rw [hsa2, h3])
        · by_cases hr1 : r'.1 = 1
          · exact Fin.ext hr1
          · exfalso
            have hr_ge : 2 ≤ r'.1 := by omega
            have hq0 : q'.1 0 = 3 := by
              have h := congrFun hf 0
              rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
                (Fin.lt_def.mpr (show ((0 : Fin (m + 3)).castSucc : ℕ) < r'.1 by
                  change 0 < r'.1; omega))] at h
              exact h.trans h0
            have hq1 : q'.1 ⟨1, by omega⟩ = 2 := by
              have h := congrFun hf ⟨1, by omega⟩
              rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
                (Fin.lt_def.mpr (by simp; omega))] at h
              exact h.trans
                (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩) = 2
                    rw [hsa1, h2])
            have h2_val : facePath r' q'.1 ⟨2, by omega⟩ = 1 := by
              rw [hf]
              change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨2, by omega⟩) = 1
              rw [hsa2, h3]
            exact not_bold_reg_of_start_32_has_1 q' hq'_mem hq0 hq1
              (j := r'.succAbove ⟨2, by omega⟩) h2_val
      subst hr'
      have hq0 : q'.1 0 = 3 := (congrFun hf 0).trans h0
      have hq2 : q'.1 ⟨2, by omega⟩ = 2 :=
        (congrArg q'.1 hsa1).symm.trans
          ((congrFun hf ⟨1, by omega⟩).trans ((congrArg p.1 hsa1).trans h2))
      have hadj0 := example39_step_allowed hq'_mem 0
      change example39Digraph.Adj (q'.1 0) (q'.1 ⟨1, by omega⟩) at hadj0
      rw [hq0] at hadj0
      have hne12 : q'.1 ⟨1, by omega⟩ ≠ 2 := hq2 ▸ q'.2 ⟨1, by omega⟩
      have hq1 : q'.1 ⟨1, by omega⟩ = 0 := by
        generalize q'.1 ⟨1, by omega⟩ = v1 at hadj0 hne12
        fin_cases v1 <;> simp [example39Digraph_adj_iff] at hadj0 hne12 ⊢
      exact ⟨eq_of_facePath_one_eq_and_at_one hf (hq1.trans h1.symm), rfl⟩
    · exfalso
      let f_reg : RegPath (Fin 4) (m + 2) :=
        ⟨facePath ⟨1, by omega⟩ p.1, isRegularPath_facePath_one p (by rw [h0, h2]; decide)⟩
      refine coeff_zero_of_face_one_forbidden hx hp (by rw [h0, h2]; decide)
        (fun hf_mem ↦ not_bold_reg_of_start_02_has_3 f_reg hf_mem h0
          (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩) = 2
              rw [hsa1, h2])
          (j := ⟨2, by omega⟩)
          (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨2, by omega⟩) = 3
              rw [hsa2, h3]))
        (fun q' hq' r' hf ↦ ?_)
      have hq'_mem := (mem_allowedRegSubmodule_iff R _ (m + 3) x).mp hx.1 q' hq'
      have hr' : r' = ⟨1, by omega⟩ := by
        by_cases hr0 : r'.1 = 0
        · exfalso
          have hr0' : r' = 0 := Fin.ext hr0
          subst hr0'
          have hd : dropFirst q'.1 ∈ (boldPathComplex example34G).paths (m + 2) :=
            (boldPathComplex example34G).dropFirst_mem hq'_mem
          have hdf : dropFirst q'.1 = f_reg.1 := hf
          rw [hdf] at hd
          exact not_bold_reg_of_start_02_has_3 f_reg hd h0
            (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩) = 2
                rw [hsa1, h2])
            (j := ⟨2, by omega⟩)
            (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨2, by omega⟩) = 3
                rw [hsa2, h3])
        · by_cases hr1 : r'.1 = 1
          · exact Fin.ext hr1
          · exfalso
            have hr_ge : 2 ≤ r'.1 := by omega
            have hq0 : q'.1 0 = 0 := by
              have h := congrFun hf 0
              rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
                (Fin.lt_def.mpr (show ((0 : Fin (m + 3)).castSucc : ℕ) < r'.1 by
                  change 0 < r'.1; omega))] at h
              exact h.trans h0
            have hq1 : q'.1 ⟨1, by omega⟩ = 2 := by
              have h := congrFun hf ⟨1, by omega⟩
              rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
                (Fin.lt_def.mpr (by simp; omega))] at h
              exact h.trans
                (by change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨1, by omega⟩) = 2
                    rw [hsa1, h2])
            have h2_val : facePath r' q'.1 ⟨2, by omega⟩ = 3 := by
              rw [hf]
              change p.1 ((⟨1, by omega⟩ : Fin (m + 4)).succAbove ⟨2, by omega⟩) = 3
              rw [hsa2, h3]
            exact not_bold_reg_of_start_02_has_3 q' hq'_mem hq0 hq1
              (j := r'.succAbove ⟨2, by omega⟩) h2_val
      subst hr'
      have hq0 : q'.1 0 = 0 := (congrFun hf 0).trans h0
      have hq2 : q'.1 ⟨2, by omega⟩ = 2 :=
        (congrArg q'.1 hsa1).symm.trans
          ((congrFun hf ⟨1, by omega⟩).trans ((congrArg p.1 hsa1).trans h2))
      have hadj0 := example39_step_allowed hq'_mem 0
      change example39Digraph.Adj (q'.1 0) (q'.1 ⟨1, by omega⟩) at hadj0
      rw [hq0] at hadj0
      have hne12 : q'.1 ⟨1, by omega⟩ ≠ 2 := hq2 ▸ q'.2 ⟨1, by omega⟩
      have hq1 : q'.1 ⟨1, by omega⟩ = 1 := by
        generalize q'.1 ⟨1, by omega⟩ = v1 at hadj0 hne12
        fin_cases v1 <;> simp [example39Digraph_adj_iff] at hadj0 hne12 ⊢
      exact ⟨eq_of_facePath_one_eq_and_at_one hf (hq1.trans h1.symm), rfl⟩
  · intro x hx
    rw [Finsupp.mem_supported] at hx
    rw [← x.sum_single]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    obtain ⟨i, rfl⟩ := hx hp
    rw [← Finsupp.smul_single_one]
    refine Submodule.smul_mem _ (x (example39OmegaSucc3Basis m i)) ?_
    have hmem_basis : (example39OmegaSucc3Basis m i).1 ∈
        (boldPathComplex example34G).paths (m + 3) := by
      rw [mem_boldPathComplex_example34G_succ_iff]
      fin_cases i
      · exact Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
          Or.inl ⟨rfl, fun j hj ↦ by
            cases j using Fin.cases with
            | zero => simp at hj
            | succ j' =>
              dsimp [example39OmegaSucc3Basis]
              rw [Fin.cons_succ]; dsimp [altPairPath]; split_ifs <;> simp⟩⟩)
      · exact Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
          Or.inl ⟨rfl, fun j hj ↦ by
            cases j using Fin.cases with
            | zero => simp at hj
            | succ j' =>
              dsimp [example39OmegaSucc3Basis]
              rw [Fin.cons_succ]; dsimp [altPairPath]; split_ifs <;> simp⟩⟩)
      · exact Or.inl fun j ↦ by dsimp [example39OmegaSucc3Basis, altPairPath]; split_ifs <;> simp
      · exact Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
          Or.inr (Or.inl ⟨rfl, fun j hj ↦ by
            cases j using Fin.cases with
            | zero => simp at hj
            | succ j' =>
              dsimp [example39OmegaSucc3Basis]
              rw [Fin.cons_succ]; dsimp [altPairPath]; split_ifs <;> simp⟩)⟩)
      · exact Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
          Or.inr (Or.inl ⟨rfl, fun j hj ↦ by
            cases j using Fin.cases with
            | zero => simp at hj
            | succ j' =>
              dsimp [example39OmegaSucc3Basis]
              rw [Fin.cons_succ]; dsimp [altPairPath]; split_ifs <;> simp⟩)⟩)
      · exact Or.inl fun j ↦ by dsimp [example39OmegaSucc3Basis, altPairPath]; split_ifs <;> simp
      · exact Or.inr (Or.inl fun j ↦ by
          dsimp [example39OmegaSucc3Basis, altPairPath]; split_ifs <;> simp)
      · exact Or.inr (Or.inl fun j ↦ by
          dsimp [example39OmegaSucc3Basis, altPairPath]; split_ifs <;> simp)
    refine ⟨single_mem_allowedRegSubmodule R _ hmem_basis 1, ?_⟩
    change regBoundary R (Fin 4) (m + 2) (Finsupp.single (example39OmegaSucc3Basis m i) 1) ∈
      allowedRegSubmodule R (boldPathComplex example34G) (m + 2)
    rw [mem_allowedRegSubmodule_iff]
    intro f hf
    rw [regBoundary_single, allBoundary_single_one, map_sum] at hf
    obtain ⟨q, _, hfq⟩ := Finsupp.mem_support_finsetSum f hf
    rw [map_smul, toRegChain_single] at hfq
    split_ifs at hfq with hreg
    · have hf_eq :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hfq))
      rw [hf_eq]
      change (⟨facePath q (example39OmegaSucc3Basis m i).1, hreg⟩ : RegPath (Fin 4) (m + 2)).1 ∈
        (boldPathComplex example34G).paths (m + 2)
      rw [mem_boldPathComplex_example34G_succ_iff]
      change isExample39RegBoldPred (facePath q (example39OmegaSucc3Basis m i).1)
      have hsa_pos (hq0 : q ≠ 0) (j : Fin (m + 3)) (hj : 1 ≤ j.1) :
          ∃ t : Fin (m + 3), q.succAbove j = t.succ := by
        have hpos_sa : 0 < (q.succAbove j).1 := by
          by_cases hlt : j.castSucc < q
          · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact hj
          · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]; exact Nat.succ_pos _
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_sa)
        exact ⟨⟨t, by have := (q.succAbove j).isLt; omega⟩, Fin.ext ht⟩
      fin_cases i
      · by_cases hq0 : q = 0
        · subst hq0; refine Or.inl fun j ↦ ?_
          rw [facePath_apply, Fin.succAbove_zero]
          dsimp [example39OmegaSucc3Basis]; rw [Fin.cons_succ]
          dsimp [altPairPath]; split_ifs <;> simp
        · refine Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), Or.inl ⟨?_, ?_⟩⟩)
          · rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by simp [Fin.pos_iff_ne_zero, hq0]))]; rfl
          · intro j hj; obtain ⟨t, ht⟩ := hsa_pos hq0 j hj
            rw [facePath_apply, ht]
            dsimp [example39OmegaSucc3Basis]; rw [Fin.cons_succ]
            dsimp [altPairPath]; split_ifs <;> simp
      · by_cases hq0 : q = 0
        · subst hq0; refine Or.inl fun j ↦ ?_
          rw [facePath_apply, Fin.succAbove_zero]
          dsimp [example39OmegaSucc3Basis]; rw [Fin.cons_succ]
          dsimp [altPairPath]; split_ifs <;> simp
        · refine Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), Or.inl ⟨?_, ?_⟩⟩)
          · rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by simp [Fin.pos_iff_ne_zero, hq0]))]; rfl
          · intro j hj; obtain ⟨t, ht⟩ := hsa_pos hq0 j hj
            rw [facePath_apply, ht]
            dsimp [example39OmegaSucc3Basis]; rw [Fin.cons_succ]
            dsimp [altPairPath]; split_ifs <;> simp
      · refine Or.inl fun j ↦ ?_
        rw [facePath_apply]; dsimp [example39OmegaSucc3Basis, altPairPath]; split_ifs <;> simp
      · by_cases hq0 : q = 0
        · subst hq0; refine Or.inr (Or.inl fun j ↦ ?_)
          rw [facePath_apply, Fin.succAbove_zero]
          dsimp [example39OmegaSucc3Basis]; rw [Fin.cons_succ]
          dsimp [altPairPath]; split_ifs <;> simp
        · refine Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
            Or.inr (Or.inl ⟨?_, ?_⟩)⟩)
          · rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by simp [Fin.pos_iff_ne_zero, hq0]))]; rfl
          · intro j hj; obtain ⟨t, ht⟩ := hsa_pos hq0 j hj
            rw [facePath_apply, ht]
            dsimp [example39OmegaSucc3Basis]; rw [Fin.cons_succ]
            dsimp [altPairPath]; split_ifs <;> simp
      · by_cases hq0 : q = 0
        · subst hq0; refine Or.inr (Or.inl fun j ↦ ?_)
          rw [facePath_apply, Fin.succAbove_zero]
          dsimp [example39OmegaSucc3Basis]; rw [Fin.cons_succ]
          dsimp [altPairPath]; split_ifs <;> simp
        · refine Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
            Or.inr (Or.inl ⟨?_, ?_⟩)⟩)
          · rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by simp [Fin.pos_iff_ne_zero, hq0]))]; rfl
          · intro j hj; obtain ⟨t, ht⟩ := hsa_pos hq0 j hj
            rw [facePath_apply, ht]
            dsimp [example39OmegaSucc3Basis]; rw [Fin.cons_succ]
            dsimp [altPairPath]; split_ifs <;> simp
      · refine Or.inl fun j ↦ ?_
        rw [facePath_apply]; dsimp [example39OmegaSucc3Basis, altPairPath]; split_ifs <;> simp
      · refine Or.inr (Or.inl fun j ↦ ?_)
        rw [facePath_apply]; dsimp [example39OmegaSucc3Basis, altPairPath]; split_ifs <;> simp
      · refine Or.inr (Or.inl fun j ↦ ?_)
        rw [facePath_apply]; dsimp [example39OmegaSucc3Basis, altPairPath]; split_ifs <;> simp
    · simp at hfq

/-- Over any field `K` and `m : ℕ`,
$\dim_K \Omega_{m + 3}(\mathfrak{B}(\mathrm{example34G}); K) = 8$. -/
theorem finrank_omega_bold_example34G_add_three (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (omegaSubmodule K (boldPathComplex example34G) (m + 3)) = 8 := by
  classical
  let s : Set (RegPath (Fin 4) (m + 3)) := Set.range (example39OmegaSucc3Basis m)
  rw [omegaSubmodule_bold_example34G_add_three_eq K m,
    (Finsupp.supportedEquivFinsupp (M := K) (R := K) s).finrank_eq,
    Module.finrank_finsupp_self,
    ← Fintype.card_congr
      (Equiv.ofInjective (example39OmegaSucc3Basis m) (example39OmegaSucc3Basis_injective m)),
    Fintype.card_fin]

private lemma finrank_boldPathHomology_example34G_zero :
    Module.finrank ℝ (boldPathHomology ℝ example34G 0) = 1 := by
  rw [(boldPathHomology_example34G_zero_equiv ℝ).finrank_eq, Module.finrank_self]

private lemma finrank_boldPathHomology_example34G_succ (n : ℕ) :
    Module.finrank ℝ (boldPathHomology ℝ example34G (n + 1)) = 0 := by
  have := subsingleton_boldPathHomology_example34G_succ ℝ n
  exact Module.finrank_zero_of_subsingleton

private lemma finrank_omega_bold_example34G_zero :
    Module.finrank ℝ (omegaSubmodule ℝ (boldPathComplex example34G) 0) = 4 := by
  rw [(omegaSubmodule_bold_example34G_zero_and_one ℝ).1, finrank_allowedReg_bold_example34G_zero]

private lemma finrank_omega_bold_example34G_one :
    Module.finrank ℝ (omegaSubmodule ℝ (boldPathComplex example34G) 1) = 8 := by
  rw [(omegaSubmodule_bold_example34G_zero_and_one ℝ).2, finrank_allowedReg_bold_example34G_one]

/-- Exact image rank `3` and kernel rank `5` of $\partial : \Omega_1 \to \Omega_0$ on
$\mathfrak{B}(\mathrm{example34G})$ over $\mathbb{R}$. -/
theorem finrank_range_and_ker_omegaBoundary_bold_example34G_zero :
    Module.finrank ℝ (LinearMap.range (omegaBoundary ℝ (boldPathComplex example34G) 0)) = 3 ∧
    Module.finrank ℝ (LinearMap.ker (omegaBoundary ℝ (boldPathComplex example34G) 0)) = 5 := by
  have hbd0 := finrank_pathHomology_zero (K := ℝ) (boldPathComplex example34G)
  have hrk0 := (omegaBoundary ℝ (boldPathComplex example34G) 0).finrank_range_add_finrank_ker
  have hH0 := finrank_boldPathHomology_example34G_zero
  have hΩ0 := finrank_omega_bold_example34G_zero
  have hΩ1 := finrank_omega_bold_example34G_one
  change Module.finrank ℝ (boldPathHomology ℝ example34G 0) + _ = _ at hbd0
  exact ⟨by linarith, by linarith⟩

/-- Exact image rank `5` and kernel rank `4` of $\partial : \Omega_2 \to \Omega_1$ on
$\mathfrak{B}(\mathrm{example34G})$ over $\mathbb{R}$. -/
theorem finrank_range_and_ker_omegaBoundary_bold_example34G_one :
    Module.finrank ℝ (LinearMap.range (omegaBoundary ℝ (boldPathComplex example34G) 1)) = 5 ∧
    Module.finrank ℝ (LinearMap.ker (omegaBoundary ℝ (boldPathComplex example34G) 1)) = 4 := by
  have hbd1 := finrank_pathHomology_succ (K := ℝ) (boldPathComplex example34G) 0
  have hrk1 := (omegaBoundary ℝ (boldPathComplex example34G) 1).finrank_range_add_finrank_ker
  have hH1 := finrank_boldPathHomology_example34G_succ 0
  have hr0 := finrank_range_and_ker_omegaBoundary_bold_example34G_zero.1
  have hΩ1 := finrank_omega_bold_example34G_one
  have hΩ2 := finrank_omega_bold_example34G_two ℝ
  change Module.finrank ℝ (boldPathHomology ℝ example34G 1) + _ + _ = _ at hbd1
  exact ⟨by linarith, by linarith⟩

/-- Exact image rank `4` and kernel rank `4` of $\partial : \Omega_3 \to \Omega_2$ on
$\mathfrak{B}(\mathrm{example34G})$ over $\mathbb{R}$. -/
theorem finrank_range_and_ker_omegaBoundary_bold_example34G_two :
    Module.finrank ℝ (LinearMap.range (omegaBoundary ℝ (boldPathComplex example34G) 2)) = 4 ∧
    Module.finrank ℝ (LinearMap.ker (omegaBoundary ℝ (boldPathComplex example34G) 2)) = 4 := by
  have hbd2 := finrank_pathHomology_succ (K := ℝ) (boldPathComplex example34G) 1
  have hrk2 := (omegaBoundary ℝ (boldPathComplex example34G) 2).finrank_range_add_finrank_ker
  have hH2 := finrank_boldPathHomology_example34G_succ 1
  have hr1 := finrank_range_and_ker_omegaBoundary_bold_example34G_one.1
  have hΩ2 := finrank_omega_bold_example34G_two ℝ
  have hΩ3 := finrank_omega_bold_example34G_add_three ℝ 0
  change Module.finrank ℝ (boldPathHomology ℝ example34G 2) + _ + _ = _ at hbd2
  exact ⟨by linarith, by linarith⟩

/-- Exact image rank `4` and kernel rank `4` of $\partial : \Omega_4 \to \Omega_3$ on
$\mathfrak{B}(\mathrm{example34G})$ over $\mathbb{R}$. -/
theorem finrank_range_and_ker_omegaBoundary_bold_example34G_three :
    Module.finrank ℝ (LinearMap.range (omegaBoundary ℝ (boldPathComplex example34G) 3)) = 4 ∧
    Module.finrank ℝ (LinearMap.ker (omegaBoundary ℝ (boldPathComplex example34G) 3)) = 4 := by
  have hbd3 := finrank_pathHomology_succ (K := ℝ) (boldPathComplex example34G) 2
  have hrk3 := (omegaBoundary ℝ (boldPathComplex example34G) 3).finrank_range_add_finrank_ker
  have hH3 := finrank_boldPathHomology_example34G_succ 2
  have hr2 := finrank_range_and_ker_omegaBoundary_bold_example34G_two.1
  have hΩ3 := finrank_omega_bold_example34G_add_three ℝ 0
  have hΩ4 := finrank_omega_bold_example34G_add_three ℝ 1
  change Module.finrank ℝ (boldPathHomology ℝ example34G 3) + _ + _ = _ at hbd3
  exact ⟨by linarith, by linarith⟩

end OmegaHigherAndRanks

end Papers.arxiv_2109_09842
