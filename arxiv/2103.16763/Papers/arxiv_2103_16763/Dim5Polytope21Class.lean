module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Papers.arxiv_2103_16763.CyclicFibers
public import Papers.arxiv_2103_16763.Defs
public import Papers.arxiv_2103_16763.Dim5UnitsRat

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed-$t$ Classification of $P^{(2,1)}(s, t)$ (`prop:522` Repaired & Erratum 2)

This module formalizes the fixed-$t$ classification of $5$-dimensional toric codes on
$P^{(2,1)}(s, t)$ from Section 4.2 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`):

* **`affineGLEquiv_polytope21_neg`**: unimodular reflection $\mathrm{diag}(-1, 1, 1)$
  mapping $P^{(2,1)}(s, t)$ onto $P^{(2,1)}(-s, t)$.
* **`isMonomialEquivalent_polytope21_left`**: repaired Proposition 4.2.2 showing that for
  $q \ge 5$ and $\gcd(s, t) = \gcd(s', t) = 1$, $C_{P^{(2,1)}(s, t)} \sim C_{P^{(2,1)}(s', t)}$
  if and only if $\gcd(|t|, q - 1) \mid (s - s')$ or $\gcd(|t|, q - 1) \mid (s + s')$.
* **`not_paper_prop_522_zmod13`**: Erratum 2 counterexample over $\mathbb{F}_{13}$ with
  $t = 8, s = 1, s' = 3$.
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

/-! ### 2. Fixed-$t$ classification of $P^{(2,1)}(s, t)$ (`prop:522` repaired & Erratum 2) -/

section FixedTPolytope21

/-- Unimodular sign symmetry: $\mathrm{diag}(-1, 1, 1) \in \mathrm{GL}(3, \mathbb{Z})$ maps
$P^{(2,1)}(s, t)$ onto $P^{(2,1)}(-s, t)$. -/
theorem affineGLEquiv_polytope21_neg (s t : ℤ) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ),
      polytope21Vertices (-s) t =
        (polytope21Vertices s t).image fun p ↦
          Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) p + v := by
  classical
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 0, 1, 0; 0, 0, 1]
  have h1 : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  let A : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨M, M, h1, h1⟩
  refine ⟨A, 0, ?_⟩
  have hp0 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 0] + 0 = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp1 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] + 0 = ![-1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp2 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 1] + 0 = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp3 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![-1, 0, 0] + 0 = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp4 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![s, t, 1] + 0 = ![-s, t, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  simp only [polytope21Vertices_def, Finset.image_insert, Finset.image_singleton,
    hp0, hp1, hp2, hp3, hp4]
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma isMonomialEquivalent_polytope21_of_dvd_sub (F : Type*) [Field F] [Fintype F]
    {s s' t : ℤ} (ht : t ≠ 0)
    (hdvd : ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) ∣ (s - s')) :
    IsMonomialEquivalent
      (toricCode F (polytope21Vertices s t))
      (toricCode F (polytope21Vertices s' t)) := by
  classical
  let q1 : ℤ := ((Fintype.card F - 1 : ℕ) : ℤ)
  have hbez : (Nat.gcd t.natAbs (Fintype.card F - 1) : ℤ) =
      (t.natAbs : ℤ) * Nat.gcdA t.natAbs (Fintype.card F - 1) +
        q1 * Nat.gcdB t.natAbs (Fintype.card F - 1) :=
    Nat.gcd_eq_gcd_ab t.natAbs (Fintype.card F - 1)
  obtain ⟨k, hk⟩ := hdvd
  let a₀ : ℤ := if 0 ≤ t then Nat.gcdA t.natAbs (Fintype.card F - 1)
    else -Nat.gcdA t.natAbs (Fintype.card F - 1)
  have ha₀t : t * a₀ = (t.natAbs : ℤ) * Nat.gcdA t.natAbs (Fintype.card F - 1) := by
    dsimp only [a₀]
    split_ifs with ht0
    · rw [Int.natAbs_of_nonneg ht0]
    · push Not at ht0
      rw [Int.ofNat_natAbs_of_nonpos ht0.le]
      ring
  let m : ℤ := -a₀ * k
  have hm_congr : ∀ x : Fˣ, x ^ (s + m * t) = x ^ s' := by
    intro x
    have hexp : s + m * t = s' + q1 * (k * Nat.gcdB t.natAbs (Fintype.card F - 1)) := by
      dsimp only [m]
      calc
        s + -a₀ * k * t = s - k * (t * a₀) := by ring
        _ = s - k * ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℤ) -
              q1 * Nat.gcdB t.natAbs (Fintype.card F - 1)) := by rw [ha₀t, hbez]; ring
        _ = s' + q1 * (k * Nat.gcdB t.natAbs (Fintype.card F - 1)) := by linear_combination hk
    rw [hexp, _root_.zpow_add, _root_.zpow_mul]
    have hxq1 : x ^ q1 = 1 := by
      dsimp only [q1]
      rw [_root_.zpow_natCast, ← Fintype.card_units]
      exact pow_card_eq_one
    rw [hxq1, one_zpow, mul_one]
  let e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ) :=
    { toFun := fun x ↦ ![x 0, x 0 ^ (-m) * x 1, x 2]
      invFun := fun y ↦ ![y 0, y 0 ^ m * y 1, y 2]
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · rfl
        · simp
        · rfl
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · rfl
        · simp
        · rfl }
  let u : (Fin 3 → Fˣ) → Fˣ := fun _ ↦ 1
  let mapPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun p ↦
    if p = ![s, t, 1] then ![s', t, 1] else p
  let invPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun q ↦
    if q = ![s', t, 1] then ![s, t, 1] else q
  have h0_1 : (![0, 0, 0] : Fin 3 → ℤ) ≠ ![s, t, 1] := fun h ↦ by
    have := congrFun h 2; simp at this
  have h1_1 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![s, t, 1] := fun h ↦ by
    have := congrFun h 2; simp at this
  have h001_1 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![s, t, 1] := fun h ↦ by
    have := congrFun h 1; simp at this; exact ht this.symm
  have hm1_1 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![s, t, 1] := fun h ↦ by
    have := congrFun h 2; simp at this
  have h0_2 : (![0, 0, 0] : Fin 3 → ℤ) ≠ ![s', t, 1] := fun h ↦ by
    have := congrFun h 2; simp at this
  have h1_2 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![s', t, 1] := fun h ↦ by
    have := congrFun h 2; simp at this
  have h001_2 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![s', t, 1] := fun h ↦ by
    have := congrFun h 1; simp at this; exact ht this.symm
  have hm1_2 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![s', t, 1] := fun h ↦ by
    have := congrFun h 2; simp at this
  have hinv_map : ∀ v : Fin 3 → ℤ,
      v = ![0, 0, 0] ∨ v = ![1, 0, 0] ∨ v = ![0, 0, 1] ∨ v = ![-1, 0, 0] ∨ v = ![s, t, 1] →
      invPt (mapPt v) = v := by
    rintro v (rfl | rfl | rfl | rfl | rfl)
    · simp only [mapPt, invPt, h0_1, h0_2, ite_false]
    · simp only [mapPt, invPt, h1_1, h1_2, ite_false]
    · simp only [mapPt, invPt, h001_1, h001_2, ite_false]
    · simp only [mapPt, invPt, hm1_1, hm1_2, ite_false]
    · simp only [mapPt, invPt, ite_true]
  have hmap_inv : ∀ v : Fin 3 → ℤ,
      v = ![0, 0, 0] ∨ v = ![1, 0, 0] ∨ v = ![0, 0, 1] ∨ v = ![-1, 0, 0] ∨ v = ![s', t, 1] →
      mapPt (invPt v) = v := by
    rintro v (rfl | rfl | rfl | rfl | rfl)
    · simp only [mapPt, invPt, h0_2, h0_1, ite_false]
    · simp only [mapPt, invPt, h1_2, h1_1, ite_false]
    · simp only [mapPt, invPt, h001_2, h001_1, ite_false]
    · simp only [mapPt, invPt, hm1_2, hm1_1, ite_false]
    · simp only [mapPt, invPt, ite_true]
  let σ : polytope21Vertices s t ≃ polytope21Vertices s' t :=
    { toFun := fun p ↦ ⟨mapPt p.1, by
        have hp := p.2
        simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        rcases hp with h | h | h | h | h <;> rw [h] <;>
          simp [mapPt, h0_1, h1_1, h001_1, hm1_1]⟩
      invFun := fun q ↦ ⟨invPt q.1, by
        have hq := q.2
        simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with h | h | h | h | h <;> rw [h] <;>
          simp [invPt, h0_2, h1_2, h001_2, hm1_2]⟩
      left_inv := fun p ↦
        Subtype.ext (hinv_map p.1 (by simpa [polytope21Vertices_def] using p.2))
      right_inv := fun q ↦
        Subtype.ext (hmap_inv q.1 (by simpa [polytope21Vertices_def] using q.2)) }
  refine isMonomialEquivalent_toricCode_of_row_equiv u e σ fun p x ↦ ?_
  have hp := p.2
  simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h | h | h | h | h
  · have hp_eq : p = ⟨![0, 0, 0], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
    subst hp_eq
    simp [u, σ, mapPt, h0_1, toricMonomialUnit_def, Fin.prod_univ_three]
  · have hp_eq : p = ⟨![1, 0, 0], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
    subst hp_eq
    simp [u, σ, mapPt, h1_1, e, toricMonomialUnit_def, Fin.prod_univ_three]
  · have hp_eq : p = ⟨![0, 0, 1], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
    subst hp_eq
    simp [u, σ, mapPt, h001_1, e, toricMonomialUnit_def, Fin.prod_univ_three]
  · have hp_eq : p = ⟨![-1, 0, 0], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
    subst hp_eq
    simp [u, σ, mapPt, hm1_1, e, toricMonomialUnit_def, Fin.prod_univ_three]
  · have hp_eq : p = ⟨![s, t, 1], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
    subst hp_eq
    have hx_eq : (x 0) ^ s * (x 0 ^ m * x 1) ^ t = (x 0) ^ s' * (x 1) ^ t := by
      rw [mul_zpow, ← _root_.zpow_mul, ← mul_assoc, ← _root_.zpow_add, hm_congr]
    have hσ_val : (σ ⟨![s, t, 1], by simp [polytope21Vertices_def]⟩).1 = ![s', t, 1] := by
      simp [σ, mapPt]
    rw [hσ_val]
    simp only [toricMonomial_def, toricMonomialUnit_def, Fin.prod_univ_three]
    change (u (e.symm x) : F) *
        ((e.symm x 0 ^ s * e.symm x 1 ^ t * e.symm x 2 ^ (1 : ℤ) : Fˣ) : F) =
      ((x 0 ^ s' * x 1 ^ t * x 2 ^ (1 : ℤ) : Fˣ) : F)
    have he0 : e.symm x 0 = x 0 := rfl
    have he1 : e.symm x 1 = x 0 ^ m * x 1 := rfl
    have he2 : e.symm x 2 = x 2 := rfl
    rw [he0, he1, he2, hx_eq]
    simp only [u, Units.val_one, one_mul]


/-- **Repaired Proposition 4.2.2 (`sec. 4.2`)**: over any finite field $F$ of cardinality
$q \ge 5$, for $t \ne 0$ and $\gcd(s, t) = \gcd(s', t) = 1$, the $5$-dimensional toric codes
$C_{P^{(2,1)}(s, t)}$ and $C_{P^{(2,1)}(s', t)}$ are monomially equivalent if and only if
$\gcd(|t|, q - 1) \mid (s - s')$ or $\gcd(|t|, q - 1) \mid (s + s')$.

The sign alternative $\gcd(|t|, q - 1) \mid (s + s')$ arises from the unimodular reflection
$\mathrm{diag}(-1, 1, 1) \in \mathrm{GL}(3, \mathbb{Z})$ mapping $P^{(2,1)}(s, t)$ onto
$P^{(2,1)}(-s, t)$ (`affineGLEquiv_polytope21_neg`). -/
theorem isMonomialEquivalent_polytope21_left (F : Type*) [Field F] [Fintype F]
    (hq : 5 ≤ Fintype.card F) {s s' t : ℤ} (ht : t ≠ 0)
    (hs : Nat.gcd s.natAbs t.natAbs = 1) (hs' : Nat.gcd s'.natAbs t.natAbs = 1) :
    IsMonomialEquivalent
      (toricCode F (polytope21Vertices s t))
      (toricCode F (polytope21Vertices s' t)) ↔
    ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) ∣ (s - s') ∨
      ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) ∣ (s + s') := by
  classical
  constructor
  · intro heq
    rw [isMonomialEquivalent_iff] at heq
    obtain ⟨u, e, hmap⟩ := heq
    let verts : Fin 5 → Fin 3 → ℤ :=
      ![ ![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 0, 1], ![s, t, 1] ]
    have hverts_mem : ∀ i : Fin 5, verts i ∈ polytope21Vertices s t := by
      intro i; fin_cases i <;> simp [verts, polytope21Vertices_def]
    have hcoeff : ∀ i : Fin 5, ∃ (a b c d f : F), ∀ y : Fin 3 → Fˣ,
        (u (e.symm y) : F) * toricMonomial F (verts i) (e.symm y) =
          a + b * (y 0 : F) + c * (y 0 : F)⁻¹ + d * (y 2 : F) +
            f * (((y 0) ^ s' * (y 1) ^ t * (y 2) : Fˣ) : F) := by
      intro i
      let p : polytope21Vertices s t := ⟨verts i, hverts_mem i⟩
      let w₁ : (Fin 3 → Fˣ) → F := toricPolyEval F (Pi.single p 1)
      have hw₁_mem : w₁ ∈ toricCode F (polytope21Vertices s t) :=
        (mem_toricCode_iff F).mpr ⟨Pi.single p 1, rfl⟩
      have hw₂_mem : monomialEquiv u e w₁ ∈ toricCode F (polytope21Vertices s' t) := by
        rw [← hmap]; exact ⟨w₁, hw₁_mem, rfl⟩
      obtain ⟨coeff, hcoeff_eq⟩ := (mem_toricCode_iff F).mp hw₂_mem
      let q₀ : polytope21Vertices s' t := ⟨![0, 0, 0], by simp [polytope21Vertices_def]⟩
      let q₁ : polytope21Vertices s' t := ⟨![1, 0, 0], by simp [polytope21Vertices_def]⟩
      let q₂ : polytope21Vertices s' t := ⟨![0, 0, 1], by simp [polytope21Vertices_def]⟩
      let q₃ : polytope21Vertices s' t := ⟨![-1, 0, 0], by simp [polytope21Vertices_def]⟩
      let q₄ : polytope21Vertices s' t := ⟨![s', t, 1], by simp [polytope21Vertices_def]⟩
      let a := coeff q₀
      let b := coeff q₁
      let d := coeff q₂
      let c := coeff q₃
      let f := coeff q₄
      refine ⟨a, b, c, d, f, fun y ↦ ?_⟩
      have hy := congrFun hcoeff_eq y
      simp only [monomialEquiv_apply] at hy
      have hw₁_val : w₁ (e.symm y) = toricMonomial F (verts i) (e.symm y) := by
        dsimp only [w₁]
        rw [toricPolyEval_apply, Finset.sum_eq_single p]
        · simp [p]
        · intro q _ hq; simp [Pi.single_eq_of_ne hq]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [← hw₁_val, ← hy, toricPolyEval_apply]
      have huniv_eq : (Finset.univ : Finset (polytope21Vertices s' t)) =
          {q₀, q₁, q₂, q₃, q₄} := by
        ext ⟨q, hq'⟩
        simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq'
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          true_iff]
        exact hq'
      have h01 : q₀ ∉ ({q₁, q₂, q₃, q₄} : Finset (polytope21Vertices s' t)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, q₀, q₁, q₂, q₃, q₄,
          not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact absurd (congrFun h 0) (by decide)
        · intro h; exact absurd (congrFun h 2) (by decide)
        · intro h; exact absurd (congrFun h 0) (by decide)
        · intro h; have h2 := congrFun h 2; simp at h2
      have h12 : q₁ ∉ ({q₂, q₃, q₄} : Finset (polytope21Vertices s' t)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, q₁, q₂, q₃, q₄,
          not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro h; exact absurd (congrFun h 0) (by decide)
        · intro h; exact absurd (congrFun h 0) (by decide)
        · intro h; have h2 := congrFun h 2; simp at h2
      have h23 : q₂ ∉ ({q₃, q₄} : Finset (polytope21Vertices s' t)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, q₂, q₃, q₄,
          not_or]
        refine ⟨?_, ?_⟩
        · intro h; exact absurd (congrFun h 2) (by decide)
        · intro h; have h1 := congrFun h 1; simp at h1; exact ht h1.symm
      have h34 : q₃ ≠ q₄ := by
        intro h; have h2 := congrFun (congrArg Subtype.val h) 2; simp [q₃, q₄] at h2
      rw [huniv_eq, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
        Finset.sum_pair h34]
      have hm0 : toricMonomial F q₀.1 y = 1 := by
        simp [q₀, toricMonomialUnit_def, Fin.prod_univ_three]
      have hm1 : toricMonomial F q₁.1 y = (y 0 : F) := by
        simp [q₁, toricMonomialUnit_def, Fin.prod_univ_three]
      have hm2 : toricMonomial F q₂.1 y = (y 2 : F) := by
        simp [q₂, toricMonomialUnit_def, Fin.prod_univ_three]
      have hm3 : toricMonomial F q₃.1 y = (y 0 : F)⁻¹ := by
        simp [q₃, toricMonomialUnit_def, Fin.prod_univ_three]
      have hm4 : toricMonomial F q₄.1 y = (((y 0) ^ s' * (y 1) ^ t * (y 2) : Fˣ) : F) := by
        simp [q₄, toricMonomialUnit_def, Fin.prod_univ_three, Units.val_mul, mul_assoc]
      rw [hm0, hm1, hm2, hm3, hm4]
      simp only [a, b, c, d, f]
      ring
    choose a b c d f hf using hcoeff
    let A : Fin 5 → Fˣ → F := fun i y₀ ↦ a i + b i * (y₀ : F) + c i * (y₀ : F)⁻¹
    let B : Fin 5 → Fˣ → Fˣ → F := fun i y₀ y₁ ↦
      d i + f i * (((y₀ ^ s' * y₁ ^ t : Fˣ) : F))
    have hP_eq : ∀ (i : Fin 5) (y : Fin 3 → Fˣ),
        (u (e.symm y) : F) * toricMonomial F (verts i) (e.symm y) =
          A i (y 0) + B i (y 0) (y 1) * (y 2 : F) := by
      intro i y
      have h := hf i y
      dsimp only [A, B]
      simp only [Units.val_mul] at h ⊢
      linear_combination h
    have hP_ne : ∀ (i : Fin 5) (y : Fin 3 → Fˣ),
        A i (y 0) + B i (y 0) (y 1) * (y 2 : F) ≠ 0 := by
      intro i y
      rw [← hP_eq i y]
      exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    have hA_or_B_zero : ∀ (i : Fin 5) (y₀ y₁ : Fˣ),
        A i y₀ = 0 ∨ B i y₀ y₁ = 0 := by
      intro i y₀ y₁
      by_contra hboth
      push Not at hboth
      let y₂ : Fˣ := Units.mk0 (-A i y₀ * (B i y₀ y₁)⁻¹)
        (mul_ne_zero (neg_ne_zero.mpr hboth.1) (inv_ne_zero hboth.2))
      apply hP_ne i ![y₀, y₁, y₂]
      change A i y₀ + B i y₀ y₁ * (-A i y₀ * (B i y₀ y₁)⁻¹) = 0
      field_simp [hboth.2]; ring
    have hA0_or_B0 : (∀ y₀ : Fˣ, A 0 y₀ = 0) ∨ (∀ y₀ y₁ : Fˣ, B 0 y₀ y₁ = 0) := by
      by_cases hB0 : ∀ y₀ y₁ : Fˣ, B 0 y₀ y₁ = 0
      · exact Or.inr hB0
      · left
        push Not at hB0
        obtain ⟨y₀', y₁', hB0_ne⟩ := hB0
        have hd0_or_f0 : d 0 ≠ 0 ∨ f 0 ≠ 0 := by
          by_contra h0; push Not at h0; simp [B, h0.1, h0.2] at hB0_ne
        have hA0_three : 3 ≤ (Finset.univ.filter fun y₀ : Fˣ ↦ A 0 y₀ = 0).card := by
          let BadY := Finset.univ.filter fun y₀ : Fˣ ↦ A 0 y₀ ≠ 0
          have hBadY_le1 : BadY.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro u₁ hu₁ u₂ hu₂
            simp only [BadY, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
            have hB1 : ∀ y₁ : Fˣ, B 0 u₁ y₁ = 0 := fun y₁ ↦ (hA_or_B_zero 0 u₁ y₁).resolve_left hu₁
            have hB2 : ∀ y₁ : Fˣ, B 0 u₂ y₁ = 0 := fun y₁ ↦ (hA_or_B_zero 0 u₂ y₁).resolve_left hu₂
            have hf0_ne : f 0 ≠ 0 := by
              intro hf0
              have := hB1 1
              simp only [B, hf0, zero_mul, add_zero] at this
              exact hd0_or_f0.elim (· this) (· hf0)
            have heq_zpow : u₁ ^ s' = u₂ ^ s' := by
              have h1 := hB1 1; have h2 := hB2 1
              dsimp only [B] at h1 h2
              rw [one_zpow, mul_one] at h1 h2
              have hval : (u₁ ^ s' : Fˣ).1 = (u₂ ^ s' : Fˣ).1 :=
                mul_left_cancel₀ hf0_ne (by linear_combination h1 - h2)
              exact Units.ext hval
            have hyt1 : ∀ y₁ : Fˣ, y₁ ^ t = 1 := by
              intro y₁
              have h1 := hB1 y₁; have h0 := hB1 1
              dsimp only [B] at h1 h0
              rw [one_zpow, mul_one] at h0
              have hval : ((u₁ ^ s' * y₁ ^ t : Fˣ) : F) = ((u₁ ^ s' : Fˣ) : F) :=
                mul_left_cancel₀ hf0_ne (by linear_combination h1 - h0)
              have h1' : u₁ ^ s' * y₁ ^ t = u₁ ^ s' * 1 := by rw [mul_one]; exact Units.ext hval
              exact mul_left_cancel h1'
            have hq1_dvd_t : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ t := by
              obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
              have hord : orderOf ξ = Fintype.card F - 1 := by
                rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card,
                  Fintype.card_units]
              rw [← hord]
              exact orderOf_dvd_iff_zpow_eq_one.mpr (hyt1 ξ)
            have hcop_s' : Nat.Coprime s'.natAbs (Fintype.card F - 1) := by
              rw [Nat.coprime_iff_gcd_eq_one]
              have hq1_dvd_tnat : (Fintype.card F - 1) ∣ t.natAbs := Int.natCast_dvd.mp hq1_dvd_t
              have h1 : Nat.gcd s'.natAbs (Fintype.card F - 1) ∣ Nat.gcd s'.natAbs t.natAbs :=
                Nat.dvd_gcd (Nat.gcd_dvd_left s'.natAbs (Fintype.card F - 1))
                  ((Nat.gcd_dvd_right s'.natAbs (Fintype.card F - 1)).trans hq1_dvd_tnat)
              rw [hs'] at h1
              exact Nat.eq_one_of_dvd_one h1
            have hbez := Nat.gcd_eq_gcd_ab s'.natAbs (Fintype.card F - 1)
            rw [Nat.coprime_iff_gcd_eq_one.mp hcop_s', Nat.cast_one] at hbez
            let c₀ : ℤ := if 0 ≤ s' then Nat.gcdA s'.natAbs (Fintype.card F - 1)
              else -Nat.gcdA s'.natAbs (Fintype.card F - 1)
            have hc₀s : s' * c₀ = (s'.natAbs : ℤ) * Nat.gcdA s'.natAbs (Fintype.card F - 1) := by
              dsimp only [c₀]; split_ifs with hs0
              · rw [Int.natAbs_of_nonneg hs0]
              · push Not at hs0; rw [Int.ofNat_natAbs_of_nonpos hs0.le]; ring
            have hpow_c0 : ∀ w : Fˣ, (w ^ s') ^ c₀ = w := by
              intro w
              rw [← _root_.zpow_mul, hc₀s,
                show (s'.natAbs : ℤ) * Nat.gcdA s'.natAbs (Fintype.card F - 1) =
                  1 - ((Fintype.card F - 1 : ℕ) : ℤ) * Nat.gcdB s'.natAbs (Fintype.card F - 1) by
                  linear_combination -hbez,
                _root_.zpow_sub, zpow_one, _root_.zpow_mul, _root_.zpow_natCast,
                ← Fintype.card_units, pow_card_eq_one, one_zpow, inv_one, mul_one]
            rw [← hpow_c0 u₁, ← hpow_c0 u₂, heq_zpow]
          have hcard_univ : 4 ≤ (Finset.univ : Finset Fˣ).card := by
            rw [Finset.card_univ, Fintype.card_units]; omega
          have hsplit : (Finset.univ.filter fun y₀ : Fˣ ↦ A 0 y₀ = 0).card + BadY.card =
              (Finset.univ : Finset Fˣ).card :=
            Finset.card_filter_add_card_filter_not (fun y₀ : Fˣ ↦ A 0 y₀ = 0)
          omega
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hA0_three
        rw [Finset.card_eq_three] at hS_card
        obtain ⟨y₁, y₂, y₃, h12, h13, h23, hS_eq⟩ := hS_card
        have hm1 : A 0 y₁ = 0 := (Finset.mem_filter.mp (hS_sub (by simp [hS_eq]))).2
        have hm2 : A 0 y₂ = 0 := (Finset.mem_filter.mp (hS_sub (by simp [hS_eq]))).2
        have hm3 : A 0 y₃ = 0 := (Finset.mem_filter.mp (hS_sub (by simp [hS_eq]))).2
        obtain ⟨ha0, hb0, hc0⟩ := laurent1_eq_zero_of_three_roots _ _ _ h12 h13 h23 hm1 hm2 hm3
        intro y₀; simp [A, ha0, hb0, hc0]
    have hprod12 : ∀ (y₀ y₁ : Fˣ),
        A 1 y₀ * A 2 y₀ = A 0 y₀ ^ 2 ∧
        B 1 y₀ y₁ * B 2 y₀ y₁ = B 0 y₀ y₁ ^ 2 ∧
        A 1 y₀ * B 2 y₀ y₁ + A 2 y₀ * B 1 y₀ y₁ = 2 * A 0 y₀ * B 0 y₀ y₁ := by
      intro y₀ y₁
      have hquad : ∀ y₂ : Fˣ,
          (A 1 y₀ * A 2 y₀ - A 0 y₀ ^ 2) +
          (A 1 y₀ * B 2 y₀ y₁ + A 2 y₀ * B 1 y₀ y₁ - 2 * A 0 y₀ * B 0 y₀ y₁) * (y₂ : F) +
          (B 1 y₀ y₁ * B 2 y₀ y₁ - B 0 y₀ y₁ ^ 2) * (y₂ : F) ^ 2 = 0 := by
        intro y₂
        let y : Fin 3 → Fˣ := ![y₀, y₁, y₂]
        have he1 := hP_eq 1 y
        have he2 := hP_eq 2 y
        have he0 := hP_eq 0 y
        have hm12 : toricMonomial F (verts 1) (e.symm y) * toricMonomial F (verts 2) (e.symm y) =
            toricMonomial F (verts 0) (e.symm y) ^ 2 := by
          simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
        have hmul : (A 1 y₀ + B 1 y₀ y₁ * (y₂ : F)) * (A 2 y₀ + B 2 y₀ y₁ * (y₂ : F)) =
            (A 0 y₀ + B 0 y₀ y₁ * (y₂ : F)) ^ 2 := by
          have hy0 : y 0 = y₀ := rfl
          have hy1 : y 1 = y₁ := rfl
          have hy2 : y 2 = y₂ := rfl
          rw [← hy0, ← hy1, ← hy2, ← he1, ← he2, ← he0]
          calc
            ((u (e.symm y) : F) * toricMonomial F (verts 1) (e.symm y)) *
                ((u (e.symm y) : F) * toricMonomial F (verts 2) (e.symm y))
                = (u (e.symm y) : F) ^ 2 *
                    (toricMonomial F (verts 1) (e.symm y) *
                      toricMonomial F (verts 2) (e.symm y)) := by ring
            _ = (u (e.symm y) : F) ^ 2 * toricMonomial F (verts 0) (e.symm y) ^ 2 := by rw [hm12]
            _ = ((u (e.symm y) : F) * toricMonomial F (verts 0) (e.symm y)) ^ 2 := by ring
        linear_combination hmul
      obtain ⟨z₁, z₂, z₃, h12, h13, h23⟩ := exists_three_units (by omega : 4 ≤ Fintype.card F)
      have h_laurent : ∀ z : Fˣ,
          (A 1 y₀ * B 2 y₀ y₁ + A 2 y₀ * B 1 y₀ y₁ - 2 * A 0 y₀ * B 0 y₀ y₁) +
          (B 1 y₀ y₁ * B 2 y₀ y₁ - B 0 y₀ y₁ ^ 2) * (z : F) +
          (A 1 y₀ * A 2 y₀ - A 0 y₀ ^ 2) * (z : F)⁻¹ = 0 := by
        intro z
        have h1 := congrArg (· * (z : F)⁻¹) (hquad z)
        rw [zero_mul] at h1
        have hz : (z : F) * (z : F)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero z)
        have hz_sq : (z : F) ^ 2 * (z : F)⁻¹ = (z : F) := by
          rw [sq, mul_assoc, hz, mul_one]
        linear_combination h1 -
          (A 1 y₀ * B 2 y₀ y₁ + A 2 y₀ * B 1 y₀ y₁ - 2 * A 0 y₀ * B 0 y₀ y₁) * hz -
          (B 1 y₀ y₁ * B 2 y₀ y₁ - B 0 y₀ y₁ ^ 2) * hz_sq
      obtain ⟨hc_lin, hc_quad, hc_const⟩ :=
        laurent1_eq_zero_of_three_roots _ _ _ h12 h13 h23
          (h_laurent z₁) (h_laurent z₂) (h_laurent z₃)
      exact ⟨sub_eq_zero.mp hc_const, sub_eq_zero.mp hc_quad, sub_eq_zero.mp hc_lin⟩
    rcases hA0_or_B0 with hA0_zero | hB0_zero
    · -- Case 1 (`A 0 ≡ 0`): impossible by dimension count (`3 > 2`).
      exfalso
      have hA12_zero : ∀ y₀ : Fˣ, A 1 y₀ = 0 ∧ A 2 y₀ = 0 := by
        intro y₀
        obtain ⟨h1, h2, h3⟩ := hprod12 y₀ 1
        rw [hA0_zero y₀] at h1 h3
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_eq_zero,
          mul_zero, zero_mul] at h1 h3
        have hB0_ne : B 0 y₀ 1 ≠ 0 := by
          have h0 := hP_ne 0 ![y₀, 1, 1]
          change A 0 y₀ + B 0 y₀ 1 * (1 : F) ≠ 0 at h0
          rw [hA0_zero y₀, zero_add, mul_one] at h0
          exact h0
        have hB12_ne : B 1 y₀ 1 ≠ 0 ∧ B 2 y₀ 1 ≠ 0 := by
          have hprod_ne : B 1 y₀ 1 * B 2 y₀ 1 ≠ 0 := by
            rw [h2]; exact pow_ne_zero 2 hB0_ne
          exact mul_ne_zero_iff.mp hprod_ne
        rcases h1 with hA1 | hA2
        · refine ⟨hA1, ?_⟩
          rw [hA1, zero_mul, zero_add] at h3
          exact (mul_eq_zero.mp h3).resolve_right hB12_ne.1
        · refine ⟨?_, hA2⟩
          rw [hA2, zero_mul, add_zero] at h3
          exact (mul_eq_zero.mp h3).resolve_right hB12_ne.2
      -- Thus `a i = b i = c i = 0` for `i = 0, 1, 2`.
      have habc0 : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), a i = 0 ∧ b i = 0 ∧ c i = 0 := by
        intro i hi
        obtain ⟨z₁, z₂, z₃, h12, h13, h23⟩ := exists_three_units (by omega : 4 ≤ Fintype.card F)
        have hAi : ∀ y₀ : Fˣ, A i y₀ = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · exact hA0_zero
          · exact fun y₀ ↦ (hA12_zero y₀).1
          · exact fun y₀ ↦ (hA12_zero y₀).2
        exact laurent1_eq_zero_of_three_roots _ _ _ h12 h13 h23 (hAi z₁) (hAi z₂) (hAi z₃)
      obtain ⟨ha0, hb0, hc0⟩ := habc0 0 (by simp)
      obtain ⟨ha1, hb1, hc1⟩ := habc0 1 (by simp)
      obtain ⟨ha2, hb2, hc2⟩ := habc0 2 (by simp)
      let α₀ : F := d 1 * f 2 - d 2 * f 1
      let α₁ : F := d 2 * f 0 - d 0 * f 2
      let α₂ : F := d 0 * f 1 - d 1 * f 0
      have hlin_rel : ∃ (β₀ β₁ β₂ : F), (β₀ ≠ 0 ∨ β₁ ≠ 0 ∨ β₂ ≠ 0) ∧
          β₀ * d 0 + β₁ * d 1 + β₂ * d 2 = 0 ∧
          β₀ * f 0 + β₁ * f 1 + β₂ * f 2 = 0 := by
        by_cases hall : α₀ = 0 ∧ α₁ = 0 ∧ α₂ = 0
        · by_cases hd0 : d 0 = 0
          · have hf0 : f 0 ≠ 0 := fun h ↦ by
              have := hP_ne 0 ![1, 1, 1]; simp [A, B, ha0, hb0, hc0, hd0, h] at this
            refine ⟨-(f 1 * (f 0)⁻¹), 1, 0, Or.inr (Or.inl one_ne_zero), ?_, ?_⟩
            · have h2 : d 1 * f 0 = 0 := by
                have := sub_eq_zero.mp hall.2.2
                rw [hd0, zero_mul] at this
                exact this.symm
              rw [(mul_eq_zero.mp h2).resolve_right hf0]; simp [hd0]
            · simp only [zero_mul, add_zero, one_mul]; field_simp [hf0]; ring
          · refine ⟨-(d 1 * (d 0)⁻¹), 1, 0, Or.inr (Or.inl one_ne_zero), ?_, ?_⟩
            · simp only [zero_mul, add_zero, one_mul]; field_simp [hd0]; ring
            · have h2 : d 0 * f 1 = d 1 * f 0 := sub_eq_zero.mp hall.2.2
              simp only [zero_mul, add_zero, one_mul]
              field_simp [hd0]; linear_combination h2
        · refine ⟨α₀, α₁, α₂, by tauto, ?_, ?_⟩
          · dsimp only [α₀, α₁, α₂]; ring
          · dsimp only [α₀, α₁, α₂]; ring
      obtain ⟨β₀, β₁, β₂, hβ_ne, hβd, hβf⟩ := hlin_rel
      obtain ⟨x₁, x₂, x₃, h12, h13, h23⟩ := exists_three_units (by omega : 4 ≤ Fintype.card F)
      have hroot : ∀ x₀ : Fˣ, β₀ + β₁ * (x₀ : F) + β₂ * (x₀ : F)⁻¹ = 0 := by
        intro x₀
        let y := e ![x₀, 1, 1]
        have hy_inv : e.symm y = ![x₀, 1, 1] := e.symm_apply_apply _
        have hsum0 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 5)),
            (![β₀, β₁, β₂, 0, 0] i) * (A i (y 0) + B i (y 0) (y 1) * (y 2 : F)) = 0 := by
          have ha_i : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), A i (y 0) = 0 := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl <;> simp [A, ha0, hb0, hc0, ha1, hb1, hc1, ha2, hb2, hc2]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          have hv0 : (![β₀, β₁, β₂, 0, 0] : Fin 5 → F) 0 = β₀ := rfl
          have hv1 : (![β₀, β₁, β₂, 0, 0] : Fin 5 → F) 1 = β₁ := rfl
          have hv2 : (![β₀, β₁, β₂, 0, 0] : Fin 5 → F) 2 = β₂ := rfl
          rw [hv0, hv1, hv2, ha_i 0 (by simp), ha_i 1 (by simp), ha_i 2 (by simp)]
          dsimp only [B]
          linear_combination ((y 2 : F)) * hβd +
            (((y 0) ^ s' * (y 1) ^ t : Fˣ) : F) * (y 2 : F) * hβf
        have hsum_x : (u ![x₀, 1, 1] : F) * (β₀ + β₁ * (x₀ : F) + β₂ * (x₀ : F)⁻¹) = 0 := by
          have h0 := hP_eq 0 y; have h1 := hP_eq 1 y; have h2 := hP_eq 2 y
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton] at hsum0
          have hv0 : (![β₀, β₁, β₂, 0, 0] : Fin 5 → F) 0 = β₀ := rfl
          have hv1 : (![β₀, β₁, β₂, 0, 0] : Fin 5 → F) 1 = β₁ := rfl
          have hv2 : (![β₀, β₁, β₂, 0, 0] : Fin 5 → F) 2 = β₂ := rfl
          rw [hv0, hv1, hv2, ← h0, ← h1, ← h2, hy_inv] at hsum0
          have hm0 : toricMonomial F (verts 0) ![x₀, 1, 1] = 1 := by
            simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
          have hm1 : toricMonomial F (verts 1) ![x₀, 1, 1] = (x₀ : F) := by
            simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
          have hm2 : toricMonomial F (verts 2) ![x₀, 1, 1] = (x₀ : F)⁻¹ := by
            simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
          rw [hm0, hm1, hm2] at hsum0
          linear_combination hsum0
        exact (mul_eq_zero.mp hsum_x).resolve_left (Units.ne_zero _)
      obtain ⟨h0, h1, h2⟩ :=
        laurent1_eq_zero_of_three_roots _ _ _ h12 h13 h23 (hroot x₁) (hroot x₂) (hroot x₃)
      exact absurd (⟨h0, h1, h2⟩ : β₀ = 0 ∧ β₁ = 0 ∧ β₂ = 0) (by tauto)
    · -- Case 2 (`B 0 ≡ 0`): the main case!
      have hA0_ne : ∀ y₀ : Fˣ, A 0 y₀ ≠ 0 := by
        intro y₀
        have := hP_ne 0 ![y₀, 1, 1]
        simpa [hB0_zero y₀ 1] using this
      have hA1_ne : ∀ y₀ : Fˣ, A 1 y₀ ≠ 0 := by
        intro y₀ h0
        have h := (hprod12 y₀ 1).1
        rw [h0, zero_mul] at h
        exact pow_ne_zero 2 (hA0_ne y₀) h.symm
      have hB12_zero : ∀ y₀ y₁ : Fˣ, B 1 y₀ y₁ = 0 ∧ B 2 y₀ y₁ = 0 := by
        intro y₀ y₁
        obtain ⟨_, h2, h3⟩ := hprod12 y₀ y₁
        rw [hB0_zero y₀ y₁] at h2 h3
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_eq_zero,
          mul_zero] at h2 h3
        have hA2_ne : A 2 y₀ ≠ 0 := by
          intro h0
          have h := (hprod12 y₀ 1).1
          rw [h0, mul_zero] at h
          exact pow_ne_zero 2 (hA0_ne y₀) h.symm
        rcases h2 with hB1 | hB2
        · refine ⟨hB1, ?_⟩
          rw [hB1, mul_zero, add_zero] at h3
          exact (mul_eq_zero.mp h3).resolve_left (hA1_ne y₀)
        · refine ⟨?_, hB2⟩
          rw [hB2, mul_zero, zero_add] at h3
          exact (mul_eq_zero.mp h3).resolve_left hA2_ne
      let φ : Fˣ → Fˣ := fun y₀ ↦
        Units.mk0 (A 1 y₀ / A 0 y₀) (div_ne_zero (hA1_ne y₀) (hA0_ne y₀))
      have he_fst : ∀ y : Fin 3 → Fˣ, e.symm y 0 = φ (y 0) := by
        intro y
        apply Units.ext
        dsimp only [φ, Units.val_mk0]
        rw [eq_div_iff (hA0_ne (y 0))]
        have h0 := hP_eq 0 y
        have h1 := hP_eq 1 y
        rw [hB0_zero (y 0) (y 1), zero_mul, add_zero] at h0
        rw [(hB12_zero (y 0) (y 1)).1, zero_mul, add_zero] at h1
        have hm0 : toricMonomial F (verts 0) (e.symm y) = 1 := by
          simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
        have hm1 : toricMonomial F (verts 1) (e.symm y) = (e.symm y 0 : F) := by
          simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
        rw [hm0, mul_one] at h0
        rw [hm1] at h1
        rw [← h0, ← h1]
        ring
      have hφ_surj : Function.Surjective φ := by
        intro x₀
        let y := e ![x₀, 1, 1]
        refine ⟨y 0, ?_⟩
        rw [← he_fst y, e.symm_apply_apply]
        rfl
      have hφ_bij : Function.Bijective φ :=
        (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, rfl⟩
      have hA34_zero : ∀ i ∈ ({3, 4} : Finset (Fin 5)), ∀ y₀ : Fˣ, A i y₀ = 0 := by
        intro i hi y₀
        by_contra hAi_ne
        have hBi_zero : ∀ y₁ : Fˣ, B i y₀ y₁ = 0 := fun y₁ ↦
          (hA_or_B_zero i y₀ y₁).resolve_left hAi_ne
        let f_slice : Fˣ × Fˣ → Fˣ × Fˣ := fun y₁₂ ↦
          let x := e.symm ![y₀, y₁₂.1, y₁₂.2]
          if i = 3 then (x 1, x 2) else (x 1, x 1 ^ t * x 2)
        have hf_inj : Function.Injective f_slice := by
          intro p₁ p₂ hp
          dsimp only [f_slice] at hp
          split_ifs at hp with hi3
          · have hx0 : e.symm ![y₀, p₁.1, p₁.2] 0 = e.symm ![y₀, p₂.1, p₂.2] 0 := by
              rw [he_fst ![y₀, p₁.1, p₁.2], he_fst ![y₀, p₂.1, p₂.2]]
              rfl
            have hx1 : e.symm ![y₀, p₁.1, p₁.2] 1 = e.symm ![y₀, p₂.1, p₂.2] 1 := (Prod.mk.inj hp).1
            have hx2 : e.symm ![y₀, p₁.1, p₁.2] 2 = e.symm ![y₀, p₂.1, p₂.2] 2 := (Prod.mk.inj hp).2
            have heq_x : e.symm ![y₀, p₁.1, p₁.2] = e.symm ![y₀, p₂.1, p₂.2] := by
              ext k; fin_cases k <;> simp [hx0, hx1, hx2]
            have heq_y := e.symm.injective heq_x
            exact Prod.ext (congrFun heq_y 1) (congrFun heq_y 2)
          · have hx0 : e.symm ![y₀, p₁.1, p₁.2] 0 = e.symm ![y₀, p₂.1, p₂.2] 0 := by
              rw [he_fst ![y₀, p₁.1, p₁.2], he_fst ![y₀, p₂.1, p₂.2]]
              rfl
            have hx1 : e.symm ![y₀, p₁.1, p₁.2] 1 = e.symm ![y₀, p₂.1, p₂.2] 1 := (Prod.mk.inj hp).1
            have hx12 : e.symm ![y₀, p₁.1, p₁.2] 1 ^ t * e.symm ![y₀, p₁.1, p₁.2] 2 =
                e.symm ![y₀, p₂.1, p₂.2] 1 ^ t * e.symm ![y₀, p₂.1, p₂.2] 2 := (Prod.mk.inj hp).2
            rw [hx1] at hx12
            have hx2 : e.symm ![y₀, p₁.1, p₁.2] 2 = e.symm ![y₀, p₂.1, p₂.2] 2 :=
              mul_left_cancel hx12
            have heq_x : e.symm ![y₀, p₁.1, p₁.2] = e.symm ![y₀, p₂.1, p₂.2] := by
              ext k; fin_cases k <;> simp [hx0, hx1, hx2]
            have heq_y := e.symm.injective heq_x
            exact Prod.ext (congrFun heq_y 1) (congrFun heq_y 2)
        have hconst_snd : ∀ p₁ p₂ : Fˣ × Fˣ, (f_slice p₁).2 = (f_slice p₂).2 := by
          intro p₁ p₂
          have heval : ∀ p : Fˣ × Fˣ, ((f_slice p).2 : F) =
              if i = 3 then A i y₀ / A 0 y₀ else (A i y₀ / A 0 y₀) * ((φ y₀) ^ (-s) : Fˣ) := by
            intro p
            let y : Fin 3 → Fˣ := ![y₀, p.1, p.2]
            have h0 := hP_eq 0 y
            have hi_eq := hP_eq i y
            have hy0 : y 0 = y₀ := rfl
            rw [hy0] at h0 hi_eq
            rw [hB0_zero y₀ (y 1), zero_mul, add_zero] at h0
            rw [hBi_zero (y 1), zero_mul, add_zero] at hi_eq
            have hm0 : toricMonomial F (verts 0) (e.symm y) = 1 := by
              simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
            rw [hm0, mul_one] at h0
            dsimp only [f_slice]
            split_ifs with hi3
            · subst hi3
              have hm3 : toricMonomial F (verts 3) (e.symm y) = (e.symm y 2 : F) := by
                simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
              rw [hm3] at hi_eq
              rw [eq_div_iff (hA0_ne y₀), ← h0, ← hi_eq]; ring
            · have hi4 : i = 4 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl
                · exact absurd rfl hi3
                · rfl
              subst hi4
              have hm4 : toricMonomial F (verts 4) (e.symm y) =
                  ((e.symm y 0 ^ s * e.symm y 1 ^ t * e.symm y 2 : Fˣ) : F) := by
                simp [verts, toricMonomialUnit_def, Fin.prod_univ_three, Units.val_mul,
                  mul_assoc]
              rw [hm4, he_fst y] at hi_eq
              rw [hy0] at hi_eq
              change ((e.symm y 1 ^ t * e.symm y 2 : Fˣ) : F) =
                (A 4 y₀ / A 0 y₀) * ((φ y₀) ^ (-s) : Fˣ)
              have hrel_s : (u (e.symm y) : F) * ((φ y₀ ^ s : Fˣ) : F) *
                  ((e.symm y 1 ^ t * e.symm y 2 : Fˣ) : F) = A 4 y₀ := by
                rw [← hi_eq]; simp only [Units.val_mul]; ring
              rw [h0] at hrel_s
              have hmul : A 0 y₀ * ((e.symm y 1 ^ t * e.symm y 2 : Fˣ) : F) =
                  A 4 y₀ * ((φ y₀ ^ (-s) : Fˣ) : F) := by
                calc
                  A 0 y₀ * ((e.symm y 1 ^ t * e.symm y 2 : Fˣ) : F)
                      = (A 0 y₀ * ((φ y₀ ^ s : Fˣ) : F) *
                          ((e.symm y 1 ^ t * e.symm y 2 : Fˣ) : F)) *
                          ((φ y₀ ^ (-s) : Fˣ) : F) := by
                        rw [mul_right_comm (A 0 y₀ * ((φ y₀ ^ s : Fˣ) : F)), mul_assoc (A 0 y₀),
                          ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
                          Units.val_one, mul_one]
                  _ = A 4 y₀ * ((φ y₀ ^ (-s) : Fˣ) : F) := by rw [hrel_s]
              rw [div_mul_eq_mul_div, eq_div_iff (hA0_ne y₀), mul_comm]; exact hmul
          apply Units.ext
          rw [heval p₁, heval p₂]
        let g_inj : Fˣ × Fˣ → Fˣ := fun p ↦ (f_slice p).1
        have hg_inj : Function.Injective g_inj := fun p₁ p₂ h ↦
          hf_inj (Prod.ext h (hconst_snd p₁ p₂))
        have hle := Fintype.card_le_of_injective g_inj hg_inj
        rw [Fintype.card_prod, Fintype.card_units] at hle
        nlinarith [show 4 ≤ Fintype.card F - 1 by omega]
      have hB3_ne : ∀ w : Fˣ, d 3 + f 3 * (w : F) ≠ 0 := by
        intro w
        obtain ⟨y₀, y₁, hy⟩ := bezout_zpow_surjective hs' w
        have h := hP_ne 3 ![y₀, y₁, 1]
        change A 3 y₀ + B 3 y₀ y₁ * (1 : F) ≠ 0 at h
        rw [hA34_zero 3 (by simp) y₀, zero_add, mul_one] at h
        dsimp only [B] at h
        rw [hy] at h
        exact h
      have hB4_ne : ∀ w : Fˣ, d 4 + f 4 * (w : F) ≠ 0 := by
        intro w
        obtain ⟨y₀, y₁, hy⟩ := bezout_zpow_surjective hs' w
        have h := hP_ne 4 ![y₀, y₁, 1]
        change A 4 y₀ + B 4 y₀ y₁ * (1 : F) ≠ 0 at h
        rw [hA34_zero 4 (by simp) y₀, zero_add, mul_one] at h
        dsimp only [B] at h
        rw [hy] at h
        exact h
      have hratio34 : ∀ (y₀ y₁ : Fˣ),
          (d 4 + f 4 * (((y₀ ^ s' * y₁ ^ t : Fˣ) : F))) /
            (d 3 + f 3 * (((y₀ ^ s' * y₁ ^ t : Fˣ) : F))) =
          ((φ y₀ ^ s : Fˣ) : F) * ((e.symm ![y₀, y₁, 1] 1 ^ t : Fˣ) : F) := by
        intro y₀ y₁
        let y : Fin 3 → Fˣ := ![y₀, y₁, 1]
        have h0 := hP_eq 0 y
        have h3 := hP_eq 3 y
        have h4 := hP_eq 4 y
        rw [hB0_zero (y 0) (y 1), zero_mul, add_zero] at h0
        rw [hA34_zero 3 (by simp) (y 0), zero_add] at h3
        rw [hA34_zero 4 (by simp) (y 0), zero_add] at h4
        have hm0 : toricMonomial F (verts 0) (e.symm y) = 1 := by
          simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
        have hm3 : toricMonomial F (verts 3) (e.symm y) = (e.symm y 2 : F) := by
          simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
        have hm4 : toricMonomial F (verts 4) (e.symm y) =
            ((e.symm y 0 ^ s * e.symm y 1 ^ t * e.symm y 2 : Fˣ) : F) := by
          simp [verts, toricMonomialUnit_def, Fin.prod_univ_three, Units.val_mul,
            mul_assoc]
        rw [hm0, mul_one] at h0
        rw [hm3] at h3
        rw [hm4, he_fst y] at h4
        have hy0 : y 0 = y₀ := rfl
        have hy1 : y 1 = y₁ := rfl
        have hy2 : (y 2 : F) = 1 := rfl
        rw [hy0, hy1, hy2, mul_one] at h3 h4
        have h3_ne : B 3 y₀ y₁ ≠ 0 := by
          dsimp only [B]; exact hB3_ne (y₀ ^ s' * y₁ ^ t)
        rw [div_eq_iff h3_ne]
        apply Eq.symm
        calc
          ((φ y₀ ^ s : Fˣ) : F) * ((e.symm ![y₀, y₁, 1] 1 ^ t : Fˣ) : F) * B 3 y₀ y₁
              = ((φ y₀ ^ s : Fˣ) : F) * ((e.symm y 1 ^ t : Fˣ) : F) *
                  ((u (e.symm y) : F) * (e.symm y 2 : F)) := by rw [h3]
          _ = (u (e.symm y) : F) * ((φ y₀ ^ s : Fˣ) : F) * ((e.symm y 1 ^ t : Fˣ) : F) *
                (e.symm y 2 : F) := by ring
          _ = B 4 y₀ y₁ := by simpa [Units.val_mul, mul_assoc] using h4
      by_cases h5_small : Fintype.card F = 5 ∧ Nat.gcd t.natAbs (Fintype.card F - 1) ≤ 2
      · left
        have hg_pos : 0 < Nat.gcd t.natAbs (Fintype.card F - 1) :=
          Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ht)
        have hg_le2 := h5_small.2
        have hg12 : Nat.gcd t.natAbs (Fintype.card F - 1) = 1 ∨
            Nat.gcd t.natAbs (Fintype.card F - 1) = 2 := by omega
        rcases hg12 with hg1 | hg2
        · rw [hg1]; exact one_dvd _
        · rw [hg2]
          have h2t : 2 ∣ t.natAbs := hg2 ▸ Nat.gcd_dvd_left t.natAbs (Fintype.card F - 1)
          have h2s : ¬ (2 ∣ s.natAbs) := fun h2s ↦ by
            have hd := Nat.dvd_gcd h2s h2t
            rw [hs] at hd; omega
          have h2s' : ¬ (2 ∣ s'.natAbs) := fun h2s' ↦ by
            have hd := Nat.dvd_gcd h2s' h2t
            rw [hs'] at hd; omega
          refine ⟨(s - s') / 2, ?_⟩
          omega
      · obtain ⟨lam, eps1, heps1, hφ_mon⟩ :
            ∃ (lam : Fˣ) (eps1 : ℤ), (eps1 = 1 ∨ eps1 = -1) ∧
              ∀ y₀ : Fˣ, (φ y₀ : F) = (lam : F) * ((y₀ ^ eps1 : Fˣ) : F) := by
          rcases eq_or_lt_of_le hq with hq5 | hq6
          · have hcard4 : Fintype.card F - 1 = 4 := by omega
            have hg_pos : 0 < Nat.gcd t.natAbs (Fintype.card F - 1) :=
              Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ht)
            have hg_gt2 : 2 < Nat.gcd t.natAbs (Fintype.card F - 1) := by
              by_contra hle; exact h5_small ⟨hq5.symm, by omega⟩
            have hg_dvd4 : Nat.gcd t.natAbs (Fintype.card F - 1) ∣ 4 :=
              hcard4 ▸ Nat.gcd_dvd_right t.natAbs (Fintype.card F - 1)
            have hg_le4 : Nat.gcd t.natAbs (Fintype.card F - 1) ≤ 4 :=
              Nat.le_of_dvd (by decide) hg_dvd4
            have hg4 : Nat.gcd t.natAbs (Fintype.card F - 1) = 4 := by
              generalize Nat.gcd t.natAbs (Fintype.card F - 1) = g at hg_pos hg_gt2 hg_dvd4 hg_le4
              interval_cases g <;> omega
            have h4_dvd_t : (4 : ℤ) ∣ t := by
              have h1 : (4 : ℕ) ∣ t.natAbs := hg4 ▸ Nat.gcd_dvd_left t.natAbs (Fintype.card F - 1)
              exact Int.natCast_dvd.mpr h1
            have h2_dvd_t : (2 : ℤ) ∣ t := dvd_trans (by decide : (2 : ℤ) ∣ 4) h4_dvd_t
            have hpow4 : ∀ w : Fˣ, w ^ (4 : ℤ) = 1 := fun w ↦ by
              rw [show (4 : ℤ) = ((Fintype.card F - 1 : ℕ) : ℤ) by omega,
                _root_.zpow_natCast, ← Fintype.card_units, pow_card_eq_one]
            have hpowt : ∀ w : Fˣ, w ^ t = 1 := fun w ↦ by
              obtain ⟨c, hc⟩ := h4_dvd_t
              rw [hc, _root_.zpow_mul, hpow4, one_zpow]
            have h2s : ¬ (2 ∣ s.natAbs) := fun h2s ↦ by
              have hd := Nat.dvd_gcd h2s (Int.natCast_dvd.mp h2_dvd_t)
              rw [hs] at hd; omega
            have h2s' : ¬ (2 ∣ s'.natAbs) := fun h2s' ↦ by
              have hd := Nat.dvd_gcd h2s' (Int.natCast_dvd.mp h2_dvd_t)
              rw [hs'] at hd; omega
            let eps_s : ℤ := if s % 4 = 1 then 1 else -1
            let eps_s' : ℤ := if s' % 4 = 1 then 1 else -1
            have heps_s_cases : eps_s = 1 ∨ eps_s = -1 := by
              dsimp only [eps_s]; split_ifs <;> simp
            have heps_s'_cases : eps_s' = 1 ∨ eps_s' = -1 := by
              dsimp only [eps_s']; split_ifs <;> simp
            have hpow_s : ∀ w : Fˣ, w ^ s = w ^ eps_s := fun w ↦ by
              have hs_mod : ∃ q₀ : ℤ, s = 4 * q₀ + eps_s := by
                dsimp only [eps_s]; refine ⟨(s - if s % 4 = 1 then 1 else -1) / 4, ?_⟩
                split_ifs <;> omega
              obtain ⟨q₀, hq₀⟩ := hs_mod
              rw [hq₀, _root_.zpow_add, _root_.zpow_mul, hpow4, one_zpow, one_mul]
            have hpow_s' : ∀ w : Fˣ, w ^ s' = w ^ eps_s' := fun w ↦ by
              have hs'_mod : ∃ q₀ : ℤ, s' = 4 * q₀ + eps_s' := by
                dsimp only [eps_s']; refine ⟨(s' - if s' % 4 = 1 then 1 else -1) / 4, ?_⟩
                split_ifs <;> omega
              obtain ⟨q₀, hq₀⟩ := hs'_mod
              rw [hq₀, _root_.zpow_add, _root_.zpow_mul, hpow4, one_zpow, one_mul]
            have hinv_eps_s : ∀ w : Fˣ, (w ^ eps_s) ^ eps_s = w := fun w ↦ by
              rw [← _root_.zpow_mul]
              rcases heps_s_cases with h | h <;> simp [h]
            have hinv_eps_s' : ∀ w : Fˣ, (w ^ eps_s') ^ eps_s' = w := fun w ↦ by
              rw [← _root_.zpow_mul]
              rcases heps_s'_cases with h | h <;> simp [h]
            have hmob_eq : ∀ y₀ : Fˣ,
                (d 4 + f 4 * ((y₀ ^ eps_s' : Fˣ) : F)) /
                  (d 3 + f 3 * ((y₀ ^ eps_s' : Fˣ) : F)) =
                ((φ y₀ ^ eps_s : Fˣ) : F) := fun y₀ ↦ by
              have hr := hratio34 y₀ 1
              rw [one_zpow, mul_one, hpowt _, Units.val_one, mul_one, hpow_s', hpow_s] at hr
              exact hr
            have hnonconst : ∃ w₁ w₂ : Fˣ,
                (d 4 + f 4 * (w₁ : F)) / (d 3 + f 3 * (w₁ : F)) ≠
                  (d 4 + f 4 * (w₂ : F)) / (d 3 + f 3 * (w₂ : F)) := by
              obtain ⟨x₁, x₂, _, h12, _, _⟩ := exists_three_units (by omega : 4 ≤ Fintype.card F)
              refine ⟨x₁ ^ eps_s', x₂ ^ eps_s', fun heq ↦ h12 (hφ_bij.injective ?_)⟩
              rw [hmob_eq x₁, hmob_eq x₂] at heq
              have h1 : φ x₁ ^ eps_s = φ x₂ ^ eps_s := Units.ext heq
              rw [← hinv_eps_s (φ x₁), ← hinv_eps_s (φ x₂), h1]
            obtain ⟨mu, eps2, heps2, hmob⟩ := mobius_units_monomial
              (d 3) (f 3) (d 4) (f 4) hB3_ne hB4_ne hnonconst
            refine ⟨mu ^ eps_s, eps_s' * eps2 * eps_s, ?_, fun y₀ ↦ ?_⟩
            · rcases heps_s_cases with h1 | h1 <;> rcases heps_s'_cases with h2 | h2 <;>
                rcases heps2 with h3 | h3 <;> simp [h1, h2, h3]
            · have hm := hmob (y₀ ^ eps_s')
              rw [hmob_eq y₀] at hm
              have h1 : φ y₀ ^ eps_s = mu * (y₀ ^ eps_s') ^ eps2 := Units.ext hm
              have h2 : φ y₀ = (mu * (y₀ ^ eps_s') ^ eps2) ^ eps_s := by
                rw [← hinv_eps_s (φ y₀), h1]
              rw [h2, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul, Units.val_mul, mul_assoc]
          · exact units_rat_laurent_monomial hq6
              (a 0) (b 0) (c 0) (a 1) (b 1) (c 1) (a 2) (b 2) (c 2)
              hA0_ne (fun x ↦ (hprod12 x 1).1)
              (fun x₁ x₂ h ↦ hφ_bij.injective (Units.ext h))
        by_cases hg_eq : Nat.gcd t.natAbs (Fintype.card F - 1) = Fintype.card F - 1
        · have hyt1 : ∀ w : Fˣ, w ^ t = 1 := by
            intro w
            have hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ t := by
              rw [← hg_eq]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
            obtain ⟨c, hc⟩ := hdvd
            rw [hc, _root_.zpow_mul, _root_.zpow_natCast, ← Fintype.card_units, pow_card_eq_one,
              one_zpow]
          have heq_y0 : ∀ y₀ : Fˣ,
              (d 4 + f 4 * ((y₀ ^ s' : Fˣ) : F)) / (d 3 + f 3 * ((y₀ ^ s' : Fˣ) : F)) =
                ((lam ^ s : Fˣ) : F) * ((y₀ ^ (eps1 * s) : Fˣ) : F) := by
            intro y₀
            have hr := hratio34 y₀ 1
            rw [one_zpow, mul_one, hyt1 _, Units.val_one, mul_one] at hr
            have hφ_y0 : φ y₀ = lam * y₀ ^ eps1 := by
              apply Units.ext
              simpa [φ, Units.val_mul] using hφ_mon y₀
            rw [hφ_y0, mul_zpow, ← _root_.zpow_mul, Units.val_mul] at hr
            exact hr
          have hd3_ne : ∀ y₀ : Fˣ, d 3 + f 3 * ((y₀ ^ s' : Fˣ) : F) ≠ 0 := fun y₀ ↦ by
            simpa using hB3_ne (y₀ ^ s')
          have hcross_y0 : ∀ y₀ : Fˣ,
              d 4 + f 4 * ((y₀ ^ s' : Fˣ) : F) -
                ((lam ^ s : Fˣ) : F) * d 3 * ((y₀ ^ (eps1 * s) : Fˣ) : F) -
                ((lam ^ s : Fˣ) : F) * f 3 * ((y₀ ^ (s' + eps1 * s) : Fˣ) : F) = 0 := by
            intro y₀
            have h := heq_y0 y₀
            rw [div_eq_iff (hd3_ne y₀)] at h
            rw [_root_.zpow_add, Units.val_mul]
            linear_combination h
          obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
          have hord : orderOf ξ = Fintype.card F - 1 := by
            rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card,
              Fintype.card_units]
          by_contra hnot_dvd
          push Not at hnot_dvd
          have hq1_dvd_t : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ t := by
            rw [← hg_eq]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
          have hq1_dvd_tnat : (Fintype.card F - 1) ∣ t.natAbs := Int.natCast_dvd.mp hq1_dvd_t
          have hndvd_s : ¬ ((Fintype.card F - 1 : ℕ) : ℤ) ∣ s := by
            intro hdvd
            have hcop : Nat.Coprime s.natAbs (Fintype.card F - 1) := by
              rw [Nat.coprime_iff_gcd_eq_one]
              have h1 : Nat.gcd s.natAbs (Fintype.card F - 1) ∣ Nat.gcd s.natAbs t.natAbs :=
                Nat.dvd_gcd (Nat.gcd_dvd_left s.natAbs (Fintype.card F - 1))
                  ((Nat.gcd_dvd_right s.natAbs (Fintype.card F - 1)).trans hq1_dvd_tnat)
              rw [hs] at h1
              exact Nat.eq_one_of_dvd_one h1
            have hdvd_nat : (Fintype.card F - 1) ∣ s.natAbs := Int.natCast_dvd.mp hdvd
            have hle := Nat.le_of_dvd (by omega) (Nat.dvd_gcd hdvd_nat (dvd_refl _))
            rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hle
            omega
          have hndvd_s' : ¬ ((Fintype.card F - 1 : ℕ) : ℤ) ∣ s' := by
            intro hdvd
            have hcop : Nat.Coprime s'.natAbs (Fintype.card F - 1) := by
              rw [Nat.coprime_iff_gcd_eq_one]
              have h1 : Nat.gcd s'.natAbs (Fintype.card F - 1) ∣ Nat.gcd s'.natAbs t.natAbs :=
                Nat.dvd_gcd (Nat.gcd_dvd_left s'.natAbs (Fintype.card F - 1))
                  ((Nat.gcd_dvd_right s'.natAbs (Fintype.card F - 1)).trans hq1_dvd_tnat)
              rw [hs'] at h1
              exact Nat.eq_one_of_dvd_one h1
            have hdvd_nat : (Fintype.card F - 1) ∣ s'.natAbs := Int.natCast_dvd.mp hdvd
            have hle := Nat.le_of_dvd (by omega) (Nat.dvd_gcd hdvd_nat (dvd_refl _))
            rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hle
            omega
          let α : Fˣ := ξ ^ s'
          let β : Fˣ := ξ ^ (eps1 * s)
          let γ : Fˣ := ξ ^ (s' + eps1 * s)
          have h1_α : (1 : Fˣ) ≠ α := fun h ↦ hndvd_s' (by
            rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr h.symm)
          have h1_β : (1 : Fˣ) ≠ β := by
            intro h
            have hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ eps1 * s := by
              rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr h.symm
            rcases heps1 with rfl | rfl
            · rw [one_mul] at hdvd; exact hndvd_s hdvd
            · rw [neg_one_mul, dvd_neg] at hdvd; exact hndvd_s hdvd
          have h1_γ : (1 : Fˣ) ≠ γ := by
            intro h
            have hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ s' + eps1 * s := by
              rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr h.symm
            rw [hg_eq] at hnot_dvd
            rcases heps1 with rfl | rfl
            · exact hnot_dvd.2 ⟨hdvd.choose, by linear_combination hdvd.choose_spec⟩
            · exact hnot_dvd.1 ⟨-(hdvd.choose), by linear_combination -hdvd.choose_spec⟩
          have hα_β : α ≠ β := by
            intro h
            have h1 : ξ ^ (s' - eps1 * s) = 1 := by
              rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg]
              change α * β⁻¹ = 1
              rw [h, mul_inv_cancel]
            have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr h1
            rw [hord] at hdvd
            rw [hg_eq] at hnot_dvd
            rcases heps1 with rfl | rfl
            · exact hnot_dvd.1 ⟨-(hdvd.choose), by linear_combination -hdvd.choose_spec⟩
            · exact hnot_dvd.2 ⟨hdvd.choose, by linear_combination hdvd.choose_spec⟩
          have hα_γ : α ≠ γ := fun h ↦ h1_β (mul_left_cancel (a := α) (by
            rw [mul_one]; dsimp only [α, β, γ] at h ⊢; rw [← _root_.zpow_add]; exact h))
          have hβ_γ : β ≠ γ := fun h ↦ h1_α (mul_right_cancel (b := β) (by
            rw [one_mul]; dsimp only [α, β, γ] at h ⊢; rw [← _root_.zpow_add]; exact h))
          have hvand : ∀ n : ℕ, d 4 + f 4 * ((α ^ n : Fˣ) : F) -
              ((lam ^ s : Fˣ) : F) * d 3 * ((β ^ n : Fˣ) : F) -
              ((lam ^ s : Fˣ) : F) * f 3 * ((γ ^ n : Fˣ) : F) = 0 := by
            intro n
            have h := hcross_y0 (ξ ^ (n : ℤ))
            have ha_n : (ξ ^ (n : ℤ)) ^ s' = α ^ n := by
              dsimp only [α]; rw [← _root_.zpow_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast]
            have hb_n : (ξ ^ (n : ℤ)) ^ (eps1 * s) = β ^ n := by
              dsimp only [β]; rw [← _root_.zpow_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast]
            have hc_n : (ξ ^ (n : ℤ)) ^ (s' + eps1 * s) = γ ^ n := by
              dsimp only [γ]; rw [← _root_.zpow_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast]
            rw [ha_n, hb_n, hc_n] at h
            exact h
          have hv0 := hvand 0; have hv1 := hvand 1; have hv2 := hvand 2; have hv3 := hvand 3
          simp only [pow_zero, Units.val_one, mul_one, pow_one] at hv0 hv1
          have hstep1 : f 4 * ((α : F) - 1) -
              ((lam ^ s : Fˣ) : F) * d 3 * ((β : F) - 1) -
              ((lam ^ s : Fˣ) : F) * f 3 * ((γ : F) - 1) = 0 := by
            linear_combination hv1 - hv0
          have hstep2 : f 4 * (α : F) * ((α : F) - 1) -
              ((lam ^ s : Fˣ) : F) * d 3 * (β : F) * ((β : F) - 1) -
              ((lam ^ s : Fˣ) : F) * f 3 * (γ : F) * ((γ : F) - 1) = 0 := by
            simp only [Units.val_pow_eq_pow_val] at hv2
            linear_combination hv2 - hv1
          have hstep3 : f 4 * (α : F) ^ 2 * ((α : F) - 1) -
              ((lam ^ s : Fˣ) : F) * d 3 * (β : F) ^ 2 * ((β : F) - 1) -
              ((lam ^ s : Fˣ) : F) * f 3 * (γ : F) ^ 2 * ((γ : F) - 1) = 0 := by
            simp only [Units.val_pow_eq_pow_val] at hv2 hv3
            linear_combination hv3 - hv2
          have hstep2' : ((lam ^ s : Fˣ) : F) * d 3 * ((β : F) - 1) * ((β : F) - (α : F)) +
              ((lam ^ s : Fˣ) : F) * f 3 * ((γ : F) - 1) * ((γ : F) - (α : F)) = 0 := by
            linear_combination (α : F) * hstep1 - hstep2
          have hstep3' :
              ((lam ^ s : Fˣ) : F) * d 3 * (β : F) * ((β : F) - 1) * ((β : F) - (α : F)) +
              ((lam ^ s : Fˣ) : F) * f 3 * (γ : F) * ((γ : F) - 1) * ((γ : F) - (α : F)) = 0 := by
            linear_combination (α : F) * hstep2 - hstep3
          have hγ_term : ((lam ^ s : Fˣ) : F) * f 3 * ((γ : F) - 1) * ((γ : F) - (α : F)) *
              ((γ : F) - (β : F)) = 0 := by
            linear_combination hstep3' - (β : F) * hstep2'
          have hγ_ne1 : (γ : F) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1_γ (Units.ext h.symm)
          have hγ_neα : (γ : F) - (α : F) ≠ 0 := sub_ne_zero.mpr fun h ↦ hα_γ (Units.ext h.symm)
          have hγ_neβ : (γ : F) - (β : F) ≠ 0 := sub_ne_zero.mpr fun h ↦ hβ_γ (Units.ext h.symm)
          have hf3_0 : f 3 = 0 := by
            have h1 := mul_eq_zero.mp hγ_term
            have h2 := mul_eq_zero.mp (h1.resolve_right hγ_neβ)
            have h3 := mul_eq_zero.mp (h2.resolve_right hγ_neα)
            have h4 := mul_eq_zero.mp (h3.resolve_right hγ_ne1)
            exact h4.resolve_left (Units.ne_zero _)
          rw [hf3_0, mul_zero, zero_mul, zero_mul, add_zero] at hstep2'
          have hβ_ne1 : (β : F) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1_β (Units.ext h.symm)
          have hβ_neα : (β : F) - (α : F) ≠ 0 := sub_ne_zero.mpr fun h ↦ hα_β (Units.ext h.symm)
          have hd3_0 : d 3 = 0 := by
            have h1 := mul_eq_zero.mp hstep2'
            have h2 := mul_eq_zero.mp (h1.resolve_right hβ_neα)
            have h3 := mul_eq_zero.mp (h2.resolve_right hβ_ne1)
            exact h3.resolve_left (Units.ne_zero _)
          have := hB3_ne 1
          simp [hd3_0, hf3_0] at this
        · have hg_lt : Nat.gcd t.natAbs (Fintype.card F - 1) < Fintype.card F - 1 :=
            lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_eq
          have hratio34_any : ∀ (y₀ y₁ y₂ : Fˣ),
              (d 4 + f 4 * (((y₀ ^ s' * y₁ ^ t : Fˣ) : F))) /
                (d 3 + f 3 * (((y₀ ^ s' * y₁ ^ t : Fˣ) : F))) =
              ((φ y₀ ^ s : Fˣ) : F) * ((e.symm ![y₀, y₁, y₂] 1 ^ t : Fˣ) : F) := by
            intro y₀ y₁ y₂
            let y : Fin 3 → Fˣ := ![y₀, y₁, y₂]
            have h0 := hP_eq 0 y
            have h3 := hP_eq 3 y
            have h4 := hP_eq 4 y
            rw [hB0_zero (y 0) (y 1), zero_mul, add_zero] at h0
            rw [hA34_zero 3 (by simp) (y 0), zero_add] at h3
            rw [hA34_zero 4 (by simp) (y 0), zero_add] at h4
            have hm0 : toricMonomial F (verts 0) (e.symm y) = 1 := by
              simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
            have hm3 : toricMonomial F (verts 3) (e.symm y) = (e.symm y 2 : F) := by
              simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
            have hm4 : toricMonomial F (verts 4) (e.symm y) =
                ((e.symm y 0 ^ s * e.symm y 1 ^ t * e.symm y 2 : Fˣ) : F) := by
              simp [verts, toricMonomialUnit_def, Fin.prod_univ_three, Units.val_mul,
                mul_assoc]
            rw [hm0, mul_one] at h0
            rw [hm3] at h3
            rw [hm4, he_fst y] at h4
            have hy0 : y 0 = y₀ := rfl
            have hy1 : y 1 = y₁ := rfl
            have hy2 : y 2 = y₂ := rfl
            rw [hy0, hy1, hy2] at h3 h4
            have h3_ne : B 3 y₀ y₁ ≠ 0 := by
              dsimp only [B]; exact hB3_ne (y₀ ^ s' * y₁ ^ t)
            rw [div_eq_iff h3_ne]
            apply Eq.symm
            apply mul_right_cancel₀ (Units.ne_zero y₂)
            calc
              ((φ y₀ ^ s : Fˣ) : F) * ((e.symm ![y₀, y₁, y₂] 1 ^ t : Fˣ) : F) * B 3 y₀ y₁ *
                    (y₂ : F)
                  = ((φ y₀ ^ s : Fˣ) : F) * ((e.symm y 1 ^ t : Fˣ) : F) *
                      (B 3 y₀ y₁ * (y₂ : F)) := by ring
              _ = ((φ y₀ ^ s : Fˣ) : F) * ((e.symm y 1 ^ t : Fˣ) : F) *
                    ((u (e.symm y) : F) * (e.symm y 2 : F)) := by rw [← h3]
              _ = (u (e.symm y) : F) * ((φ y₀ ^ s : Fˣ) : F) * ((e.symm y 1 ^ t : Fˣ) : F) *
                    (e.symm y 2 : F) := by ring
              _ = B 4 y₀ y₁ * (y₂ : F) := by simpa [Units.val_mul, mul_assoc] using h4
          let f_sub : Fˣ × Fˣ → Fˣ × Fˣ := fun p ↦
            (e.symm ![1, p.1, p.2] 1, e.symm ![1, p.1, p.2] 2)
          have hf_sub_inj : Function.Injective f_sub := by
            intro p₁ p₂ hp
            have hx0 : e.symm ![1, p₁.1, p₁.2] 0 = e.symm ![1, p₂.1, p₂.2] 0 := by
              rw [he_fst ![1, p₁.1, p₁.2], he_fst ![1, p₂.1, p₂.2]]
              rfl
            have hx1 : e.symm ![1, p₁.1, p₁.2] 1 = e.symm ![1, p₂.1, p₂.2] 1 := (Prod.mk.inj hp).1
            have hx2 : e.symm ![1, p₁.1, p₁.2] 2 = e.symm ![1, p₂.1, p₂.2] 2 := (Prod.mk.inj hp).2
            have heq_x : e.symm ![1, p₁.1, p₁.2] = e.symm ![1, p₂.1, p₂.2] := by
              ext k; fin_cases k <;> simp [hx0, hx1, hx2]
            have heq_y := e.symm.injective heq_x
            exact Prod.ext (congrFun heq_y 1) (congrFun heq_y 2)
          have hf_sub_surj : Function.Surjective f_sub :=
            ((Fintype.bijective_iff_injective_and_card f_sub).mpr ⟨hf_sub_inj, rfl⟩).2
          have hex_xt_ne1 : ∃ x₁ : Fˣ, x₁ ^ t ≠ 1 := by
            by_contra hall
            push Not at hall
            obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
            have hord : orderOf ξ = Fintype.card F - 1 := by
              rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card,
                Fintype.card_units]
            have hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ t := by
              rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr (hall ξ)
            have hg_pos : 0 < Nat.gcd t.natAbs (Fintype.card F - 1) :=
              Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ht)
            have hg_ge : Fintype.card F - 1 ≤ Nat.gcd t.natAbs (Fintype.card F - 1) :=
              Nat.le_of_dvd (by omega) (Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) (dvd_refl _))
            omega
          obtain ⟨x₁, hx₁_ne⟩ := hex_xt_ne1
          obtain ⟨p_one, hp_one⟩ := hf_sub_surj (1, 1)
          obtain ⟨p_x1, hp_x1⟩ := hf_sub_surj (x₁, 1)
          have h1_pow : e.symm ![1, p_one.1, 1] 1 ^ t = 1 := by
            apply Units.ext
            apply mul_left_cancel₀ (Units.ne_zero (φ 1 ^ s))
            calc
              ((φ 1 ^ s : Fˣ) : F) * ((e.symm ![1, p_one.1, 1] 1 ^ t : Fˣ) : F)
                  = ((φ 1 ^ s : Fˣ) : F) * ((e.symm ![1, p_one.1, p_one.2] 1 ^ t : Fˣ) : F) := by
                    rw [← hratio34 1 p_one.1, ← hratio34_any 1 p_one.1 p_one.2]
              _ = ((φ 1 ^ s : Fˣ) : F) * ((1 : Fˣ) : F) := by
                    rw [(Prod.mk.inj hp_one).1, one_zpow]
          have hx1_pow : e.symm ![1, p_x1.1, 1] 1 ^ t = x₁ ^ t := by
            apply Units.ext
            apply mul_left_cancel₀ (Units.ne_zero (φ 1 ^ s))
            calc
              ((φ 1 ^ s : Fˣ) : F) * ((e.symm ![1, p_x1.1, 1] 1 ^ t : Fˣ) : F)
                  = ((φ 1 ^ s : Fˣ) : F) * ((e.symm ![1, p_x1.1, p_x1.2] 1 ^ t : Fˣ) : F) := by
                    rw [← hratio34 1 p_x1.1, ← hratio34_any 1 p_x1.1 p_x1.2]
              _ = ((φ 1 ^ s : Fˣ) : F) * ((x₁ ^ t : Fˣ) : F) := by
                    rw [(Prod.mk.inj hp_x1).1]
          have hnonconst : ∃ w₁ w₂ : Fˣ,
              (d 4 + f 4 * (w₁ : F)) / (d 3 + f 3 * (w₁ : F)) ≠
                (d 4 + f 4 * (w₂ : F)) / (d 3 + f 3 * (w₂ : F)) := by
            refine ⟨p_one.1 ^ t, p_x1.1 ^ t, fun heq_div ↦ hx₁_ne ?_⟩
            have hr1 := hratio34 1 p_one.1
            have hr2 := hratio34 1 p_x1.1
            rw [one_zpow, one_mul] at hr1 hr2
            rw [hr1, hr2, h1_pow, hx1_pow] at heq_div
            exact Units.ext (mul_left_cancel₀ (Units.ne_zero (φ 1 ^ s)) heq_div).symm
          obtain ⟨mu, eps2, heps2, hmob34⟩ := mobius_units_monomial
            (d 3) (f 3) (d 4) (f 4) hB3_ne hB4_ne hnonconst
          have hmu_eq : mu = lam ^ s * e.symm ![1, 1, 1] 1 ^ t := by
            have hr := hratio34 1 1
            rw [one_zpow, one_mul, one_zpow, hmob34 1, one_zpow, Units.val_one, mul_one] at hr
            have hφ1 : φ 1 = lam := by
              apply Units.ext
              simpa [φ] using hφ_mon 1
            rw [hφ1, ← Units.val_mul] at hr
            exact Units.ext hr
          have hmem_range :
              ∀ y₀ : Fˣ, y₀ ^ (eps2 * s' - eps1 * s) ∈ Set.range (unitsPowHom F t) := by
            intro y₀
            refine ⟨e.symm ![y₀, 1, 1] 1 * (e.symm ![1, 1, 1] 1)⁻¹, ?_⟩
            rw [unitsPowHom_apply]
            have hr := hratio34 y₀ 1
            rw [one_zpow, mul_one, hmob34 (y₀ ^ s'), ← _root_.zpow_mul, mul_comm s' eps2] at hr
            have hφ_y0 : φ y₀ = lam * y₀ ^ eps1 := by
              apply Units.ext
              simpa [φ, Units.val_mul] using hφ_mon y₀
            rw [hφ_y0, mul_zpow, ← _root_.zpow_mul, hmu_eq, Units.val_mul, Units.val_mul] at hr
            have hr' : (lam ^ s : Fˣ) * (e.symm ![1, 1, 1] 1 ^ t) * y₀ ^ (eps2 * s') =
                (lam ^ s : Fˣ) * y₀ ^ (eps1 * s) * e.symm ![y₀, 1, 1] 1 ^ t := by
              apply Units.ext
              simpa [Units.val_mul] using hr
            rw [mul_zpow, inv_zpow]
            apply mul_left_cancel (a := lam ^ s)
            apply mul_right_cancel (b := e.symm ![1, 1, 1] 1 ^ t)
            calc
              (lam ^ s) * (e.symm ![y₀, 1, 1] 1 ^ t * (e.symm ![1, 1, 1] 1 ^ t)⁻¹) *
                    e.symm ![1, 1, 1] 1 ^ t
                  = (lam ^ s) * e.symm ![y₀, 1, 1] 1 ^ t := by
                    rw [mul_assoc (lam ^ s), inv_mul_cancel_right]
              _ = (lam ^ s) * y₀ ^ (eps1 * s) * e.symm ![y₀, 1, 1] 1 ^ t *
                    y₀ ^ (-(eps1 * s)) := by
                    rw [mul_right_comm ((lam ^ s) * y₀ ^ (eps1 * s)), mul_assoc (lam ^ s),
                      ← _root_.zpow_add, add_neg_cancel, zpow_zero, mul_one]
              _ = (lam ^ s) * (e.symm ![1, 1, 1] 1 ^ t) * y₀ ^ (eps2 * s') *
                    y₀ ^ (-(eps1 * s)) := by rw [← hr']
              _ = (lam ^ s) * y₀ ^ (eps2 * s' - eps1 * s) * e.symm ![1, 1, 1] 1 ^ t := by
                    rw [sub_eq_add_neg, _root_.zpow_add,
                      mul_assoc (lam ^ s * e.symm ![1, 1, 1] 1 ^ t), mul_right_comm (lam ^ s)]
          have hdvd := units_dvd_of_forall_zpow_mem_range_gcd ht hmem_range
          rcases heps1 with rfl | rfl <;> rcases heps2 with rfl | rfl
          · left; rw [show s - s' = -(1 * s' - 1 * s) by ring]; exact dvd_neg.mpr hdvd
          · right; rw [show s + s' = -(-1 * s' - 1 * s) by ring]; exact dvd_neg.mpr hdvd
          · right; rw [show s + s' = 1 * s' - (-1) * s by ring]; exact hdvd
          · left; rw [show s - s' = (-1) * s' - (-1) * s by ring]; exact hdvd
  · rintro (hdvd_sub | hdvd_add)
    · exact isMonomialEquivalent_polytope21_of_dvd_sub F ht hdvd_sub
    · have h1 := isMonomialEquivalent_polytope21_of_dvd_sub F (s := s) (s' := -s') (t := t) ht
        (by rw [show s - -s' = s + s' by ring]; exact hdvd_add)
      obtain ⟨A, v, hS⟩ := affineGLEquiv_polytope21_neg s' t
      have h2 := isMonomialEquivalent_toricCode_of_affine_gl (F := F) A v _ _ hS
      exact h1.trans h2.symm

/-- **Erratum 2 counterexample (`sec. 4.2`, Proposition 4.2.2)**: over any finite field $F$ of
cardinality $13$ (such as $\mathbb{F}_{13}$), the $5$-dimensional toric codes
$C_{P^{(2,1)}(1, 8)}$ and $C_{P^{(2,1)}(3, 8)}$ satisfy
$\gcd(1, 8) = \gcd(3, 8) = 1$, $0 < 1, 3 < 8$, and are monomially equivalent (via the unimodular
reflection $\mathrm{diag}(-1, 1, 1)$ sending $P^{(2,1)}(1, 8)$ to $P^{(2,1)}(-1, 8)$
followed by $-1 \equiv 3 \pmod{\gcd(8, 12)}$), even though
$1 \not\equiv 3 \pmod{\gcd(8, 12)}$. -/
theorem not_paper_prop_522_zmod13 (F : Type*) [Field F] [Fintype F] (hq : Fintype.card F = 13) :
    ∃ (s s' t : ℤ),
      0 < s ∧ s < t ∧ 0 < s' ∧ s' < t ∧
      Nat.gcd s.natAbs t.natAbs = 1 ∧
      Nat.gcd s'.natAbs t.natAbs = 1 ∧
      ¬ (((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) ∣ (s - s')) ∧
      IsMonomialEquivalent
        (toricCode F (polytope21Vertices s t))
        (toricCode F (polytope21Vertices s' t)) := by
  refine ⟨1, 3, 8, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [hq]; decide
  · rw [isMonomialEquivalent_polytope21_left F (by omega) (by decide) (by decide) (by decide)]
    right
    rw [hq]
    decide

end FixedTPolytope21

end

end Papers.arxiv_2103_16763
