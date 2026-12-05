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

public import Papers.arxiv_2103_16763.CyclicFibers
public import Papers.arxiv_2103_16763.Defs
public import Papers.arxiv_2103_16763.Dim4MinDist

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fixed-$s$ Classification and Unimodular Equivalences for Empty Tetrahedra

This module formalizes the first part of Section 3 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`):

* **Injectivity of evaluation** (`injective_toricPolyEval_emptyTetrahedron`): for $q \ge 3$,
  $t \ge 1$, and $\gcd(s, t) = 1$, $\epsilon : \mathcal{L}(T(s, t)) \to \mathbb{F}_q^{(q-1)^3}$ is
  injective, so $\dim C_{T(s, t)} = 4$.
* **Theorem `thm:class1`** (`isMonomialEquivalent_emptyTetrahedron_right`): for fixed $s$,
  $C_{T(s, t_1)}$ and $C_{T(s, t_2)}$ are monomially equivalent if and only if
  $\gcd(t_1, q - 1) = \gcd(t_2, q - 1)$.
* **Explicit affine unimodular transformations Cases 1–4** (`sec. 3`, lines 446–524):
  `affineGLEquiv_emptyTetrahedron_case1` through `affineGLEquiv_emptyTetrahedron_case3` and
  `isMonomialEquivalent_emptyTetrahedron_of_modPMInv_t`, exhibiting unimodular matrices
  $A \in \mathrm{GL}(3, \mathbb{Z})$ and translations $v$ sending $T(s_2, t)$ onto $T(s_1, t)$
  whenever $s_1 \equiv \pm s_2^{\pm 1} \pmod{t}$.
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

/-! ### 1. Injectivity of evaluation on White's empty tetrahedron -/

section EmptyTetrahedronInjective

variable (F : Type*) [Field F] [Fintype F]

/-- For $q \ge 3$, $t \ge 1$, and $\gcd(s, t) = 1$, the evaluation map on
`emptyTetrahedronVertices s t` is injective. -/
theorem injective_toricPolyEval_emptyTetrahedron (hq : 3 ≤ Fintype.card F)
    {s t : ℤ} (ht : 1 ≤ t) (hcop : IsCoprime s t) :
    Function.Injective (toricPolyEval F (S := emptyTetrahedronVertices s t)) := by
  classical
  have ht0 : t ≠ 0 := by omega
  let q := Fintype.card F
  let g := Nat.gcd t.natAbs (q - 1)
  have hqZ : (3 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  have hg_le : g ≤ q - 1 := Nat.gcd_le_right _ (by omega)
  have hM2_lt : (q - 1) ^ 2 < (q - 1) ^ 3 := by
    dsimp only [q]
    zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega]
    have hpos : (0 : ℤ) < ((Fintype.card F : ℤ) - 2) * ((Fintype.card F : ℤ) - 1) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos (by linarith))
    linarith
  have hM1_lt : q * g + (q - 1) * (q - 3) < (q - 1) ^ 3 := by
    have h1 : q * g + (q - 1) * (q - 3) ≤ q * (q - 1) + (q - 1) * (q - 3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left q hg_le) _
    have h2 : q * (q - 1) + (q - 1) * (q - 3) < (q - 1) ^ 3 := by
      dsimp only [q]
      zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega]
      have hpos : (0 : ℤ) < ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 2) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (by linarith))
      linarith
    exact lt_of_le_of_lt h1 h2
  refine injective_toricPolyEval_of_zeroCount_lt F (emptyTetrahedronVertices s t) fun coeff hc ↦ ?_
  obtain ⟨a, b, c, d, rfl, hne_iff⟩ := eq_emptyTetrahedronCoeff F ht0 coeff
  have hne := hne_iff.mp hc
  by_cases hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
  · exact lt_of_le_of_lt
      (toricZeroCount_emptyTetrahedron_of_exists_zero F ht0 hcop hne hzero) hM2_lt
  · push Not at hzero
    exact lt_of_le_of_lt
      (toricZeroCount_emptyTetrahedron_of_ne_zero F hq ht0 hcop
        hzero.1 hzero.2.1 hzero.2.2.1 hzero.2.2.2) hM1_lt

end EmptyTetrahedronInjective

/-! ### 2. Classification with fixed $s$ (`thm:class1`) -/

section FixedSClassification

variable (F : Type*) [Field F] [Fintype F]

/-- **Theorem `thm:class1`**: for $q \ge 3$, $t_1, t_2 \ge 1$, and
$\gcd(s, t_1) = \gcd(s, t_2) = 1$, the $4$-dimensional toric codes $C_{T(s, t_1)}$ and
$C_{T(s, t_2)}$ are monomially equivalent if and only if $\gcd(t_1, q - 1) = \gcd(t_2, q - 1)$. -/
theorem isMonomialEquivalent_emptyTetrahedron_right (hq : 3 ≤ Fintype.card F)
    {s t₁ t₂ : ℤ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hcop₁ : IsCoprime s t₁) (hcop₂ : IsCoprime s t₂) :
    IsMonomialEquivalent
      (toricCode F (emptyTetrahedronVertices s t₁))
      (toricCode F (emptyTetrahedronVertices s t₂)) ↔
    Nat.gcd t₁.natAbs (Fintype.card F - 1) = Nat.gcd t₂.natAbs (Fintype.card F - 1) := by
  classical
  constructor
  · intro heq
    have hd := heq.hammingMinDist_eq
    rw [hammingMinDist_emptyTetrahedron F hq ht₁ hcop₁,
      hammingMinDist_emptyTetrahedron F hq ht₂ hcop₂] at hd
    let q := Fintype.card F
    let g₁ := Nat.gcd t₁.natAbs (q - 1)
    let g₂ := Nat.gcd t₂.natAbs (q - 1)
    have hqZ : (3 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
    have hg₁_pos : 1 ≤ g₁ := Nat.pos_of_ne_zero fun h0 ↦ by
      have : q - 1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_ne_zero fun h0 ↦ by
      have : q - 1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    have hg₁_le : g₁ ≤ q - 1 := Nat.gcd_le_right _ (by omega)
    have hg₂_le : g₂ ≤ q - 1 := Nat.gcd_le_right _ (by omega)
    have hsq_le : (q - 1) ^ 2 ≤ (q - 1) ^ 3 := by
      dsimp only [q]
      zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega]
      have hpos : (0 : ℤ) ≤ ((Fintype.card F : ℤ) - 2) * ((Fintype.card F : ℤ) - 1) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have htop_le : (q - 1) * (q - 3) + q * (q - 1) ≤ (q - 1) ^ 3 := by
      dsimp only [q]
      zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega]
      have hpos : (0 : ℤ) ≤ ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hg1_le_cube : (q - 1) * (q - 3) + q * g₁ ≤ (q - 1) ^ 3 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left q hg₁_le) _).trans htop_le
    have hg2_le_cube : (q - 1) * (q - 3) + q * g₂ ≤ (q - 1) ^ 3 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left q hg₂_le) _).trans htop_le
    change (if g₁ = 1 then (q - 1) ^ 3 - (q - 1) ^ 2
        else (q - 1) ^ 3 - (q - 1) * (q - 3) - q * g₁) =
      (if g₂ = 1 then (q - 1) ^ 3 - (q - 1) ^ 2
        else (q - 1) ^ 3 - (q - 1) * (q - 3) - q * g₂) at hd
    change g₁ = g₂
    split_ifs at hd with h1 h2
    · exact h1.trans h2.symm
    · exfalso
      have h2ge : 2 ≤ g₂ := by omega
      rw [← Nat.sub_add_eq] at hd
      have hd' : (q - 1) * (q - 3) + q * g₂ = (q - 1) ^ 2 := by omega
      dsimp only [q] at hd'
      zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega] at hd'
      have hg₂Z : (2 : ℤ) ≤ (g₂ : ℤ) := by exact_mod_cast h2ge
      nlinarith [hqZ, hg₂Z]
    · exfalso
      have h1ge : 2 ≤ g₁ := by omega
      rw [← Nat.sub_add_eq] at hd
      have hd' : (q - 1) * (q - 3) + q * g₁ = (q - 1) ^ 2 := by omega
      dsimp only [q] at hd'
      zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega] at hd'
      have hg₁Z : (2 : ℤ) ≤ (g₁ : ℤ) := by exact_mod_cast h1ge
      nlinarith [hqZ, hg₁Z]
    · rw [← Nat.sub_add_eq, ← Nat.sub_add_eq] at hd
      have hd' : q * g₁ = q * g₂ := by omega
      exact mul_left_cancel₀ (by omega : q ≠ 0) hd'
  · intro hgcd
    obtain ⟨ey, hey⟩ := exists_equiv_zpow_eq_of_gcd_eq F hgcd
    let e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ) :=
      { toFun := fun x ↦ ![x 0, ey (x 1), x 2]
        invFun := fun y ↦ ![y 0, ey.symm (y 1), y 2]
        left_inv := fun x ↦ by ext i; fin_cases i <;> simp
        right_inv := fun y ↦ by ext i; fin_cases i <;> simp }
    let u : (Fin 3 → Fˣ) → Fˣ := fun _ ↦ 1
    let mapPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun p ↦
      if p = ![s, t₁, 1] then ![s, t₂, 1] else p
    let invPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun q ↦
      if q = ![s, t₂, 1] then ![s, t₁, 1] else q
    have h30_1 : (![s, t₁, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
      intro h; have h2 := congrFun h 2; simp at h2
    have h31_1 : (![s, t₁, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
      intro h; have h2 := congrFun h 2; simp at h2
    have h32_1 : (![s, t₁, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
      intro h; have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      omega
    have h30_2 : (![s, t₂, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
      intro h; have h2 := congrFun h 2; simp at h2
    have h31_2 : (![s, t₂, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
      intro h; have h2 := congrFun h 2; simp at h2
    have h32_2 : (![s, t₂, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
      intro h; have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      omega
    let σ : emptyTetrahedronVertices s t₁ ≃ emptyTetrahedronVertices s t₂ :=
      { toFun := fun p ↦ ⟨mapPt p.1, by
          have hp := p.2
          simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
          rcases hp with h | h | h | h <;> rw [h] <;> simp [mapPt, h32_1.symm]⟩
        invFun := fun q ↦ ⟨invPt q.1, by
          have hq := q.2
          simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with h | h | h | h <;> rw [h] <;> simp [invPt, h32_2.symm]⟩
        left_inv := fun p ↦ by
          apply Subtype.ext
          have hp := p.2
          simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
          dsimp only [mapPt, invPt]
          rcases hp with h | h | h | h <;> simp only [h, ↓reduceIte,
            h30_1.symm, h31_1.symm, h32_1.symm, h30_2.symm, h31_2.symm, h32_2.symm]
        right_inv := fun q ↦ by
          apply Subtype.ext
          have hq := q.2
          simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
          dsimp only [mapPt, invPt]
          rcases hq with h | h | h | h <;> simp only [h, ↓reduceIte,
            h30_1.symm, h31_1.symm, h32_1.symm, h30_2.symm, h31_2.symm, h32_2.symm] }
    refine isMonomialEquivalent_toricCode_of_row_equiv u e σ fun p x ↦ ?_
    have hp := p.2
    simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h
    · have hp_eq : p = ⟨![0, 0, 0], by simp [emptyTetrahedronVertices_def]⟩ := Subtype.ext h
      subst hp_eq
      simp [u, σ, mapPt, toricMonomialUnit_def, Fin.prod_univ_three]
    · have hp_eq : p = ⟨![1, 0, 0], by simp [emptyTetrahedronVertices_def]⟩ := Subtype.ext h
      subst hp_eq
      simp [u, σ, mapPt, e, toricMonomialUnit_def, Fin.prod_univ_three]
    · have hp_eq : p = ⟨![0, 0, 1], by simp [emptyTetrahedronVertices_def]⟩ := Subtype.ext h
      subst hp_eq
      simp [u, σ, mapPt, e, h32_1.symm, toricMonomialUnit_def, Fin.prod_univ_three]
    · have hp_eq : p = ⟨![s, t₁, 1], by simp [emptyTetrahedronVertices_def]⟩ := Subtype.ext h
      subst hp_eq
      have hy_eq : (ey.symm (x 1)) ^ t₁ = (x 1) ^ t₂ := by
        have h1 := hey (ey.symm (x 1))
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
      suffices hval : ((ey.symm (x 1) : F)) ^ t₁ = (x 1 : F) ^ t₂ by
        simp [u, σ, mapPt, e, toricMonomialUnit_def, Fin.prod_univ_three, hval]
      simpa only [Units.val_zpow_eq_zpow_val] using congrArg Units.val hy_eq

end FixedSClassification

/-! ### 3. Explicit affine unimodular transformations Cases 1–4 (`sec. 3`) -/

section AffineUnimodularCases

/-- **Section 3, Case 1**: when $t \mid (s_1 - s_2)$, the unimodular matrix
$\begin{pmatrix} 1 & (s_1 - s_2)/t & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix} \in
\mathrm{GL}(3, \mathbb{Z})$ maps $T(s_2, t)$ onto $T(s_1, t)$. -/
theorem affineGLEquiv_emptyTetrahedron_case1 {s₁ s₂ t : ℤ} (hdvd : t ∣ (s₁ - s₂)) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ),
      emptyTetrahedronVertices s₁ t =
        (emptyTetrahedronVertices s₂ t).image fun p ↦
          Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) p + v := by
  classical
  obtain ⟨k, hk⟩ := hdvd
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![1, k, 0; 0, 1, 0; 0, 0, 1]
  let Minv : Matrix (Fin 3) (Fin 3) ℤ := !![1, -k, 0; 0, 1, 0; 0, 0, 1]
  have h1 : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  let A : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨M, Minv, h1, h2⟩
  refine ⟨A, 0, ?_⟩
  have hp0 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 0] + 0 = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp1 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] + 0 = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp2 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 1] + 0 = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp3 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![s₂, t, 1] + 0 = ![s₁, t, 1] := by
    ext i; fin_cases i <;> simp [A, M]; linarith
  simp only [emptyTetrahedronVertices_def, Finset.image_insert, Finset.image_singleton,
    hp0, hp1, hp2, hp3]

/-- **Section 3, Case 2**: when $t \mid (s_1 s_2 - 1)$, the unimodular affine map
$z \mapsto \begin{pmatrix} s_1 & (1 - s_1 s_2)/t & 0 \\ t & -s_2 & 0 \\ 0 & 0 & -1 \end{pmatrix}
z + \begin{pmatrix} 0 \\ 0 \\ 1 \end{pmatrix}$ maps $T(s_2, t)$ onto $T(s_1, t)$. -/
theorem affineGLEquiv_emptyTetrahedron_case2 {s₁ s₂ t : ℤ} (hdvd : t ∣ (s₁ * s₂ - 1)) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ),
      emptyTetrahedronVertices s₁ t =
        (emptyTetrahedronVertices s₂ t).image fun p ↦
          Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) p + v := by
  classical
  obtain ⟨k', hk'⟩ := hdvd
  have hk_raw : s₁ * s₂ - t * k' = 1 := by linear_combination hk'
  let k : ℤ := -k'
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![s₁, k, 0; t, -s₂, 0; 0, 0, -1]
  let Minv : Matrix (Fin 3) (Fin 3) ℤ := !![s₂, k, 0; t, -s₁, 0; 0, 0, -1]
  have h1 : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [k, M, Minv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith [mul_comm k' t, mul_comm s₂ s₁]
  have h2 : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [k, M, Minv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith [mul_comm k' t, mul_comm s₂ s₁]
  let A : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨M, Minv, h1, h2⟩
  let v : Fin 3 → ℤ := ![0, 0, 1]
  refine ⟨A, v, ?_⟩
  have hp0 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 0] + v = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [A, M, v]
  have hp1 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] + v = ![s₁, t, 1] := by
    ext i; fin_cases i <;> simp [A, M, v]
  have hp2 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 1] + v = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M, v]
  have hp3 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![s₂, t, 1] + v = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M, v] <;> linarith
  simp only [emptyTetrahedronVertices_def, Finset.image_insert, Finset.image_singleton,
    hp0, hp1, hp2, hp3]
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **Section 3, Case 3**: when $t \mid (s_1 + s_2)$, the unimodular affine map
$z \mapsto \begin{pmatrix} -1 & (s_1 + s_2)/t & -1 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}
z + \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix}$ maps $T(s_2, t)$ onto $T(s_1, t)$. -/
theorem affineGLEquiv_emptyTetrahedron_case3 {s₁ s₂ t : ℤ} (hdvd : t ∣ (s₁ + s₂)) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ),
      emptyTetrahedronVertices s₁ t =
        (emptyTetrahedronVertices s₂ t).image fun p ↦
          Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) p + v := by
  classical
  obtain ⟨k, hk⟩ := hdvd
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![-1, k, -1; 0, 1, 0; 0, 0, 1]
  have h1 : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  let A : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨M, M, h1, h1⟩
  let v : Fin 3 → ℤ := ![1, 0, 0]
  refine ⟨A, v, ?_⟩
  have hp0 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 0] + v = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M, v]
  have hp1 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] + v = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M, v]
  have hp2 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 1] + v = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [A, M, v]
  have hp3 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![s₂, t, 1] + v = ![s₁, t, 1] := by
    ext i; fin_cases i <;> simp [A, M, v]; linarith
  simp only [emptyTetrahedronVertices_def, Finset.image_insert, Finset.image_singleton,
    hp0, hp1, hp2, hp3]
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **Section 3, Case 4**: when $s_1 \equiv \pm s_2^{\pm 1} \pmod{t}$ (`ModPMInv t.natAbs s₁ s₂`),
the toric codes $C_{T(s_1, t)}$ and $C_{T(s_2, t)}$ are monomially equivalent by Cases 1–3. -/
theorem isMonomialEquivalent_emptyTetrahedron_of_modPMInv_t
    (F : Type*) [Field F] {s₁ s₂ t : ℤ}
    (hmod : ModPMInv t.natAbs s₁ s₂) :
    IsMonomialEquivalent
      (toricCode F (emptyTetrahedronVertices s₁ t))
      (toricCode F (emptyTetrahedronVertices s₂ t)) := by
  have hdvd_nat : ∀ {x : ℤ}, (t.natAbs : ℤ) ∣ x → t ∣ x := fun hx ↦
    (Int.natAbs_dvd.mp hx)
  rcases hmod with hsub | hadd | hmul1 | hmulm1
  · obtain ⟨A, v, hS⟩ := affineGLEquiv_emptyTetrahedron_case1 (hdvd_nat hsub)
    exact (isMonomialEquivalent_toricCode_of_affine_gl (F := F) A v _ _ hS).symm
  · obtain ⟨A, v, hS⟩ := affineGLEquiv_emptyTetrahedron_case3 (hdvd_nat hadd)
    exact (isMonomialEquivalent_toricCode_of_affine_gl (F := F) A v _ _ hS).symm
  · obtain ⟨A, v, hS⟩ := affineGLEquiv_emptyTetrahedron_case2 (hdvd_nat hmul1)
    exact (isMonomialEquivalent_toricCode_of_affine_gl (F := F) A v _ _ hS).symm
  · have h3 : t ∣ (s₁ + (-s₁)) := ⟨0, by ring⟩
    have h2 : t ∣ ((-s₁) * s₂ - 1) := by
      obtain ⟨k, hk⟩ := hdvd_nat hmulm1
      exact ⟨-k, by linear_combination -hk⟩
    obtain ⟨A₃, v₃, hS₃⟩ := affineGLEquiv_emptyTetrahedron_case3 h3
    obtain ⟨A₂, v₂, hS₂⟩ := affineGLEquiv_emptyTetrahedron_case2 h2
    exact (isMonomialEquivalent_toricCode_of_affine_gl (F := F) A₃ v₃ _ _ hS₃).symm.trans
      (isMonomialEquivalent_toricCode_of_affine_gl (F := F) A₂ v₂ _ _ hS₂).symm

end AffineUnimodularCases

end

end Papers.arxiv_2103_16763
