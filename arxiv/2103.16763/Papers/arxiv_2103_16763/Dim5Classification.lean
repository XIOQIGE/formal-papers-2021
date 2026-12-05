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

public import Papers.arxiv_2103_16763.Dim5MinDist
public import Papers.arxiv_2103_16763.Dim5Polytope21Class
public import Papers.arxiv_2103_16763.Dim5Polytope32Class
public import Papers.arxiv_2103_16763.Dim5Polytope32MinDist

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signature Separation for Width-1 Five-Point Toric Codes (`sec. 4.2`, Proposition 4 Repaired)

This module completes Section 4.2 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`, `manuscript.tex`,
lines 714–727), re-exporting `Dim5Polytope32Class` and proving the sharp monomial-equivalence
separation across all six pairs of distinct width-$1$ five-point polytope signatures
$(2, 1)$, $(2, 2)$, $(3, 1)$, and $(3, 2)$:

* **$(2, 1)$ vs $(2, 2)$**:
  - `not_isMonomialEquivalent_polytope21_polytope22`: inequivalent for all $q \ge 4$.
* **$(2, 1)$ vs $(3, 1)$ (Repaired + Erratum 4)**:
  - `isMonomialEquivalent_polytope21_polytope31_card4`, `not_paper_prop_524_21_31_card4`: over
    $\mathbb{F}_4$ ($q = 4$), $C_{P^{(2,1)}(0, 1)}$ and $C_{P^{(3,1)}}$ are monomially equivalent.
  - `not_isMonomialEquivalent_polytope21_polytope31`: inequivalent for all $q \ge 5$.
* **$(2, 2)$ vs $(3, 1)$**:
  - `affineGLEquiv_polytope22_polytope32_one_neg_one`: explicit $\mathrm{SL}(3, \mathbb{Z})$
    unimodular affine equivalence mapping $P^{(2,2)}$ onto $P^{(3,2)}(1, -1)$.
  - `not_isMonomialEquivalent_polytope22_polytope31`: inequivalent for all $q \ge 4$.
* **$(2, 1)$ vs $(3, 2)$**:
  - `not_isMonomialEquivalent_polytope21_polytope32`: inequivalent for all $q \ge 4$.
* **$(2, 2)$ vs $(3, 2)$ (Repaired + Erratum 5)**:
  - `isMonomialEquivalent_polytope22_polytope32_one_q_sub_two`, `not_paper_prop_524_22_32`: for
    every $q \ge 4$, the in-box signature-$(3, 2)$ polytope $P^{(3,2)}(1, q - 2) \subseteq
    [0, q - 2]^3$ satisfies $C_{P^{(2,2)}} \sim C_{P^{(3,2)}(1, q - 2)}$.
  - `isMonomialEquivalent_polytope22_polytope32_iff`: sharp `iff` characterization
    $C_{P^{(2,2)}} \sim C_{P^{(3,2)}(s, t)} \iff (s, t) \bmod (q - 1) \in
    \{(\pm 1, 0), (0, \pm 1), (1, -1), (-1, 1)\}$ for all $q \ge 4$, $t \ne 0$, $\gcd(s, t) = 1$.
  - `isMonomialEquivalent_polytope22_polytope32_inbox_iff`,
    `not_isMonomialEquivalent_polytope22_polytope32`: inside $0 < s \le t \le q - 2$ with
    $\gcd(s, t) = 1$ ($q \ge 4$), $C_{P^{(2,2)}}$ and $C_{P^{(3,2)}(s, t)}$ are monomially
    equivalent if and only if $(s, t) = (1, q - 2)$.
* **$(3, 1)$ vs $(3, 2)$**:
  - `not_isMonomialEquivalent_polytope31_polytope32`: inequivalent for all $q \ge 4$.
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

/-! ### 1. Auxiliary sum and modular bounds -/

section Helpers

private lemma sum_univ_three_support {α : Type*} [Fintype α]
    (p₀ p₁ p₂ : α) (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp12 : p₁ ≠ p₂)
    (f : α → ℤ) (hf : ∀ p : α, p ≠ p₀ → p ≠ p₁ → p ≠ p₂ → f p = 0) :
    ∑ p : α, f p = f p₀ + f p₁ + f p₂ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p₀)]
  have hp1 : p₁ ∈ Finset.univ.erase p₀ := Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase p₀) f hp1]
  have hp2 : p₂ ∈ (Finset.univ.erase p₀).erase p₁ :=
    Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_erase.mpr ⟨hp02.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase ((Finset.univ.erase p₀).erase p₁) f hp2]
  have hrest : ∑ p ∈ ((Finset.univ.erase p₀).erase p₁).erase p₂, f p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_erase] at hp
    exact hf p hp.2.2.1 hp.2.1 hp.1
  rw [hrest]; ring

private lemma sum_univ_four_support {α : Type*} [Fintype α]
    (p₀ p₁ p₂ p₃ : α) (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp03 : p₀ ≠ p₃)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (f : α → ℤ) (hf : ∀ p : α, p ≠ p₀ → p ≠ p₁ → p ≠ p₂ → p ≠ p₃ → f p = 0) :
    ∑ p : α, f p = f p₀ + f p₁ + f p₂ + f p₃ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p₀)]
  have hp1 : p₁ ∈ Finset.univ.erase p₀ := Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase p₀) f hp1]
  have hp2 : p₂ ∈ (Finset.univ.erase p₀).erase p₁ :=
    Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_erase.mpr ⟨hp02.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase ((Finset.univ.erase p₀).erase p₁) f hp2]
  have hp3 : p₃ ∈ ((Finset.univ.erase p₀).erase p₁).erase p₂ :=
    Finset.mem_erase.mpr ⟨hp23.symm,
      Finset.mem_erase.mpr ⟨hp13.symm, Finset.mem_erase.mpr ⟨hp03.symm, Finset.mem_univ _⟩⟩⟩
  rw [← Finset.add_sum_erase (((Finset.univ.erase p₀).erase p₁).erase p₂) f hp3]
  have hrest : ∑ p ∈ (((Finset.univ.erase p₀).erase p₁).erase p₂).erase p₃, f p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_erase] at hp
    exact hf p hp.2.2.2.1 hp.2.2.1 hp.2.1 hp.1
  rw [hrest]; ring

private lemma eq_zero_of_dvd_of_lt {m d : ℤ} (hm : 0 < m) (hdvd : m ∣ d)
    (hlo : -m < d) (hhi : d < m) : d = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_gt : -1 < k := by nlinarith
  have hk_lt : k < 1 := by nlinarith
  have hk0 : k = 0 := by omega
  simp [hk0]

private lemma not_dvd_of_ne_zero_of_lt {m d : ℤ} (hm : 0 < m) (hd : d ≠ 0)
    (hlo : -m < d) (hhi : d < m) : ¬ (m ∣ d) := by
  intro hdvd
  exact hd (eq_zero_of_dvd_of_lt hm hdvd hlo hhi)

end Helpers

/-! ### 2. $(2, 1)$ vs $(2, 2)$ -/

section Sig21Vs22

/-- **Proposition 4.2.4 (`sec. 4.2`, $(2,1)$ vs $(2,2)$)**: for $q \ge 4$, $t \ge 1$, and
$\gcd(s, t) = 1$, $C_{P^{(2,1)}(s, t)}$ and $C_{P^{(2,2)}}$ have distinct minimum distances and
are not monomially equivalent. -/
theorem not_isMonomialEquivalent_polytope21_polytope22 (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t : ℤ} (ht : 1 ≤ t) (hcop : IsCoprime s t) :
    ¬ IsMonomialEquivalent
        (toricCode F (polytope21Vertices s t))
        (toricCode F polytope22Vertices) := by
  classical
  intro heq
  have hd := heq.hammingMinDist_eq
  rw [hammingMinDist_polytope21 F hq ht hcop, hammingMinDist_polytope22 F (by omega)] at hd
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hle5 : 5 * Fintype.card F ≤ 2 * Fintype.card F ^ 2 := by nlinarith
  have h1 : 2 * Fintype.card F ^ 2 - 5 * Fintype.card F + 3 ≤ (Fintype.card F - 1) ^ 3 := by
    zify [hq1, hle5]; nlinarith
  have h2 : 2 * (Fintype.card F - 1) ^ 2 ≤ (Fintype.card F - 1) ^ 3 := by
    zify [hq1]; nlinarith
  zify [hq1, hle5, h1, h2] at hd
  nlinarith

end Sig21Vs22

/-! ### 3. $(2, 1)$ vs $(3, 1)$ (`q = 4` counterexample & `q ≥ 5` separation) -/

section Sig21Vs31

/-- **Erratum 4 counterexample (`sec. 4.2`, Proposition 4.2.4, $(2, 1)$ vs $(3, 1)$ at $q = 4$)**:
over any finite field $F$ of cardinality $4$ ($\mathbb{F}_4$, where $x^3 = 1$ on $F^\times$), the
signature-$(2, 1)$ toric code $C_{P^{(2,1)}(0, 1)}$ and the signature-$(3, 1)$ toric code
$C_{P^{(3,1)}}$ are monomially equivalent via
$(x_0, x_1, x_2) \mapsto (x_0^{-1} x_1, x_2, x_0^{-1})$ with column scalar $x_0$. -/
theorem isMonomialEquivalent_polytope21_polytope31_card4 (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = 4) :
    IsMonomialEquivalent
      (toricCode F (polytope21Vertices 0 1))
      (toricCode F polytope31Vertices) := by
  let p21 : Fin 5 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![0, 1, 1]]
  let p31 : Fin 5 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![-1, -1, 0], ![0, 0, 1]]
  have hp21_inj : Function.Injective p21 := by
    intro i j hij
    have h0 := congrFun hij 0; have h1 := congrFun hij 1; have h2 := congrFun hij 2
    dsimp only [p21] at h0 h1 h2
    revert i j h0 h1 h2; decide
  have hp31_inj : Function.Injective p31 := by
    intro i j hij
    have h0 := congrFun hij 0; have h1 := congrFun hij 1; have h2 := congrFun hij 2
    dsimp only [p31] at h0 h1 h2
    revert i j h0 h1 h2; decide
  classical
  have hpow3 : ∀ w : Fˣ, w ^ (3 : ℕ) = 1 := fun w ↦ by
    have hcard : Fintype.card Fˣ = 3 := by rw [Fintype.card_units, hq]
    rw [← hcard]; exact pow_card_eq_one
  have hsq_eq_inv : ∀ w : Fˣ, w * w = w⁻¹ := fun w ↦ by
    apply mul_left_cancel (a := w)
    calc
      w * (w * w) = w ^ (3 : ℕ) := by rw [pow_succ', pow_succ', pow_one]
      _ = 1 := hpow3 w
      _ = w * w⁻¹ := (mul_inv_cancel w).symm
  let e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ) :=
    { toFun := fun y ↦ ![(y 2)⁻¹, y 0 * (y 2)⁻¹, y 1]
      invFun := fun x ↦ ![(x 0)⁻¹ * x 1, x 2, (x 0)⁻¹]
      left_inv := fun y ↦ by
        funext i; fin_cases i
        · simp
        · simp [mul_comm, mul_left_comm]
        · rfl
      right_inv := fun x ↦ by
        funext i; fin_cases i
        · simp
        · simp [mul_assoc]
        · rfl }
  let u : (Fin 3 → Fˣ) → Fˣ := fun y ↦ (y 2)⁻¹
  let e21 : Fin 5 ≃ polytope21Vertices 0 1 :=
    Equiv.ofBijective (fun i ↦ ⟨p21 i, by fin_cases i <;> simp [p21, polytope21Vertices_def]⟩)
      ⟨fun i j h ↦ hp21_inj (congrArg Subtype.val h), fun q ↦ by
        have hq' := q.2
        simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with h | h | h | h | h
        · exact ⟨0, Subtype.ext h.symm⟩
        · exact ⟨1, Subtype.ext h.symm⟩
        · exact ⟨2, Subtype.ext h.symm⟩
        · exact ⟨3, Subtype.ext h.symm⟩
        · exact ⟨4, Subtype.ext h.symm⟩⟩
  let e31 : Fin 5 ≃ polytope31Vertices :=
    Equiv.ofBijective (fun i ↦ ⟨p31 i, by fin_cases i <;> simp [p31, polytope31Vertices_def]⟩)
      ⟨fun i j h ↦ hp31_inj (congrArg Subtype.val h), fun q ↦ by
        have hq' := q.2
        simp only [polytope31Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with h | h | h | h | h
        · exact ⟨2, Subtype.ext h.symm⟩
        · exact ⟨0, Subtype.ext h.symm⟩
        · exact ⟨1, Subtype.ext h.symm⟩
        · exact ⟨3, Subtype.ext h.symm⟩
        · exact ⟨4, Subtype.ext h.symm⟩⟩
  let σ : polytope21Vertices 0 1 ≃ polytope31Vertices := e21.symm.trans e31
  refine isMonomialEquivalent_toricCode_of_row_equiv u e σ fun p x ↦ ?_
  obtain ⟨i, rfl⟩ := e21.surjective p
  have hσ : (σ (e21 i)).1 = p31 i := by
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have he21 : (e21 i).1 = p21 i := rfl
  have hu : u (e.symm x) = x 0 := by simp [u, e]
  have he0 : e.symm x 0 = (x 0)⁻¹ * x 1 := rfl
  have he1 : e.symm x 1 = x 2 := rfl
  have he2 : e.symm x 2 = (x 0)⁻¹ := rfl
  rw [hσ, he21, hu, toricMonomial_eq_coe_unit, toricMonomial_eq_coe_unit, ← Units.val_mul]
  congr 1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by fin_cases i <;> simp) with
    rfl | rfl | rfl | rfl | rfl
  · change x 0 * toricMonomialUnit F ![0, 0, 0] (e.symm x) = toricMonomialUnit F ![1, 0, 0] x
    simp [toricMonomialUnit_def, Fin.prod_univ_three]
  · change x 0 * toricMonomialUnit F ![1, 0, 0] (e.symm x) = toricMonomialUnit F ![0, 1, 0] x
    simp [toricMonomialUnit_def, Fin.prod_univ_three, he0]
  · change x 0 * toricMonomialUnit F ![0, 0, 1] (e.symm x) = toricMonomialUnit F ![0, 0, 0] x
    simp [toricMonomialUnit_def, Fin.prod_univ_three, he2]
  · change x 0 * toricMonomialUnit F ![-1, 0, 0] (e.symm x) = toricMonomialUnit F ![-1, -1, 0] x
    simp only [toricMonomialUnit_def, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      zpow_neg, zpow_one, zpow_zero, mul_one, he0, mul_inv_rev, inv_inv]
    calc
      x 0 * ((x 1)⁻¹ * x 0) = (x 0 * x 0) * (x 1)⁻¹ := by ac_rfl
      _ = (x 0)⁻¹ * (x 1)⁻¹ := by rw [hsq_eq_inv]
  · change x 0 * toricMonomialUnit F ![0, 1, 1] (e.symm x) = toricMonomialUnit F ![0, 0, 1] x
    simp only [toricMonomialUnit_def, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      zpow_zero, zpow_one, one_mul, he1, he2]
    calc
      x 0 * (x 2 * (x 0)⁻¹) = (x 0 * (x 0)⁻¹) * x 2 := by ac_rfl
      _ = x 2 := by rw [mul_inv_cancel, one_mul]

/-- **Erratum 4 refutation (`sec. 4.2`, Proposition 4.2.4 at $q = 4$)**: over any finite field $F$
of cardinality $4$, the claim that $C_{P^{(2,1)}(s, t)}$ and $C_{P^{(3,1)}}$ are never monomially
equivalent fails at $(s, t) = (0, 1)$ ($0 \le s \le t / 2$, $\gcd(s, t) = 1$). -/
theorem not_paper_prop_524_21_31_card4 (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = 4) :
    ¬ (∀ s t : ℤ, 0 ≤ s → 2 * s ≤ t → 1 ≤ t → IsCoprime s t →
      ¬ IsMonomialEquivalent
          (toricCode F (polytope21Vertices s t))
          (toricCode F polytope31Vertices)) := by
  intro hall
  exact hall 0 1 (by decide) (by decide) (by decide) (isCoprime_zero_left.mpr isUnit_one)
    (isMonomialEquivalent_polytope21_polytope31_card4 F hq)

private lemma not_isMonomialEquivalent_polytope21_zero_one_polytope31
    (F : Type*) [Field F] [Fintype F] (hq : 5 ≤ Fintype.card F) :
    ¬ IsMonomialEquivalent
        (toricCode F (polytope21Vertices 0 1))
        (toricCode F polytope31Vertices) := by
  classical
  intro heq_orig
  have heq := heq_orig.symm
  rw [isMonomialEquivalent_iff] at heq
  obtain ⟨u, e, hmap⟩ := heq
  let verts : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0]]
  have hverts_mem : ∀ i : Fin 4, verts i ∈ polytope31Vertices := by
    intro i; fin_cases i <;> simp [verts, polytope31Vertices_def]
  have hdecomp : ∀ i : Fin 4, ∃ (A B : Fˣ → F), ∀ y : Fin 3 → Fˣ,
      (u (e.symm y) : F) * toricMonomial F (verts i) (e.symm y) =
        A (y 0) + B (y 1) * (y 2 : F) := by
    intro i
    let p : polytope31Vertices := ⟨verts i, hverts_mem i⟩
    let w₁ : (Fin 3 → Fˣ) → F := toricPolyEval F (Pi.single p 1)
    have hw₂_mem : monomialEquiv u e w₁ ∈ toricCode F (polytope21Vertices 0 1) := by
      rw [← hmap]; exact ⟨w₁, (mem_toricCode_iff F).mpr ⟨Pi.single p 1, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := (mem_toricCode_iff F).mp hw₂_mem
    let q₀ : polytope21Vertices 0 1 := ⟨![0, 0, 0], by simp [polytope21Vertices_def]⟩
    let q₁ : polytope21Vertices 0 1 := ⟨![1, 0, 0], by simp [polytope21Vertices_def]⟩
    let q₂ : polytope21Vertices 0 1 := ⟨![0, 0, 1], by simp [polytope21Vertices_def]⟩
    let q₃ : polytope21Vertices 0 1 := ⟨![-1, 0, 0], by simp [polytope21Vertices_def]⟩
    let q₄ : polytope21Vertices 0 1 := ⟨![0, 1, 1], by simp [polytope21Vertices_def]⟩
    have h01 : q₀ ∉ ({q₁, q₂, q₃, q₄} : Finset (polytope21Vertices 0 1)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, q₀, q₁, q₂, q₃, q₄,
        not_or]
      exact ⟨fun h ↦ absurd (congrFun h 0) (by decide),
        fun h ↦ absurd (congrFun h 2) (by decide),
        fun h ↦ absurd (congrFun h 0) (by decide),
        fun h ↦ absurd (congrFun h 2) (by decide)⟩
    have h12 : q₁ ∉ ({q₂, q₃, q₄} : Finset (polytope21Vertices 0 1)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, q₁, q₂, q₃, q₄, not_or]
      exact ⟨fun h ↦ absurd (congrFun h 0) (by decide),
        fun h ↦ absurd (congrFun h 0) (by decide),
        fun h ↦ absurd (congrFun h 0) (by decide)⟩
    have h23 : q₂ ∉ ({q₃, q₄} : Finset (polytope21Vertices 0 1)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, q₂, q₃, q₄, not_or]
      exact ⟨fun h ↦ absurd (congrFun h 2) (by decide),
        fun h ↦ absurd (congrFun h 1) (by decide)⟩
    have h34 : q₃ ≠ q₄ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 2) (by decide)
    have huniv : (Finset.univ : Finset (polytope21Vertices 0 1)) = {q₀, q₁, q₂, q₃, q₄} := by
      ext ⟨q, hq'⟩
      simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq'
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      exact hq'
    refine ⟨fun y₀ ↦ c q₀ + c q₁ * (y₀ : F) + c q₃ * (y₀ : F)⁻¹,
      fun y₁ ↦ c q₂ + c q₄ * (y₁ : F), fun y ↦ ?_⟩
    have hy := congrFun hc y
    simp only [monomialEquiv_apply] at hy
    have hw₁_val : w₁ (e.symm y) = toricMonomial F (verts i) (e.symm y) := by
      dsimp only [w₁]
      rw [toricPolyEval_apply, Finset.sum_eq_single p]
      · simp [p]
      · intro q _ hq'; simp [Pi.single_eq_of_ne hq']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [← hw₁_val, ← hy, toricPolyEval_apply, huniv,
      Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_pair h34]
    have hm0 : toricMonomial F q₀.1 y = 1 := by
      simp [q₀, toricMonomialUnit_def, Fin.prod_univ_three]
    have hm1 : toricMonomial F q₁.1 y = (y 0 : F) := by
      simp [q₁, toricMonomialUnit_def, Fin.prod_univ_three]
    have hm2 : toricMonomial F q₂.1 y = (y 2 : F) := by
      simp [q₂, toricMonomialUnit_def, Fin.prod_univ_three]
    have hm3 : toricMonomial F q₃.1 y = (y 0 : F)⁻¹ := by
      simp [q₃, toricMonomialUnit_def, Fin.prod_univ_three]
    have hm4 : toricMonomial F q₄.1 y = (y 1 : F) * (y 2 : F) := by
      simp [q₄, toricMonomialUnit_def, Fin.prod_univ_three]
    rw [hm0, hm1, hm2, hm3, hm4]; ring
  choose A B hP_eq using hdecomp
  have hP_ne : ∀ (i : Fin 4) (y : Fin 3 → Fˣ), A i (y 0) + B i (y 1) * (y 2 : F) ≠ 0 := by
    intro i y; rw [← hP_eq i y]; exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hAB_dich : ∀ i : Fin 4, (∀ y₀ : Fˣ, A i y₀ = 0) ∨ (∀ y₁ : Fˣ, B i y₁ = 0) := by
    intro i
    by_cases hA : ∀ y₀ : Fˣ, A i y₀ = 0
    · exact Or.inl hA
    · right
      push Not at hA
      obtain ⟨y₀, hy₀⟩ := hA
      intro y₁
      by_contra hy₁
      let y₂ : Fˣ := Units.mk0 (-A i y₀ * (B i y₁)⁻¹)
        (mul_ne_zero (neg_ne_zero.mpr hy₀) (inv_ne_zero hy₁))
      apply hP_ne i ![y₀, y₁, y₂]
      change A i y₀ + B i y₁ * (-A i y₀ * (B i y₁)⁻¹) = 0
      field_simp [hy₁]; ring
  let degZ : Fin 4 → ℤ := fun i ↦ if ∀ y₀ : Fˣ, A i y₀ = 0 then 1 else 0
  have hdegZ_bounds : ∀ i : Fin 4, 0 ≤ degZ i ∧ degZ i ≤ 1 := by
    intro i; dsimp only [degZ]; split_ifs <;> omega
  have hslice_z : ∀ i : Fin 4, ∃ C : Fˣ, ∀ z : Fˣ,
      (u (e.symm ![1, 1, z]) : F) * toricMonomial F (verts i) (e.symm ![1, 1, z]) =
        (C : F) * ((z ^ degZ i : Fˣ) : F) := by
    intro i
    by_cases hA : ∀ y₀ : Fˣ, A i y₀ = 0
    · have hB1 : B i 1 ≠ 0 := by
        have h := hP_ne i ![1, 1, 1]
        change A i 1 + B i 1 * (1 : F) ≠ 0 at h
        simpa [hA 1] using h
      refine ⟨Units.mk0 (B i 1) hB1, fun z ↦ ?_⟩
      have h := hP_eq i ![1, 1, z]
      change (u (e.symm ![1, 1, z]) : F) * toricMonomial F (verts i) (e.symm ![1, 1, z]) =
        A i 1 + B i 1 * (z : F) at h
      rw [h, hA 1, zero_add]
      simp [degZ, hA]
    · have hB : ∀ y₁ : Fˣ, B i y₁ = 0 := (hAB_dich i).resolve_left hA
      have hA1 : A i 1 ≠ 0 := by
        have h := hP_ne i ![1, 1, 1]
        change A i 1 + B i 1 * (1 : F) ≠ 0 at h
        simpa [hB 1] using h
      refine ⟨Units.mk0 (A i 1) hA1, fun z ↦ ?_⟩
      have h := hP_eq i ![1, 1, z]
      change (u (e.symm ![1, 1, z]) : F) * toricMonomial F (verts i) (e.symm ![1, 1, z]) =
        A i 1 + B i 1 * (z : F) at h
      rw [h, hB 1, zero_mul, add_zero]
      simp [degZ, hA]
  choose C hC using hslice_z
  have hrel_z : ∀ z : Fˣ,
      (C 1 * C 2 * C 3) * z ^ (degZ 1 + degZ 2 + degZ 3) = (C 0 ^ 3) * z ^ (3 * degZ 0) := by
    intro z
    apply Units.ext
    have h0 := hC 0 z; have h1 := hC 1 z; have h2 := hC 2 z; have h3 := hC 3 z
    have hm_prod : toricMonomial F (verts 1) (e.symm ![1, 1, z]) *
        toricMonomial F (verts 2) (e.symm ![1, 1, z]) *
        toricMonomial F (verts 3) (e.symm ![1, 1, z]) =
        toricMonomial F (verts 0) (e.symm ![1, 1, z]) ^ 3 := by
      change toricMonomial F ![1, 0, 0] (e.symm ![1, 1, z]) *
          toricMonomial F ![0, 1, 0] (e.symm ![1, 1, z]) *
          toricMonomial F ![-1, -1, 0] (e.symm ![1, 1, z]) =
          toricMonomial F ![0, 0, 0] (e.symm ![1, 1, z]) ^ 3
      simp only [toricMonomial_eq_coe_unit, ← Units.val_mul, ← Units.val_pow_eq_pow_val]
      congr 1
      have h100 : toricMonomialUnit F ![1, 0, 0] (e.symm ![1, 1, z]) = e.symm ![1, 1, z] 0 := by
        simp [toricMonomialUnit_def, Fin.prod_univ_three]
      have h010 : toricMonomialUnit F ![0, 1, 0] (e.symm ![1, 1, z]) = e.symm ![1, 1, z] 1 := by
        simp [toricMonomialUnit_def, Fin.prod_univ_three]
      have hm11 : toricMonomialUnit F ![-1, -1, 0] (e.symm ![1, 1, z]) =
          (e.symm ![1, 1, z] 0)⁻¹ * (e.symm ![1, 1, z] 1)⁻¹ := by
        simp [toricMonomialUnit_def, Fin.prod_univ_three]
      have h000 : toricMonomialUnit F ![0, 0, 0] (e.symm ![1, 1, z]) = 1 := by
        simp [toricMonomialUnit_def, Fin.prod_univ_three]
      rw [h100, h010, hm11, h000, one_pow]
      calc
        e.symm ![1, 1, z] 0 * e.symm ![1, 1, z] 1 *
            ((e.symm ![1, 1, z] 0)⁻¹ * (e.symm ![1, 1, z] 1)⁻¹)
            = (e.symm ![1, 1, z] 0 * (e.symm ![1, 1, z] 0)⁻¹) *
                (e.symm ![1, 1, z] 1 * (e.symm ![1, 1, z] 1)⁻¹) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one]
    have hmul :
        ((C 1 : F) * ((z ^ degZ 1 : Fˣ) : F)) *
        ((C 2 : F) * ((z ^ degZ 2 : Fˣ) : F)) *
        ((C 3 : F) * ((z ^ degZ 3 : Fˣ) : F)) =
        ((C 0 : F) * ((z ^ degZ 0 : Fˣ) : F)) ^ 3 := by
      rw [← h0, ← h1, ← h2, ← h3]
      calc
        ((u (e.symm ![1, 1, z]) : F) * toricMonomial F (verts 1) (e.symm ![1, 1, z])) *
            ((u (e.symm ![1, 1, z]) : F) * toricMonomial F (verts 2) (e.symm ![1, 1, z])) *
            ((u (e.symm ![1, 1, z]) : F) * toricMonomial F (verts 3) (e.symm ![1, 1, z]))
            = (u (e.symm ![1, 1, z]) : F) ^ 3 *
                (toricMonomial F (verts 1) (e.symm ![1, 1, z]) *
                  toricMonomial F (verts 2) (e.symm ![1, 1, z]) *
                  toricMonomial F (verts 3) (e.symm ![1, 1, z])) := by ring
        _ = (u (e.symm ![1, 1, z]) : F) ^ 3 *
              toricMonomial F (verts 0) (e.symm ![1, 1, z]) ^ 3 := by rw [hm_prod]
        _ = ((u (e.symm ![1, 1, z]) : F) * toricMonomial F (verts 0) (e.symm ![1, 1, z])) ^ 3 := by
              ring
    have hlhs : (((C 1 * C 2 * C 3) * z ^ (degZ 1 + degZ 2 + degZ 3) : Fˣ) : F) =
        ((C 1 : F) * ((z ^ degZ 1 : Fˣ) : F)) *
        ((C 2 : F) * ((z ^ degZ 2 : Fˣ) : F)) *
        ((C 3 : F) * ((z ^ degZ 3 : Fˣ) : F)) := by
      simp only [_root_.zpow_add, Units.val_mul]; ring
    have hrhs : (((C 0 ^ 3) * z ^ (3 * degZ 0) : Fˣ) : F) =
        ((C 0 : F) * ((z ^ degZ 0 : Fˣ) : F)) ^ 3 := by
      rw [show 3 * degZ 0 = (3 : ℕ) * degZ 0 by norm_num, mul_comm ((3 : ℕ) : ℤ),
        _root_.zpow_mul, _root_.zpow_natCast]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]; ring
    rw [hlhs, hrhs, hmul]
  have hC_eq : C 1 * C 2 * C 3 = C 0 ^ 3 := by simpa using hrel_z 1
  have hz_pow_eq : ∀ z : Fˣ, z ^ (degZ 1 + degZ 2 + degZ 3) = z ^ (3 * degZ 0) := fun z ↦ by
    apply mul_left_cancel (a := C 1 * C 2 * C 3)
    have hz := hrel_z z
    rwa [← hC_eq] at hz
  have hdeg_eq : degZ 1 + degZ 2 + degZ 3 = 3 * degZ 0 := by
    obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf ξ = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card, Fintype.card_units]
    have hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (degZ 1 + degZ 2 + degZ 3 - 3 * degZ 0) := by
      rw [← hord]; refine orderOf_dvd_iff_zpow_eq_one.mpr ?_
      rw [_root_.zpow_sub, hz_pow_eq ξ, mul_inv_cancel]
    have hb0 := hdegZ_bounds 0; have hb1 := hdegZ_bounds 1
    have hb2 := hdegZ_bounds 2; have hb3 := hdegZ_bounds 3
    have h0 := eq_zero_of_dvd_of_lt (by omega) hdvd (by omega) (by omega)
    omega
  by_cases hA0 : ∀ y₀ : Fˣ, A 0 y₀ = 0
  · have hd0 : degZ 0 = 1 := by simp [degZ, hA0]
    have hb1 := hdegZ_bounds 1; have hb2 := hdegZ_bounds 2; have hb3 := hdegZ_bounds 3
    have hd1 : degZ 1 = 1 := by omega
    have hd2 : degZ 2 = 1 := by omega
    have hA1 : ∀ y₀ : Fˣ, A 1 y₀ = 0 := by by_contra h; simp [degZ, h] at hd1
    have hA2 : ∀ y₀ : Fˣ, A 2 y₀ = 0 := by by_contra h; simp [degZ, h] at hd2
    have hB0_ne : ∀ y₁ : Fˣ, B 0 y₁ ≠ 0 := fun y₁ ↦ by
      have h := hP_ne 0 ![1, y₁, 1]
      change A 0 1 + B 0 y₁ * (1 : F) ≠ 0 at h
      simpa [hA0 1] using h
    have hx0_ratio : ∀ y : Fin 3 → Fˣ, (e.symm y 0 : F) = B 1 (y 1) / B 0 (y 1) := by
      intro y
      have e0 := hP_eq 0 y; have e1 := hP_eq 1 y
      rw [hA0 (y 0), zero_add] at e0; rw [hA1 (y 0), zero_add] at e1
      have hm0 : toricMonomial F (verts 0) (e.symm y) = 1 := by
        simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
      have hm1 : toricMonomial F (verts 1) (e.symm y) = (e.symm y 0 : F) := by
        simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
      rw [hm0, mul_one] at e0; rw [hm1] at e1
      rw [eq_div_iff (hB0_ne (y 1))]
      have hz_ne : (y 2 : F) ≠ 0 := Units.ne_zero _
      apply mul_right_cancel₀ hz_ne
      calc
        (e.symm y 0 : F) * B 0 (y 1) * (y 2 : F)
            = (e.symm y 0 : F) * (B 0 (y 1) * (y 2 : F)) := by ring
        _ = (e.symm y 0 : F) * (u (e.symm y) : F) := by rw [← e0]
        _ = (u (e.symm y) : F) * (e.symm y 0 : F) := by ring
        _ = B 1 (y 1) * (y 2 : F) := e1
    have hx1_ratio : ∀ y : Fin 3 → Fˣ, (e.symm y 1 : F) = B 2 (y 1) / B 0 (y 1) := by
      intro y
      have e0 := hP_eq 0 y; have e2 := hP_eq 2 y
      rw [hA0 (y 0), zero_add] at e0; rw [hA2 (y 0), zero_add] at e2
      have hm0 : toricMonomial F (verts 0) (e.symm y) = 1 := by
        simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
      have hm2 : toricMonomial F (verts 2) (e.symm y) = (e.symm y 1 : F) := by
        simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
      rw [hm0, mul_one] at e0; rw [hm2] at e2
      rw [eq_div_iff (hB0_ne (y 1))]
      have hz_ne : (y 2 : F) ≠ 0 := Units.ne_zero _
      apply mul_right_cancel₀ hz_ne
      calc
        (e.symm y 1 : F) * B 0 (y 1) * (y 2 : F)
            = (e.symm y 1 : F) * (B 0 (y 1) * (y 2 : F)) := by ring
        _ = (e.symm y 1 : F) * (u (e.symm y) : F) := by rw [← e0]
        _ = (u (e.symm y) : F) * (e.symm y 1 : F) := by ring
        _ = B 2 (y 1) * (y 2 : F) := e2
    let g : Fˣ × Fˣ → Fˣ := fun ab ↦ e ![ab.1, ab.2, 1] 1
    have hg_inj : Function.Injective g := by
      intro ab₁ ab₂ hab
      have h0_1 := hx0_ratio (e ![ab₁.1, ab₁.2, 1])
      have h0_2 := hx0_ratio (e ![ab₂.1, ab₂.2, 1])
      have h1_1 := hx1_ratio (e ![ab₁.1, ab₁.2, 1])
      have h1_2 := hx1_ratio (e ![ab₂.1, ab₂.2, 1])
      rw [e.symm_apply_apply] at h0_1 h0_2 h1_1 h1_2
      change (ab₁.1 : F) = B 1 (g ab₁) / B 0 (g ab₁) at h0_1
      change (ab₂.1 : F) = B 1 (g ab₂) / B 0 (g ab₂) at h0_2
      change (ab₁.2 : F) = B 2 (g ab₁) / B 0 (g ab₁) at h1_1
      change (ab₂.2 : F) = B 2 (g ab₂) / B 0 (g ab₂) at h1_2
      rw [hab] at h0_1 h1_1
      exact Prod.ext (Units.ext (h0_1.trans h0_2.symm)) (Units.ext (h1_1.trans h1_2.symm))
    have hle := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_prod, Fintype.card_units] at hle
    nlinarith [show 4 ≤ Fintype.card F - 1 by omega]
  · have hd0 : degZ 0 = 0 := by simp [degZ, hA0]
    have hb1 := hdegZ_bounds 1; have hb2 := hdegZ_bounds 2; have hb3 := hdegZ_bounds 3
    have hd1 : degZ 1 = 0 := by omega
    have hd2 : degZ 2 = 0 := by omega
    have hnotA1 : ¬ (∀ y₀ : Fˣ, A 1 y₀ = 0) := fun h ↦ by simp [degZ, h] at hd1
    have hnotA2 : ¬ (∀ y₀ : Fˣ, A 2 y₀ = 0) := fun h ↦ by simp [degZ, h] at hd2
    have hB0 : ∀ y₁ : Fˣ, B 0 y₁ = 0 := (hAB_dich 0).resolve_left hA0
    have hB1 : ∀ y₁ : Fˣ, B 1 y₁ = 0 := (hAB_dich 1).resolve_left hnotA1
    have hB2 : ∀ y₁ : Fˣ, B 2 y₁ = 0 := (hAB_dich 2).resolve_left hnotA2
    have hA0_ne : ∀ y₀ : Fˣ, A 0 y₀ ≠ 0 := fun y₀ ↦ by
      have h := hP_ne 0 ![y₀, 1, 1]
      change A 0 y₀ + B 0 1 * (1 : F) ≠ 0 at h
      simpa [hB0 1] using h
    have hx0_ratio : ∀ y : Fin 3 → Fˣ, (e.symm y 0 : F) = A 1 (y 0) / A 0 (y 0) := by
      intro y
      have e0 := hP_eq 0 y; have e1 := hP_eq 1 y
      rw [hB0 (y 1), zero_mul, add_zero] at e0; rw [hB1 (y 1), zero_mul, add_zero] at e1
      have hm0 : toricMonomial F (verts 0) (e.symm y) = 1 := by
        simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
      have hm1 : toricMonomial F (verts 1) (e.symm y) = (e.symm y 0 : F) := by
        simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
      rw [hm0, mul_one] at e0; rw [hm1] at e1
      rw [eq_div_iff (hA0_ne (y 0)), ← e0, ← e1]; ring
    have hx1_ratio : ∀ y : Fin 3 → Fˣ, (e.symm y 1 : F) = A 2 (y 0) / A 0 (y 0) := by
      intro y
      have e0 := hP_eq 0 y; have e2 := hP_eq 2 y
      rw [hB0 (y 1), zero_mul, add_zero] at e0; rw [hB2 (y 1), zero_mul, add_zero] at e2
      have hm0 : toricMonomial F (verts 0) (e.symm y) = 1 := by
        simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
      have hm2 : toricMonomial F (verts 2) (e.symm y) = (e.symm y 1 : F) := by
        simp [verts, toricMonomialUnit_def, Fin.prod_univ_three]
      rw [hm0, mul_one] at e0; rw [hm2] at e2
      rw [eq_div_iff (hA0_ne (y 0)), ← e0, ← e2]; ring
    let g : Fˣ × Fˣ → Fˣ := fun ab ↦ e ![ab.1, ab.2, 1] 0
    have hg_inj : Function.Injective g := by
      intro ab₁ ab₂ hab
      have h0_1 := hx0_ratio (e ![ab₁.1, ab₁.2, 1])
      have h0_2 := hx0_ratio (e ![ab₂.1, ab₂.2, 1])
      have h1_1 := hx1_ratio (e ![ab₁.1, ab₁.2, 1])
      have h1_2 := hx1_ratio (e ![ab₂.1, ab₂.2, 1])
      rw [e.symm_apply_apply] at h0_1 h0_2 h1_1 h1_2
      change (ab₁.1 : F) = A 1 (g ab₁) / A 0 (g ab₁) at h0_1
      change (ab₂.1 : F) = A 1 (g ab₂) / A 0 (g ab₂) at h0_2
      change (ab₁.2 : F) = A 2 (g ab₁) / A 0 (g ab₁) at h1_1
      change (ab₂.2 : F) = A 2 (g ab₂) / A 0 (g ab₂) at h1_2
      rw [hab] at h0_1 h1_1
      exact Prod.ext (Units.ext (h0_1.trans h0_2.symm)) (Units.ext (h1_1.trans h1_2.symm))
    have hle := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_prod, Fintype.card_units] at hle
    nlinarith [show 4 ≤ Fintype.card F - 1 by omega]

/-- **Repaired Proposition 4.2.4 (`sec. 4.2`, $(2,1)$ vs $(3,1)$)**: for all $q \ge 5$, $t \ge 1$,
and $\gcd(s, t) = 1$, $C_{P^{(2,1)}(s, t)}$ and $C_{P^{(3,1)}}$ are not monomially equivalent.
(This bound $q \ge 5$ is sharp: see `isMonomialEquivalent_polytope21_polytope31_card4` for the
$q = 4$ counterexample.) -/
theorem not_isMonomialEquivalent_polytope21_polytope31 (F : Type*) [Field F] [Fintype F]
    (hq : 5 ≤ Fintype.card F) {s t : ℤ} (ht : 1 ≤ t) (_hcop : IsCoprime s t) :
    ¬ IsMonomialEquivalent
        (toricCode F (polytope21Vertices s t))
        (toricCode F polytope31Vertices) := by
  classical
  intro heq
  have hg_eq1 : Nat.gcd t.natAbs (Fintype.card F - 1) = 1 := by
    by_contra hg_ne1
    let g := Nat.gcd t.natAbs (Fintype.card F - 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega))
    have hg_ge2 : 2 ≤ g := by omega
    obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf ξ = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card, Fintype.card_units]
    have hg_dvd_q1 : g ∣ (Fintype.card F - 1) := Nat.gcd_dvd_right _ _
    have hg_dvd_t : g ∣ t.natAbs := Nat.gcd_dvd_left _ _
    let k := (Fintype.card F - 1) / g
    have hk_mul : k * g = Fintype.card F - 1 := Nat.div_mul_cancel hg_dvd_q1
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hpos
      · exfalso; rw [hk0, zero_mul] at hk_mul; omega
      · exact hpos
    have hk_lt : k < orderOf ξ := by
      rw [hord]
      nlinarith
    let ζ : Fˣ := ξ ^ k
    have hζ_ne1 : ζ ≠ 1 := pow_ne_one_of_lt_orderOf hk_pos.ne' hk_lt
    have hζ_pow_t : ζ ^ t = 1 := by
      have ht_eq : t = (t.natAbs : ℤ) := (Int.natAbs_of_nonneg (by omega)).symm
      rw [ht_eq, _root_.zpow_natCast]
      obtain ⟨m, hm⟩ := hg_dvd_t
      dsimp only [ζ]
      rw [← pow_mul, hm, ← mul_assoc, hk_mul, pow_mul, ← Fintype.card_units, pow_card_eq_one,
        one_pow]
    have heq_symm := heq.symm
    rw [isMonomialEquivalent_iff] at heq_symm
    obtain ⟨u, e, hmap⟩ := heq_symm
    have hsame_col : ∀ p : polytope31Vertices,
        (u (e.symm ![1, 1, 1]) : F) * toricMonomial F p.1 (e.symm ![1, 1, 1]) =
          (u (e.symm ![1, ζ, 1]) : F) * toricMonomial F p.1 (e.symm ![1, ζ, 1]) := by
      intro p
      let w₁ : (Fin 3 → Fˣ) → F := toricPolyEval F (Pi.single p 1)
      have hw₂_mem : monomialEquiv u e w₁ ∈ toricCode F (polytope21Vertices s t) := by
        rw [← hmap]; exact ⟨w₁, (mem_toricCode_iff F).mpr ⟨Pi.single p 1, rfl⟩, rfl⟩
      obtain ⟨c, hc⟩ := (mem_toricCode_iff F).mp hw₂_mem
      have hy_val : ∀ y : Fin 3 → Fˣ,
          (u (e.symm y) : F) * toricMonomial F p.1 (e.symm y) = toricPolyEval F c y := by
        intro y
        have hy := congrFun hc y
        simp only [monomialEquiv_apply] at hy
        have hw₁_val : w₁ (e.symm y) = toricMonomial F p.1 (e.symm y) := by
          dsimp only [w₁]
          rw [toricPolyEval_apply, Finset.sum_eq_single p]
          · simp
          · intro q _ hq'; simp [Pi.single_eq_of_ne hq']
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [← hw₁_val, hy]
      rw [hy_val ![1, 1, 1], hy_val ![1, ζ, 1], toricPolyEval_apply, toricPolyEval_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      have hq_mem := q.2
      simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq_mem
      rcases hq_mem with h | h | h | h | h <;> rw [h]
      · simp [toricMonomialUnit_def, Fin.prod_univ_three]
      · simp [toricMonomialUnit_def, Fin.prod_univ_three]
      · simp [toricMonomialUnit_def, Fin.prod_univ_three]
      · simp [toricMonomialUnit_def, Fin.prod_univ_three]
      · simp [toricMonomialUnit_def, Fin.prod_univ_three, hζ_pow_t]
    have hu_eq : (u (e.symm ![1, 1, 1]) : F) = (u (e.symm ![1, ζ, 1]) : F) := by
      have h := hsame_col ⟨![0, 0, 0], by simp [polytope31Vertices_def]⟩
      simpa [toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three] using h
    have hx0 : e.symm ![1, 1, 1] 0 = e.symm ![1, ζ, 1] 0 := by
      have h := hsame_col ⟨![1, 0, 0], by simp [polytope31Vertices_def]⟩
      have h1 : toricMonomial F ![1, 0, 0] (e.symm ![1, 1, 1]) = (e.symm ![1, 1, 1] 0 : F) := by
        simp [toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three]
      have h2 : toricMonomial F ![1, 0, 0] (e.symm ![1, ζ, 1]) = (e.symm ![1, ζ, 1] 0 : F) := by
        simp [toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three]
      dsimp only at h; rw [h1, h2, hu_eq] at h
      exact Units.ext (mul_left_cancel₀ (Units.ne_zero (u (e.symm ![1, ζ, 1]))) h)
    have hx1 : e.symm ![1, 1, 1] 1 = e.symm ![1, ζ, 1] 1 := by
      have h := hsame_col ⟨![0, 1, 0], by simp [polytope31Vertices_def]⟩
      have h1 : toricMonomial F ![0, 1, 0] (e.symm ![1, 1, 1]) = (e.symm ![1, 1, 1] 1 : F) := by
        simp [toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three]
      have h2 : toricMonomial F ![0, 1, 0] (e.symm ![1, ζ, 1]) = (e.symm ![1, ζ, 1] 1 : F) := by
        simp [toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three]
      dsimp only at h; rw [h1, h2, hu_eq] at h
      exact Units.ext (mul_left_cancel₀ (Units.ne_zero (u (e.symm ![1, ζ, 1]))) h)
    have hx2 : e.symm ![1, 1, 1] 2 = e.symm ![1, ζ, 1] 2 := by
      have h := hsame_col ⟨![0, 0, 1], by simp [polytope31Vertices_def]⟩
      have h1 : toricMonomial F ![0, 0, 1] (e.symm ![1, 1, 1]) = (e.symm ![1, 1, 1] 2 : F) := by
        simp [toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three]
      have h2 : toricMonomial F ![0, 0, 1] (e.symm ![1, ζ, 1]) = (e.symm ![1, ζ, 1] 2 : F) := by
        simp [toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three]
      dsimp only at h; rw [h1, h2, hu_eq] at h
      exact Units.ext (mul_left_cancel₀ (Units.ne_zero (u (e.symm ![1, ζ, 1]))) h)
    have he_eq : e.symm ![1, 1, 1] = e.symm ![1, ζ, 1] := by
      funext i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
      · exact hx0
      · exact hx1
      · exact hx2
    have hy_eq := e.symm.injective he_eq
    exact hζ_ne1 (congrFun hy_eq 1).symm
  have heq_s1 : IsMonomialEquivalent
      (toricCode F (polytope21Vertices s t))
      (toricCode F (polytope21Vertices s 1)) := by
    rw [isMonomialEquivalent_polytope21_right F (by omega) ht (by decide)]
    rw [hg_eq1]; simp
  have heq_01 : IsMonomialEquivalent
      (toricCode F (polytope21Vertices s 1))
      (toricCode F (polytope21Vertices 0 1)) := by
    rw [isMonomialEquivalent_polytope21_left F hq (by decide)
      (Nat.gcd_one_right _) (Nat.gcd_one_right _)]
    left
    have h1 : Nat.gcd (1 : ℤ).natAbs (Fintype.card F - 1) = 1 := by simp
    rw [h1]; exact one_dvd _
  exact not_isMonomialEquivalent_polytope21_zero_one_polytope31 F hq
    ((heq_01.symm.trans heq_s1.symm).trans heq)

end Sig21Vs31

/-! ### 4. Unimodular equivalence $P^{(2,2)} \simeq P^{(3,2)}(1, -1)$ and $(3, 1)$ separations -/

section Polytope22BridgeAndSig31

/-- **Unimodular affine equivalence $P^{(2,2)} \simeq P^{(3,2)}(1, -1)$**: the affine
transformation $p \mapsto \begin{pmatrix} 1 & 0 & 0 \\ -1 & -1 & -1 \\ 0 & 1 & 0 \end{pmatrix} p
+ (0, 1, 0)$ in $\mathrm{AGL}(3, \mathbb{Z})$ maps `polytope22Vertices` onto
`polytope32Vertices 1 (-1)`. -/
theorem affineGLEquiv_polytope22_polytope32_one_neg_one :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ),
      polytope32Vertices 1 (-1) =
        polytope22Vertices.image fun p ↦
          Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) p + v := by
  classical
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; -1, -1, -1; 0, 1, 0]
  let Minv : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, 1; -1, -1, -1]
  have h1 : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  let A : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨M, Minv, h1, h2⟩
  refine ⟨A, ![0, 1, 0], ?_⟩
  have hp0 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 0] + ![0, 1, 0] = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp1 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] + ![0, 1, 0] = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp2 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 1, 0] + ![0, 1, 0] = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp3 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 1, 0] + ![0, 1, 0] =
      ![1, -1, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp4 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 1] + ![0, 1, 0] = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  simp only [polytope22Vertices_def, polytope32Vertices_def, Finset.image_insert,
    Finset.image_singleton, hp0, hp1, hp2, hp3, hp4]
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma isMonomialEquivalent_polytope22_polytope32_one_neg_one (F : Type*) [Field F] :
    IsMonomialEquivalent
      (toricCode F polytope22Vertices)
      (toricCode F (polytope32Vertices 1 (-1))) := by
  obtain ⟨A, v, hS⟩ := affineGLEquiv_polytope22_polytope32_one_neg_one
  exact isMonomialEquivalent_toricCode_of_affine_gl (F := F) A v _ _ hS

/-- General $(3, 1)$ vs $P^{(3,2)}(s, t)$ separation for all $q \ge 4$, $t \ne 0$, and
$\gcd(s, t) = 1$ (valid without positivity of $s, t$, so it applies simultaneously to
$P^{(3,2)}(1, -1) \simeq P^{(2,2)}$). -/
theorem not_isMonomialEquivalent_polytope31_polytope32_of_ne_zero (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t : ℤ}
    (ht : t ≠ 0) (hgcd : Nat.gcd s.natAbs t.natAbs = 1) :
    ¬ IsMonomialEquivalent
        (toricCode F polytope31Vertices)
        (toricCode F (polytope32Vertices s t)) := by
  classical
  intro heq
  obtain ⟨σ, hσ_inj, hσ_rel⟩ := exists_polytope32_character_relation hq ht hgcd heq
  let p₀ : polytope31Vertices := ⟨![0, 0, 0], by simp [polytope31Vertices_def]⟩
  let p₁ : polytope31Vertices := ⟨![1, 0, 0], by simp [polytope31Vertices_def]⟩
  let p₂ : polytope31Vertices := ⟨![0, 1, 0], by simp [polytope31Vertices_def]⟩
  let p₃ : polytope31Vertices := ⟨![-1, -1, 0], by simp [polytope31Vertices_def]⟩
  have hm_ge3 : (3 : ℤ) ≤ ((Fintype.card F - 1 : ℕ) : ℤ) := by omega
  have h_inj_all : ∀ a b : polytope31Vertices, a ≠ b → σ a ≠ σ b := by
    intro a b hab
    apply hσ_inj a b
    have hex_coord : ∃ i : Fin 3, a.1 i ≠ b.1 i := by
      by_contra hall; push Not at hall; exact hab (Subtype.ext (funext hall))
    obtain ⟨i, hi⟩ := hex_coord
    refine ⟨i, ?_⟩
    have hbound : ∀ (v : Fin 3 → ℤ), v ∈ polytope31Vertices → -1 ≤ v i ∧ v i ≤ 1 := by
      intro v hv
      simp only [polytope31Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide
    have hba := hbound a.1 a.2
    have hbb := hbound b.1 b.2
    exact not_dvd_of_ne_zero_of_lt (by omega) (sub_ne_zero.mpr hi) (by omega) (by omega)
  have hp01 : p₀ ≠ p₁ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 0) (by decide)
  have hp02 : p₀ ≠ p₂ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 1) (by decide)
  have hp03 : p₀ ≠ p₃ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 0) (by decide)
  have hp12 : p₁ ≠ p₂ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 0) (by decide)
  have hp13 : p₁ ≠ p₃ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 0) (by decide)
  have hp23 : p₂ ≠ p₃ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 0) (by decide)
  have hq01 : (σ p₀).1 ≠ (σ p₁).1 := fun h ↦ h_inj_all p₀ p₁ hp01 (Subtype.ext h)
  have hq02 : (σ p₀).1 ≠ (σ p₂).1 := fun h ↦ h_inj_all p₀ p₂ hp02 (Subtype.ext h)
  have hq03 : (σ p₀).1 ≠ (σ p₃).1 := fun h ↦ h_inj_all p₀ p₃ hp03 (Subtype.ext h)
  have hq12 : (σ p₁).1 ≠ (σ p₂).1 := fun h ↦ h_inj_all p₁ p₂ hp12 (Subtype.ext h)
  have hq13 : (σ p₁).1 ≠ (σ p₃).1 := fun h ↦ h_inj_all p₁ p₃ hp13 (Subtype.ext h)
  have hq23 : (σ p₂).1 ≠ (σ p₃).1 := fun h ↦ h_inj_all p₂ p₃ hp23 (Subtype.ext h)
  let w : polytope31Vertices → ℤ := fun p ↦
    if p = p₀ then -3 else if p = p₁ then 1 else if p = p₂ then 1 else if p = p₃ then 1 else 0
  have hw0 : ∑ p : polytope31Vertices, w p = 0 := by
    rw [sum_univ_four_support p₀ p₁ p₂ p₃ hp01 hp02 hp03 hp12 hp13 hp23 w
      (fun p h0 h1 h2 h3 ↦ by simp [w, h0, h1, h2, h3])]
    simp [w, hp01.symm, hp02.symm, hp03.symm, hp12.symm, hp13.symm, hp23.symm]
  have hw_lin : ∀ i : Fin 3, ∑ p : polytope31Vertices, w p * p.1 i = 0 := by
    intro i
    rw [sum_univ_four_support p₀ p₁ p₂ p₃ hp01 hp02 hp03 hp12 hp13 hp23 (fun p ↦ w p * p.1 i)
      (fun p h0 h1 h2 h3 ↦ by simp [w, h0, h1, h2, h3])]
    fin_cases i <;> simp [w, p₀, p₁, p₂, p₃, hp01.symm, hp02.symm, hp03.symm,
      hp12.symm, hp13.symm, hp23.symm]
  have hdvd_i : ∀ i : Fin 3, ((Fintype.card F - 1 : ℕ) : ℤ) ∣
      ((σ p₁).1 i + (σ p₂).1 i + (σ p₃).1 i - 3 * (σ p₀).1 i) := by
    intro i
    have h := hσ_rel w hw0 hw_lin i
    rw [sum_univ_four_support p₀ p₁ p₂ p₃ hp01 hp02 hp03 hp12 hp13 hp23 (fun p ↦ w p * (σ p).1 i)
      (fun p h0 h1 h2 h3 ↦ by simp [w, h0, h1, h2, h3])] at h
    simp only [w, ↓reduceIte, hp01.symm, hp02.symm, hp03.symm, hp12.symm, hp13.symm, hp23.symm] at h
    convert h using 1; ring
  have hz_bound : ∀ a : polytope31Vertices, (σ a).1 2 = 0 ∨ (σ a).1 2 = 1 := by
    intro a
    have ha := (σ a).2
    simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h | h <;> simp [h]
  have hmem_z0 : ∀ a : polytope31Vertices, (σ a).1 2 = 0 →
      (σ a).1 = ![0, 0, 0] ∨ (σ a).1 = ![1, 0, 0] ∨ (σ a).1 = ![0, 1, 0] := by
    intro a haz
    have ha := (σ a).2
    simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h | h <;> simp [h] at haz ⊢
  have hmem_z1 : ∀ a : polytope31Vertices, (σ a).1 2 = 1 →
      (σ a).1 = ![0, 0, 1] ∨ (σ a).1 = ![s, t, 1] := by
    intro a haz
    have ha := (σ a).2
    simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h | h <;> simp [h] at haz ⊢
  rcases eq_or_lt_of_le hq with hq4 | hq5
  · -- `q = 4` (`m = 3`): `3 ∣ ((σ p₁).1 i + (σ p₂).1 i + (σ p₃).1 i)` for `i = 0, 2`!
    have hm3 : ((Fintype.card F - 1 : ℕ) : ℤ) = 3 := by omega
    have hdvd3_z : (3 : ℤ) ∣ ((σ p₁).1 2 + (σ p₂).1 2 + (σ p₃).1 2) := by
      have h := hdvd_i 2; rw [hm3] at h
      rw [show (σ p₁).1 2 + (σ p₂).1 2 + (σ p₃).1 2 =
        ((σ p₁).1 2 + (σ p₂).1 2 + (σ p₃).1 2 - 3 * (σ p₀).1 2) + 3 * (σ p₀).1 2 by ring]
      exact dvd_add h (dvd_mul_right 3 _)
    have hdvd3_x : (3 : ℤ) ∣ ((σ p₁).1 0 + (σ p₂).1 0 + (σ p₃).1 0) := by
      have h := hdvd_i 0; rw [hm3] at h
      rw [show (σ p₁).1 0 + (σ p₂).1 0 + (σ p₃).1 0 =
        ((σ p₁).1 0 + (σ p₂).1 0 + (σ p₃).1 0 - 3 * (σ p₀).1 0) + 3 * (σ p₀).1 0 by ring]
      exact dvd_add h (dvd_mul_right 3 _)
    have hnot_all_z1 : ¬ ((σ p₁).1 2 = 1 ∧ (σ p₂).1 2 = 1 ∧ (σ p₃).1 2 = 1) := by
      rintro ⟨hz1, hz2, hz3⟩
      rcases hmem_z1 p₁ hz1 with h1 | h1 <;>
        rcases hmem_z1 p₂ hz2 with h2 | h2 <;>
        rcases hmem_z1 p₃ hz3 with h3 | h3
      all_goals first
        | exact hq12 (h1.trans h2.symm)
        | exact hq13 (h1.trans h3.symm)
        | exact hq23 (h2.trans h3.symm)
    have hz123_zero : (σ p₁).1 2 = 0 ∧ (σ p₂).1 2 = 0 ∧ (σ p₃).1 2 = 0 := by
      have hz1 := hz_bound p₁; have hz2 := hz_bound p₂; have hz3 := hz_bound p₃
      have hsum0 : (σ p₁).1 2 + (σ p₂).1 2 + (σ p₃).1 2 = 0 :=
        eq_zero_of_dvd_of_lt (by decide) hdvd3_z (by omega) (by omega)
      omega
    rcases hmem_z0 p₁ hz123_zero.1 with h1 | h1 | h1 <;>
      rcases hmem_z0 p₂ hz123_zero.2.1 with h2 | h2 | h2 <;>
      rcases hmem_z0 p₃ hz123_zero.2.2 with h3 | h3 | h3
    all_goals first
      | exact hq12 (h1.trans h2.symm)
      | exact hq13 (h1.trans h3.symm)
      | exact hq23 (h2.trans h3.symm)
      | (rw [h1, h2, h3] at hdvd3_x; exact absurd hdvd3_x (by decide))
  · -- `q ≥ 5` (`m ≥ 4`): `z`-sum equality forces 4 distinct points into `z = 0` or `z = 1`!
    have hz0 := hz_bound p₀; have hz1 := hz_bound p₁
    have hz2 := hz_bound p₂; have hz3 := hz_bound p₃
    have hd2 : (σ p₁).1 2 + (σ p₂).1 2 + (σ p₃).1 2 - 3 * (σ p₀).1 2 = 0 :=
      eq_zero_of_dvd_of_lt (by omega) (hdvd_i 2) (by omega) (by omega)
    have hz_all_eq :
        (σ p₀).1 2 = (σ p₁).1 2 ∧ (σ p₀).1 2 = (σ p₂).1 2 ∧ (σ p₀).1 2 = (σ p₃).1 2 := by
      omega
    rcases hz0 with hz0_val | hz1_val
    · rcases hmem_z0 p₀ hz0_val with h0 | h0 | h0 <;>
        rcases hmem_z0 p₁ (hz_all_eq.1 ▸ hz0_val) with h1 | h1 | h1 <;>
        rcases hmem_z0 p₂ (hz_all_eq.2.1 ▸ hz0_val) with h2 | h2 | h2 <;>
        rcases hmem_z0 p₃ (hz_all_eq.2.2 ▸ hz0_val) with h3 | h3 | h3
      all_goals first
        | exact hq01 (h0.trans h1.symm)
        | exact hq02 (h0.trans h2.symm)
        | exact hq03 (h0.trans h3.symm)
        | exact hq12 (h1.trans h2.symm)
        | exact hq13 (h1.trans h3.symm)
        | exact hq23 (h2.trans h3.symm)
    · rcases hmem_z1 p₀ hz1_val with h0 | h0 <;>
        rcases hmem_z1 p₁ (hz_all_eq.1 ▸ hz1_val) with h1 | h1 <;>
        rcases hmem_z1 p₂ (hz_all_eq.2.1 ▸ hz1_val) with h2 | h2
      all_goals first
        | exact hq01 (h0.trans h1.symm)
        | exact hq02 (h0.trans h2.symm)
        | exact hq12 (h1.trans h2.symm)

/-- **Repaired Proposition 4.2.4 (`sec. 4.2`, $(2,2)$ vs $(3,1)$)**: for all $q \ge 4$,
$C_{P^{(2,2)}}$ and $C_{P^{(3,1)}}$ are not monomially equivalent. -/
theorem not_isMonomialEquivalent_polytope22_polytope31 (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    ¬ IsMonomialEquivalent
        (toricCode F polytope22Vertices)
        (toricCode F polytope31Vertices) := by
  intro heq
  exact not_isMonomialEquivalent_polytope31_polytope32_of_ne_zero F hq
    (by decide : (-1 : ℤ) ≠ 0) (by decide)
    (heq.symm.trans (isMonomialEquivalent_polytope22_polytope32_one_neg_one F))

/-- **Proposition 4.2.4 (`sec. 4.2`, $(3,1)$ vs $(3,2)$)**: for all $q \ge 4$, $0 < s \le t$, and
$\gcd(s, t) = 1$, $C_{P^{(3,1)}}$ and $C_{P^{(3,2)}(s, t)}$ are not monomially equivalent. -/
theorem not_isMonomialEquivalent_polytope31_polytope32 (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t : ℤ}
    (hs : 0 < s) (hst : s ≤ t)
    (hgcd : Nat.gcd s.natAbs t.natAbs = 1) :
    ¬ IsMonomialEquivalent
        (toricCode F polytope31Vertices)
        (toricCode F (polytope32Vertices s t)) :=
  not_isMonomialEquivalent_polytope31_polytope32_of_ne_zero F hq (by omega) hgcd

end Polytope22BridgeAndSig31

/-! ### 5. $(2, 1)$ vs $(3, 2)$ -/

section Sig21Vs32

/-- **Proposition 4.2.4 (`sec. 4.2`, $(2,1)$ vs $(3,2)$)**: for all $q \ge 4$ and $0 < s \le t$
with $\gcd(s, t) = 1$, $C_{P^{(2,1)}(s', t')}$ and $C_{P^{(3,2)}(s, t)}$ are not monomially
equivalent. -/
theorem not_isMonomialEquivalent_polytope21_polytope32 (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s' t' s t : ℤ}
    (hs : 0 < s) (hst : s ≤ t)
    (hgcd : Nat.gcd s.natAbs t.natAbs = 1) :
    ¬ IsMonomialEquivalent
        (toricCode F (polytope21Vertices s' t'))
        (toricCode F (polytope32Vertices s t)) := by
  classical
  intro heq
  obtain ⟨σ, hσ_inj, hσ_rel⟩ :=
    exists_polytope32_character_relation hq (by omega : t ≠ 0) hgcd heq
  let p₀ : polytope21Vertices s' t' := ⟨![0, 0, 0], by simp [polytope21Vertices_def]⟩
  let p₁ : polytope21Vertices s' t' := ⟨![1, 0, 0], by simp [polytope21Vertices_def]⟩
  let p₂ : polytope21Vertices s' t' := ⟨![-1, 0, 0], by simp [polytope21Vertices_def]⟩
  have hm_ge3 : (3 : ℤ) ≤ ((Fintype.card F - 1 : ℕ) : ℤ) := by omega
  have hp01 : p₀ ≠ p₁ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 0) (by simp [p₀, p₁])
  have hp02 : p₀ ≠ p₂ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 0) (by simp [p₀, p₂])
  have hp12 : p₁ ≠ p₂ := fun h ↦ absurd (congrFun (Subtype.ext_iff.mp h) 0) (by simp [p₁, p₂])
  have hq01 : σ p₀ ≠ σ p₁ := hσ_inj p₀ p₁ ⟨0, by
    dsimp only [p₀, p₁]; simp only [Matrix.cons_val_zero, zero_sub]
    exact not_dvd_of_ne_zero_of_lt (by omega) (by omega) (by omega) (by omega)⟩
  have hq02 : σ p₀ ≠ σ p₂ := hσ_inj p₀ p₂ ⟨0, by
    dsimp only [p₀, p₂]; simp only [Matrix.cons_val_zero, sub_neg_eq_add, zero_add]
    exact not_dvd_of_ne_zero_of_lt (by omega) (by omega) (by omega) (by omega)⟩
  have hq12 : σ p₁ ≠ σ p₂ := hσ_inj p₁ p₂ ⟨0, by
    dsimp only [p₁, p₂]; simp only [Matrix.cons_val_zero, sub_neg_eq_add]
    exact not_dvd_of_ne_zero_of_lt (by omega) (by omega) (by omega) (by omega)⟩
  let w : polytope21Vertices s' t' → ℤ := fun p ↦
    if p = p₀ then -2 else if p = p₁ then 1 else if p = p₂ then 1 else 0
  have hw0 : ∑ p : polytope21Vertices s' t', w p = 0 := by
    rw [sum_univ_three_support p₀ p₁ p₂ hp01 hp02 hp12 w
      (fun p h0 h1 h2 ↦ by simp [w, h0, h1, h2])]
    simp [w, hp01.symm, hp02.symm, hp12.symm]
  have hw_lin : ∀ i : Fin 3, ∑ p : polytope21Vertices s' t', w p * p.1 i = 0 := by
    intro i
    rw [sum_univ_three_support p₀ p₁ p₂ hp01 hp02 hp12 (fun p ↦ w p * p.1 i)
      (fun p h0 h1 h2 ↦ by simp [w, h0, h1, h2])]
    fin_cases i <;> simp [w, p₀, p₁, p₂, hp01.symm, hp02.symm, hp12.symm]
  have hdvd_i : ∀ i : Fin 3,
      ((Fintype.card F - 1 : ℕ) : ℤ) ∣ ((σ p₁).1 i + (σ p₂).1 i - 2 * (σ p₀).1 i) := by
    intro i
    have h := hσ_rel w hw0 hw_lin i
    rw [sum_univ_three_support p₀ p₁ p₂ hp01 hp02 hp12 (fun p ↦ w p * (σ p).1 i)
      (fun p h0 h1 h2 ↦ by simp [w, h0, h1, h2])] at h
    simp only [w, ↓reduceIte, hp01.symm, hp02.symm, hp12.symm] at h
    convert h using 1; ring
  have hz_bound : ∀ p : polytope21Vertices s' t', (σ p).1 2 = 0 ∨ (σ p).1 2 = 1 := by
    intro p
    have hm := (σ p).2
    simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h <;> simp [h]
  have hd2_zero : (σ p₁).1 2 + (σ p₂).1 2 - 2 * (σ p₀).1 2 = 0 := by
    have hz0 := hz_bound p₀; have hz1 := hz_bound p₁; have hz2 := hz_bound p₂
    exact eq_zero_of_dvd_of_lt (by omega) (hdvd_i 2) (by omega) (by omega)
  have hz_zero : (σ p₀).1 2 = 0 ∧ (σ p₁).1 2 = 0 ∧ (σ p₂).1 2 = 0 := by
    by_contra hnz
    have hz1_all : (σ p₀).1 2 = 1 ∧ (σ p₁).1 2 = 1 ∧ (σ p₂).1 2 = 1 := by
      have hz0 := hz_bound p₀; have hz1 := hz_bound p₁; have hz2 := hz_bound p₂; omega
    have hmem_pair : ∀ p : polytope21Vertices s' t', (σ p).1 2 = 1 →
        (σ p).1 = ![0, 0, 1] ∨ (σ p).1 = ![s, t, 1] := by
      intro p hpz
      have hm := (σ p).2
      simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h <;> simp [h] at hpz ⊢
    rcases hmem_pair p₀ hz1_all.1 with h0 | h0 <;>
      rcases hmem_pair p₁ hz1_all.2.1 with h1 | h1 <;>
      rcases hmem_pair p₂ hz1_all.2.2 with h2 | h2
    all_goals first
      | exact hq01 (Subtype.ext (h0.trans h1.symm))
      | exact hq02 (Subtype.ext (h0.trans h2.symm))
      | exact hq12 (Subtype.ext (h1.trans h2.symm))
  have hxy_bound : ∀ (p : polytope21Vertices s' t') (i : Fin 3),
      (σ p).1 2 = 0 → i ≠ 2 → 0 ≤ (σ p).1 i ∧ (σ p).1 i ≤ 1 := by
    intro p i hpz hi2
    have hm := (σ p).2
    simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h
    · fin_cases i <;> simp [h]
    · fin_cases i <;> simp_all
    · fin_cases i <;> simp_all
    · simp [h] at hpz
    · simp [h] at hpz
  have hb00 := hxy_bound p₀ 0 hz_zero.1 (by decide)
  have hb10 := hxy_bound p₁ 0 hz_zero.2.1 (by decide)
  have hb20 := hxy_bound p₂ 0 hz_zero.2.2 (by decide)
  have hb01 := hxy_bound p₀ 1 hz_zero.1 (by decide)
  have hb11 := hxy_bound p₁ 1 hz_zero.2.1 (by decide)
  have hb21 := hxy_bound p₂ 1 hz_zero.2.2 (by decide)
  have hd0_zero : (σ p₁).1 0 + (σ p₂).1 0 - 2 * (σ p₀).1 0 = 0 :=
    eq_zero_of_dvd_of_lt (by omega) (hdvd_i 0) (by omega) (by omega)
  have hd1_zero : (σ p₁).1 1 + (σ p₂).1 1 - 2 * (σ p₀).1 1 = 0 :=
    eq_zero_of_dvd_of_lt (by omega) (hdvd_i 1) (by omega) (by omega)
  apply hq01
  apply Subtype.ext
  ext i
  fin_cases i <;> simp <;> omega

end Sig21Vs32

/-! ### 6. $(2, 2)$ vs $(3, 2)$ (Erratum 5 counterexample & sharp repaired classification) -/

section Sig22Vs32

/-- **Erratum 5 counterexample (`sec. 4.2`, Proposition 4.2.4, $(2, 2)$ vs $(3, 2)$)**: for every
finite field $F$ of cardinality $q \ge 3$ (and inside the canonical coprime signature-$(3, 2)$ box
$0 < s \le t \le q - 2$ for every $q \ge 4$), the toric codes $C_{P^{(2,2)}}$ and
$C_{P^{(3,2)}(1, q - 2)}$ are monomially equivalent since $(1, q - 2) \equiv (1, -1) \pmod{q - 1}$
and $P^{(3,2)}(1, -1)$ is unimodularly equivalent to $P^{(2,2)}$. -/
theorem isMonomialEquivalent_polytope22_polytope32_one_q_sub_two
    (F : Type*) [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F) :
    IsMonomialEquivalent
      (toricCode F polytope22Vertices)
      (toricCode F (polytope32Vertices 1 ((Fintype.card F : ℤ) - 2))) := by
  refine (isMonomialEquivalent_polytope22_polytope32_one_neg_one F).trans ?_
  refine isMonomialEquivalent_polytope32_of_mod F (by decide) (by omega) ⟨0, by ring⟩ ⟨-1, ?_⟩
  have hq1 : 1 ≤ Fintype.card F := by omega
  omega

/-- **Erratum 5 universal refutation (`sec. 4.2`, Proposition 4.2.4, $(2, 2)$ vs $(3, 2)$)**: over
every finite field $F$ of cardinality $q \ge 4$, the preprint's claim that $C_{P^{(2,2)}}$ and
$C_{P^{(3,2)}(s, t)}$ are never monomially equivalent for $0 < s \le t \le q - 2$ with
$\gcd(s, t) = 1$ is false at $(s, t) = (1, q - 2)$. -/
theorem not_paper_prop_524_22_32 (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    ¬ (∀ s t : ℤ,
      0 < s → s ≤ t → t ≤ (Fintype.card F : ℤ) - 2 →
      Nat.gcd s.natAbs t.natAbs = 1 →
      ¬ IsMonomialEquivalent
          (toricCode F polytope22Vertices)
          (toricCode F (polytope32Vertices s t))) := by
  intro hall
  exact hall 1 ((Fintype.card F : ℤ) - 2) (by decide) (by omega) (le_refl _)
    (by simp) (isMonomialEquivalent_polytope22_polytope32_one_q_sub_two F (by omega))

private lemma s3s2Orbit_one_neg_one_iff {m : ℕ} {s t : ℤ} :
    Polytope32S3S2Orbit m 1 (-1) s t ↔
      ModPairCongr m s t 1 0 ∨ ModPairCongr m s t (-1) 0 ∨
      ModPairCongr m s t 0 1 ∨ ModPairCongr m s t 0 (-1) ∨
      ModPairCongr m s t 1 (-1) ∨ ModPairCongr m s t (-1) 1 := by
  have hn1 : -(-1 : ℤ) = 1 := rfl
  have hsum1 : -(1 : ℤ) - (-1) = 0 := rfl
  have hsum2 : (1 : ℤ) + (-1) = 0 := rfl
  rw [polytope32S3S2Orbit_def, hn1, hsum1, hsum2]
  tauto

private lemma s3s2Orbit_neg_one_one_imp {m : ℕ} {s t : ℤ}
    (h : Polytope32S3S2Orbit m (-1) 1 s t) :
    Polytope32S3S2Orbit m 1 (-1) s t := by
  rw [s3s2Orbit_one_neg_one_iff]
  have hn1 : -(-1 : ℤ) = 1 := rfl
  have hsum1 : (1 : ℤ) - 1 = 0 := rfl
  have hsum2 : (-1 : ℤ) + 1 = 0 := rfl
  rw [polytope32S3S2Orbit_def, hn1, hsum1, hsum2] at h
  tauto

private lemma s3s2Orbit_congr_left {m : ℕ} {s₁ t₁ s₂ t₂ s' t' : ℤ}
    (hs : (m : ℤ) ∣ (s₁ - s₂)) (ht : (m : ℤ) ∣ (t₁ - t₂))
    (h : Polytope32S3S2Orbit m s₁ t₁ s' t') :
    Polytope32S3S2Orbit m s₂ t₂ s' t' := by
  have hd : ∀ {u a b : ℤ}, (m : ℤ) ∣ (u - a) → (m : ℤ) ∣ (a - b) → (m : ℤ) ∣ (u - b) :=
    fun {u a b} h1 h2 ↦ by rw [show u - b = (u - a) + (a - b) by ring]; exact dvd_add h1 h2
  have hns : (m : ℤ) ∣ (-s₁ - -s₂) := by
    rw [show -s₁ - -s₂ = -(s₁ - s₂) by ring]; exact hs.neg_right
  have hnt : (m : ℤ) ∣ (-t₁ - -t₂) := by
    rw [show -t₁ - -t₂ = -(t₁ - t₂) by ring]; exact ht.neg_right
  have hsum : (m : ℤ) ∣ ((s₁ + t₁) - (s₂ + t₂)) := by
    rw [show (s₁ + t₁) - (s₂ + t₂) = (s₁ - s₂) + (t₁ - t₂) by ring]; exact dvd_add hs ht
  have hnsum : (m : ℤ) ∣ ((-s₁ - t₁) - (-s₂ - t₂)) := by
    rw [show (-s₁ - t₁) - (-s₂ - t₂) = -(s₁ - s₂) - (t₁ - t₂) by ring]
    exact dvd_sub hs.neg_right ht
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨hd h.1 hs, hd h.2 ht⟩
  · exact Or.inr (Or.inl ⟨hd h.1 hns, hd h.2 hnt⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hd h.1 ht, hd h.2 hs⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hd h.1 hnt, hd h.2 hns⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd h.1 hs, hd h.2 hnsum⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd h.1 hns, hd h.2 hsum⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd h.1 hnsum, hd h.2 hs⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hd h.1 hsum, hd h.2 hns⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hd h.1 ht, hd h.2 hnsum⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hd h.1 hnt, hd h.2 hsum⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hd h.1 hnsum, hd h.2 ht⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨hd h.1 hsum, hd h.2 hnt⟩))))))))))

/-- **Sharp characterization of $(2, 2)$ vs $(3, 2)$**: over any finite field $F$ of cardinality
$q \ge 4$, for $t \ne 0$ and $\gcd(s, t) = 1$, $C_{P^{(2,2)}}$ and $C_{P^{(3,2)}(s, t)}$ are
monomially equivalent if and only if $(s, t) \bmod (q - 1)$ lies in the $6$-element degenerate
orbit $\{(\pm 1, 0), (0, \pm 1), (1, -1), (-1, 1)\}$. -/
theorem isMonomialEquivalent_polytope22_polytope32_iff (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t : ℤ}
    (ht : t ≠ 0) (hgcd : Nat.gcd s.natAbs t.natAbs = 1) :
    IsMonomialEquivalent
      (toricCode F polytope22Vertices)
      (toricCode F (polytope32Vertices s t)) ↔
    ModPairCongr (Fintype.card F - 1) s t 1 0 ∨
    ModPairCongr (Fintype.card F - 1) s t (-1) 0 ∨
    ModPairCongr (Fintype.card F - 1) s t 0 1 ∨
    ModPairCongr (Fintype.card F - 1) s t 0 (-1) ∨
    ModPairCongr (Fintype.card F - 1) s t 1 (-1) ∨
    ModPairCongr (Fintype.card F - 1) s t (-1) 1 := by
  have hbridge :
      IsMonomialEquivalent (toricCode F polytope22Vertices)
        (toricCode F (polytope32Vertices s t)) ↔
      IsMonomialEquivalent (toricCode F (polytope32Vertices 1 (-1)))
        (toricCode F (polytope32Vertices s t)) :=
    ⟨fun h ↦ (isMonomialEquivalent_polytope22_polytope32_one_neg_one F).symm.trans h,
     fun h ↦ (isMonomialEquivalent_polytope22_polytope32_one_neg_one F).trans h⟩
  rw [hbridge, isMonomialEquivalent_polytope32_iff F hq (by decide) ht (by decide) hgcd,
    ← s3s2Orbit_one_neg_one_iff]
  refine ⟨?_, Or.inl⟩
  rintro (horb | ⟨a, a', horb1, horb2, hdvd⟩)
  · exact horb
  · let m : ℕ := Fintype.card F - 1
    have hm_ge3 : (3 : ℤ) ≤ (m : ℤ) := by omega
    have hnot_dvd1 : ¬ ((m : ℤ) ∣ 1) := not_dvd_of_ne_zero_of_lt (by omega) (by decide)
      (by omega) (by omega)
    have hnot_dvdm1 : ¬ ((m : ℤ) ∣ -1) := not_dvd_of_ne_zero_of_lt (by omega) (by decide)
      (by omega) (by omega)
    rw [s3s2Orbit_one_neg_one_iff] at horb1
    have ha_pm1 : (m : ℤ) ∣ (a - 1) ∨ (m : ℤ) ∣ (a + 1) := by
      rcases horb1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exfalso; apply hnot_dvdm1
        rw [show (-1 : ℤ) = (a - 1) + (-a - 0) by ring]; exact dvd_add h1 h2
      · exfalso; apply hnot_dvd1
        rw [show (1 : ℤ) = (a - -1) + (-a - 0) by ring]; exact dvd_add h1 h2
      · exfalso; apply hnot_dvdm1
        rw [show (-1 : ℤ) = (a - 0) + (-a - 1) by ring]; exact dvd_add h1 h2
      · exfalso; apply hnot_dvd1
        rw [show (1 : ℤ) = (a - 0) + (-a - -1) by ring]; exact dvd_add h1 h2
      · exact Or.inl h1
      · refine Or.inr ?_
        rw [show a + 1 = a - -1 by ring]; exact h1
    have ha'_pm1 : ModPairCongr m a' (-a') 1 (-1) ∨ ModPairCongr m a' (-a') (-1) 1 := by
      rcases ha_pm1 with ha1 | ham1
      · right
        have ha'1 : (m : ℤ) ∣ (a' + 1) := by
          rw [show a' + 1 = (a * a' + 1) - a' * (a - 1) by ring]
          exact dvd_sub hdvd (dvd_mul_of_dvd_right ha1 _)
        refine ⟨?_, ?_⟩
        · rw [show a' - -1 = a' + 1 by ring]; exact ha'1
        · rw [show -a' - 1 = -(a' + 1) by ring]; exact ha'1.neg_right
      · left
        have ha'1 : (m : ℤ) ∣ (a' - 1) := by
          rw [show a' - 1 = a' * (a + 1) - (a * a' + 1) by ring]
          exact dvd_sub (dvd_mul_of_dvd_right ham1 _) hdvd
        refine ⟨ha'1, ?_⟩
        rw [show -a' - -1 = -(a' - 1) by ring]; exact ha'1.neg_right
    have horb2_symm := Polytope32S3S2Orbit.symm horb2
    rcases ha'_pm1 with hmc | hmc
    · exact s3s2Orbit_congr_left hmc.1 hmc.2 horb2_symm
    · exact s3s2Orbit_neg_one_one_imp (s3s2Orbit_congr_left hmc.1 hmc.2 horb2_symm)

/-- **Sharp in-box `iff` for $(2, 2)$ vs $(3, 2)$ (`sec. 4.2`, Proposition 4.2.4 repaired)**: over
any finite field $F$ of cardinality $q \ge 4$, for any in-box signature-$(3, 2)$ parameter pair
$0 < s \le t \le q - 2$ with $\gcd(s, t) = 1$ (including all pairs with $q - 1 \le s + t \le
2q - 4$), $C_{P^{(2,2)}}$ and $C_{P^{(3,2)}(s, t)}$ are monomially equivalent if and only if
$(s, t) = (1, q - 2)$. -/
theorem isMonomialEquivalent_polytope22_polytope32_inbox_iff (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t : ℤ}
    (hs : 0 < s) (hst : s ≤ t) (ht_hi : t ≤ (Fintype.card F : ℤ) - 2)
    (hgcd : Nat.gcd s.natAbs t.natAbs = 1) :
    IsMonomialEquivalent
      (toricCode F polytope22Vertices)
      (toricCode F (polytope32Vertices s t)) ↔
    (s = 1 ∧ t = (Fintype.card F : ℤ) - 2) := by
  constructor
  · intro heq
    rw [isMonomialEquivalent_polytope22_polytope32_iff F hq (by omega) hgcd] at heq
    let m : ℤ := ((Fintype.card F - 1 : ℕ) : ℤ)
    have hm_eq : m = (Fintype.card F : ℤ) - 1 := by omega
    have hm_ge3 : 3 ≤ m := by omega
    have hnot_s0 : ¬ (m ∣ (s - 0)) := not_dvd_of_ne_zero_of_lt (by omega) (by omega)
      (by omega) (by omega)
    have hnot_t0 : ¬ (m ∣ (t - 0)) := not_dvd_of_ne_zero_of_lt (by omega) (by omega)
      (by omega) (by omega)
    rcases heq with ⟨_, ht0⟩ | ⟨_, ht0⟩ | ⟨hs0, _⟩ | ⟨hs0, _⟩ | ⟨hs1, htm1⟩ | ⟨hsm1, ht1⟩
    · exact absurd ht0 hnot_t0
    · exact absurd ht0 hnot_t0
    · exact absurd hs0 hnot_s0
    · exact absurd hs0 hnot_s0
    · have hs_eq : s - 1 = 0 := eq_zero_of_dvd_of_lt (by omega) hs1 (by omega) (by omega)
      have ht_shift : m ∣ (t + 1 - m) := by
        change m ∣ (t - -1) at htm1
        rw [show t + 1 - m = (t - -1) - m by ring]
        exact dvd_sub htm1 (dvd_refl m)
      have ht_eq : t + 1 - m = 0 := eq_zero_of_dvd_of_lt (by omega) ht_shift (by omega) (by omega)
      omega
    · have hs_shift : m ∣ (s + 1 - m) := by
        change m ∣ (s - -1) at hsm1
        rw [show s + 1 - m = (s - -1) - m by ring]
        exact dvd_sub hsm1 (dvd_refl m)
      have hs_eq : s + 1 - m = 0 := eq_zero_of_dvd_of_lt (by omega) hs_shift (by omega) (by omega)
      have ht_eq : t - 1 = 0 := eq_zero_of_dvd_of_lt (by omega) ht1 (by omega) (by omega)
      omega
  · rintro ⟨rfl, rfl⟩
    exact isMonomialEquivalent_polytope22_polytope32_one_q_sub_two F (by omega)

/-- **Repaired Proposition 4.2.4 (`sec. 4.2`, $(2, 2)$ vs $(3, 2)$)**: for all $q \ge 4$ and all
in-box coprime parameters $0 < s \le t \le q - 2$ with $(s, t) \ne (1, q - 2)$, $C_{P^{(2,2)}}$ and
$C_{P^{(3,2)}(s, t)}$ are not monomially equivalent. -/
theorem not_isMonomialEquivalent_polytope22_polytope32 (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t : ℤ}
    (hs : 0 < s) (hst : s ≤ t) (ht_hi : t ≤ (Fintype.card F : ℤ) - 2)
    (hgcd : Nat.gcd s.natAbs t.natAbs = 1)
    (hne : ¬ (s = 1 ∧ t = (Fintype.card F : ℤ) - 2)) :
    ¬ IsMonomialEquivalent
        (toricCode F polytope22Vertices)
        (toricCode F (polytope32Vertices s t)) := by
  rw [isMonomialEquivalent_polytope22_polytope32_inbox_iff F hq hs hst ht_hi hgcd]
  exact hne

end Sig22Vs32

end

end Papers.arxiv_2103_16763
