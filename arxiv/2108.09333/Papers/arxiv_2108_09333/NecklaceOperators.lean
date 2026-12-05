module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Radical.Basic
public import Papers.arxiv_2108_09333.CompositionRing

import Mathlib.Tactic.ScopedNS

/-!
# Necklace Operators, Quotient Semirings `Ψ_{m,n}`, and Necklace Polynomials

This module formalizes the necklace semiring $\Psi = \mathbb{N}[\mathbb{N}^\circ]$, its scalar
extensions $R\Psi$, the eventual-periodicity quotients $R\Psi_{m,n}$, the multiplicative
$\Psi$-action $\alpha^\psi$ on the free cyclic composition ring $\mathbb{Z}\{f\}$ and its
compatibility with quotients, the $d$-th necklace operator $\varphi_d = \varphi_d^+ - \varphi_d^-$,
the $\mathbb{Q}\Psi_{m,n}$-module isomorphism
$\mathbb{Q}\Psi_{m,n} \cong \mathbb{Q}[x]/(x^{m+n}-x^m)$,
the core and cocore of positive integers, the $d$-th necklace polynomial $M_d(x) \in \mathbb{Q}[x]$,
and the vanishing criterion $\varphi_d = 0$ in $\mathbb{Z}\Psi_{m,n}$.

## Main declarations
- `Papers.arxiv_2108_09333.NecklaceRing`, `Papers.arxiv_2108_09333.QuotNecklaceRing`,
  `Papers.arxiv_2108_09333.toQuotNecklaceRing`: the necklace monoid algebra $R\Psi$ and its
  quotient $R\Psi_{m,n}$ modulo $m + n = m$.
- `Papers.arxiv_2108_09333.powPsi`, `Papers.arxiv_2108_09333.example_powPsi_two_terms`,
  `Papers.arxiv_2108_09333.example_quotNecklaceRing_mod_three`,
  `Papers.arxiv_2108_09333.powPsi_congr_of_quotEq`: the multiplicative $\Psi$-action
  $\alpha \mapsto \alpha^\psi$ on $\mathbb{Z}\{f\}$, Examples 2.5–2.6, and compatibility with
  quotients modulo $\mathbb{Z}_{m,n}\{f\}$ (Lemma 2.7).
- `Papers.arxiv_2108_09333.necklaceOp`, `Papers.arxiv_2108_09333.necklaceOpPos`,
  `Papers.arxiv_2108_09333.necklaceOpNeg`, `Papers.arxiv_2108_09333.dynatomicCompPos`,
  `Papers.arxiv_2108_09333.dynatomicCompNeg`: the $d$-th necklace operator $\varphi_d$, its
  cancellation-free decomposition $\varphi_d = \varphi_d^+ - \varphi_d^-$, and $\Phi_{f,d}^\pm$.
- `Papers.arxiv_2108_09333.polyNecklaceModule`,
  `Papers.arxiv_2108_09333.quotPolyNecklaceModule`,
  `Papers.arxiv_2108_09333.quotNecklaceEquivQuotPoly`,
  `Papers.arxiv_2108_09333.quotNecklaceModuleEquivQuotPoly`: the $R\Psi$-module structure on
  $R[x]$, the $\mathbb{Q}\Psi_{m,n}$-module structure on $\mathbb{Q}[x]/(x^{m+n} - x^m)$, the
  $\mathbb{Q}$-linear isomorphism, and the $\mathbb{Q}\Psi_{m,n}$-module isomorphism sending
  $1 \mapsto \bar{x}$ (Lemma 2.9).
- `Papers.arxiv_2108_09333.core`, `Papers.arxiv_2108_09333.cocore`,
  `Papers.arxiv_2108_09333.necklacePoly`, `Papers.arxiv_2108_09333.necklaceOp_quot_eq_zero`,
  `Papers.arxiv_2108_09333.dynatomicCompPos_congr_neg`: core, cocore, the necklace polynomial
  $M_d(x)$, and vanishing of $\varphi_d$ in $\mathbb{Z}\Psi_{m,n}$ when $\mathrm{cocore}(d) \ge m$
  and $x^n - 1 \mid M_d(x)$ (Proposition 2.12).

## Source correspondence
- Section 2.2 (Examples 2.5–2.6, Lemma 2.7 ``): `NecklaceRing`,
  `QuotNecklaceRing`, `toQuotNecklaceRing`, `powPsi`, `example_powPsi_two_terms`,
  `example_quotNecklaceRing_mod_three`, `powPsi_congr_of_quotEq`.
- Section 2.3 (Definition 2.8, Lemma 2.9 ``, Definitions 2.10–2.11,
  Proposition 2.12 ``): `necklaceOp`, `necklaceOpPos`,
  `necklaceOpNeg`, `dynatomicCompPos`, `dynatomicCompNeg`, `polyNecklaceModule`,
  `quotPolyNecklaceModule`, `quotNecklaceEquivQuotPoly`, `quotNecklaceModuleEquivQuotPoly`,
  `core`, `cocore`, `necklacePoly`, `necklaceOp_quot_eq_zero`, `dynatomicCompPos_congr_neg`.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Papers.arxiv_2108_09333 Polynomial

/-! ### Necklace semirings `RΨ` and quotient semirings `RΨ_{m,n}` -/

/-- The scalar-extended necklace semiring `RΨ := R[ℕ°]` on the multiplicative monoid `(ℕ, *)`. -/
abbrev NecklaceRing (R : Type*) [Semiring R] : Type _ :=
  MonoidAlgebra R ℕ

/-- The canonical basis generator `[k] ∈ RΨ` for `k ∈ ℕ`. -/
@[expose]
noncomputable def neckGen (R : Type*) [Semiring R] (k : ℕ) : NecklaceRing R :=
  MonoidAlgebra.of R ℕ k

/-- Multiplicative congruence on `(ℕ, *)` induced by the eventual-periodicity relation
`m + n = m`. -/
@[expose]
def cyclicTailMulCon (m n : ℕ) : Con ℕ where
  r a b := cyclicTailRel m n a b
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨ha, hb, hmod⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, ha, hmod.symm⟩
      trans := by
        rintro a b c (rfl | ⟨ha, hb, hab⟩) (rfl | ⟨hb', hc, hbc⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc, hbc⟩
        · exact Or.inr ⟨ha, hb, hab⟩
        · exact Or.inr ⟨ha, hc, hab.trans hbc⟩ }
  mul' := by
    rintro a₁ a₂ b₁ b₂ (rfl | ⟨ha₁, ha₂, ha⟩) (rfl | ⟨hb₁, hb₂, hb⟩)
    · exact Or.inl rfl
    · by_cases ha0 : a₁ = 0
      · subst ha0
        exact Or.inl (by simp)
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · have : 1 ≤ a₁ := Nat.one_le_iff_ne_zero.mpr ha0
          nlinarith
        · have : 1 ≤ a₁ := Nat.one_le_iff_ne_zero.mpr ha0
          nlinarith
        · exact Nat.ModEq.mul_left a₁ hb
    · by_cases hb0 : b₁ = 0
      · subst hb0
        exact Or.inl (by simp)
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · have : 1 ≤ b₁ := Nat.one_le_iff_ne_zero.mpr hb0
          nlinarith
        · have : 1 ≤ b₁ := Nat.one_le_iff_ne_zero.mpr hb0
          nlinarith
        · exact Nat.ModEq.mul_right b₁ ha
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact Nat.zero_le _
        · have : 1 ≤ a₁ := by omega
          have : 1 ≤ b₁ := by omega
          nlinarith
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact Nat.zero_le _
        · have : 1 ≤ a₂ := by omega
          have : 1 ≤ b₂ := by omega
          nlinarith
      · exact ha.mul hb

/-- The quotient multiplicative monoid `(ℕ / (m + n = m))°`. -/
abbrev QuotNecklaceMonoid (m n : ℕ) : Type :=
  (cyclicTailMulCon m n).Quotient

/-- The canonical monoid homomorphism `ℕ° →* (ℕ / (m + n = m))°`. -/
@[expose]
def toQuotNecklaceMonoid (m n : ℕ) : ℕ →* QuotNecklaceMonoid m n :=
  (cyclicTailMulCon m n).mk'

/-- The quotient necklace semiring `RΨ_{m,n} := R[(ℕ / (m + n = m))°]`. -/
abbrev QuotNecklaceRing (R : Type*) [Semiring R] (m n : ℕ) : Type _ :=
  MonoidAlgebra R (QuotNecklaceMonoid m n)

/-- The canonical quotient ring homomorphism `RΨ →+* RΨ_{m,n}`. -/
@[expose]
noncomputable def toQuotNecklaceRing (R : Type*) [Semiring R] (m n : ℕ) :
    NecklaceRing R →+* QuotNecklaceRing R m n :=
  MonoidAlgebra.mapDomainRingHom R (toQuotNecklaceMonoid m n)

/-- Canonical `Fin (m + n)` index of a class in `QuotNecklaceMonoid m n` (for `1 ≤ n`). -/
@[expose]
def quotNecklaceMonoidToFin {m n : ℕ} (hn : 1 ≤ n) (q : QuotNecklaceMonoid m n) : Fin (m + n) :=
  Quotient.liftOn' q (fun a ↦ ⟨reduceCyclicTail m n a, reduceCyclicTail_lt hn a⟩)
    fun a b h ↦ by
      ext
      exact (cyclicTailRel_iff_reduce_eq a b).mp h

/-- Equivalence `QuotNecklaceMonoid m n ≃ Fin (m + n)` for `1 ≤ n`. -/
@[expose]
def quotNecklaceMonoidEquivFin {m n : ℕ} (hn : 1 ≤ n) : QuotNecklaceMonoid m n ≃ Fin (m + n) where
  toFun := quotNecklaceMonoidToFin hn
  invFun i := toQuotNecklaceMonoid m n i.val
  left_inv q := by
    refine Quotient.inductionOn' q fun a ↦ ?_
    apply (cyclicTailMulCon m n).eq.mpr
    change cyclicTailRel m n (reduceCyclicTail m n a) a
    rw [cyclicTailRel_iff_reduce_eq]
    exact reduceCyclicTail_idempotent hn a
  right_inv i := by
    ext
    change reduceCyclicTail m n i.val = i.val
    rw [reduceCyclicTail_def]
    split_ifs with h
    · rfl
    · have hlt : i.val - m < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega

/-! ### Multiplicative `Ψ`-module structure on `ℤ{f}` and compatibility with quotients -/

/-- The endomorphism `f^a ↦ f^(k * a)` of the free cyclic monoid `Multiplicative ℕ`. -/
@[expose]
def cyclicPowEnd (k : ℕ) : Multiplicative ℕ →* Multiplicative ℕ where
  toFun x := Multiplicative.ofAdd (k * Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := by simp [Nat.mul_add]

/-- The composition ring endomorphism `[k] : ℤ{f} → ℤ{f}` induced by `f ↦ f^k`. -/
@[expose]
noncomputable def compRingPowEnd (k : ℕ) :
    CompositionRingHom (FreeCompositionRing (Multiplicative ℕ))
      (FreeCompositionRing (Multiplicative ℕ)) :=
  FreeCompositionRing.map (cyclicPowEnd k)

/-- Multiplicative `Ψ`-action `α ^ ψ` on the free cyclic composition ring `ℤ{f}`: for
`ψ = ∑ c_k [k] ∈ Ψ`, `α ^ ψ = ∏ ([k] α) ^ c_k`. -/
@[expose]
noncomputable def powPsi (α : FreeCompositionRing (Multiplicative ℕ)) (ψ : NecklaceRing ℕ) :
    FreeCompositionRing (Multiplicative ℕ) :=
  ψ.coeff.prod fun k c ↦ (compRingPowEnd k α) ^ c

@[simp]
lemma powPsi_zero (α : FreeCompositionRing (Multiplicative ℕ)) : powPsi α 0 = 1 := by
  unfold powPsi
  exact Finsupp.prod_zero_index

lemma powPsi_add (α : FreeCompositionRing (Multiplicative ℕ)) (ψ₁ ψ₂ : NecklaceRing ℕ) :
    powPsi α (ψ₁ + ψ₂) = powPsi α ψ₁ * powPsi α ψ₂ := by
  unfold powPsi
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

lemma powPsi_single (α : FreeCompositionRing (Multiplicative ℕ)) (k c : ℕ) :
    powPsi α (MonoidAlgebra.single k c) = (compRingPowEnd k α) ^ c := by
  unfold powPsi
  rw [MonoidAlgebra.coeff_single, Finsupp.prod_single_index]
  simp

lemma powPsi_neckGen (α : FreeCompositionRing (Multiplicative ℕ)) (k : ℕ) :
    powPsi α (neckGen ℕ k) = compRingPowEnd k α := by
  change powPsi α (MonoidAlgebra.single k 1) = _
  rw [powPsi_single, pow_one]

/-- Example 2.5: for `ψ = 3[5] + 2[4] ∈ Ψ`,
`([f] - [1]) ^ ψ = ([f^5] - [1]) ^ 3 * ([f^4] - [1]) ^ 2`. -/
theorem example_powPsi_two_terms :
    let ψ : NecklaceRing ℕ := MonoidAlgebra.single 5 3 + MonoidAlgebra.single 4 2
    powPsi (FreeCompositionRing.gen (Multiplicative.ofAdd 1) -
      FreeCompositionRing.gen (Multiplicative.ofAdd 0)) ψ =
      (FreeCompositionRing.gen (Multiplicative.ofAdd 5) -
          FreeCompositionRing.gen (Multiplicative.ofAdd 0)) ^ 3 *
        (FreeCompositionRing.gen (Multiplicative.ofAdd 4) -
          FreeCompositionRing.gen (Multiplicative.ofAdd 0)) ^ 2 := by
  dsimp only
  rw [powPsi_add, powPsi_single, powPsi_single]
  have hcomp : ∀ k : ℕ,
      compRingPowEnd k (FreeCompositionRing.gen (Multiplicative.ofAdd 1) -
        FreeCompositionRing.gen (Multiplicative.ofAdd 0)) =
        FreeCompositionRing.gen (Multiplicative.ofAdd k) -
          FreeCompositionRing.gen (Multiplicative.ofAdd 0) := by
    intro k
    rw [compRingPowEnd, FreeCompositionRing.map_def, map_sub,
      FreeCompositionRing.rename_gen, FreeCompositionRing.rename_gen]
    change FreeCompositionRing.gen (Multiplicative.ofAdd (k * 1)) -
      FreeCompositionRing.gen (Multiplicative.ofAdd (k * 0)) = _
    simp
  rw [hcomp 5, hcomp 4]

/-- Example 2.6: in `ℤΨ_{0,3}`, `5[1] - 3[2] + 4[5] ≡ 5[1] + [2]` because `[5] ≡ [2]`, whereas
`5[1] + [2] ≢ 2[1] + [2]` because congruences do not act on coefficients. -/
theorem example_quotNecklaceRing_mod_three :
    toQuotNecklaceRing ℤ 0 3 (5 • neckGen ℤ 1 - 3 • neckGen ℤ 2 + 4 • neckGen ℤ 5) =
      toQuotNecklaceRing ℤ 0 3 (5 • neckGen ℤ 1 + neckGen ℤ 2) ∧
    toQuotNecklaceRing ℤ 0 3 (5 • neckGen ℤ 1 + neckGen ℤ 2) ≠
      toQuotNecklaceRing ℤ 0 3 (2 • neckGen ℤ 1 + neckGen ℤ 2) := by
  have h52 : toQuotNecklaceMonoid 0 3 5 = toQuotNecklaceMonoid 0 3 2 :=
    (cyclicTailMulCon 0 3).eq.mpr (Or.inr ⟨Nat.zero_le _, Nat.zero_le _, by decide⟩)
  have hgen52 : toQuotNecklaceRing ℤ 0 3 (neckGen ℤ 5) =
      toQuotNecklaceRing ℤ 0 3 (neckGen ℤ 2) := by
    change MonoidAlgebra.mapDomainRingHom ℤ (toQuotNecklaceMonoid 0 3)
      (MonoidAlgebra.single 5 1) =
      MonoidAlgebra.mapDomainRingHom ℤ (toQuotNecklaceMonoid 0 3) (MonoidAlgebra.single 2 1)
    simp [MonoidAlgebra.mapDomain_single, h52]
  constructor
  · rw [map_add, map_sub, map_nsmul, map_nsmul, map_nsmul, map_add, map_nsmul, hgen52]
    abel
  · intro h
    have hcoeff := congr_arg (fun f : QuotNecklaceRing ℤ 0 3 ↦ f.coeff 1) h
    have hne : toQuotNecklaceMonoid 0 3 2 ≠ (1 : QuotNecklaceMonoid 0 3) := by
      intro heq
      have heq' : toQuotNecklaceMonoid 0 3 2 = toQuotNecklaceMonoid 0 3 1 := by
        simpa [map_one] using heq
      have hrel : cyclicTailRel 0 3 2 1 := (cyclicTailMulCon 0 3).eq.mp heq'
      rcases hrel with h21 | ⟨_, _, hmod⟩
      · exact absurd h21 (by decide)
      · exact absurd hmod (by decide)
    have h1 : (toQuotNecklaceRing ℤ 0 3 (neckGen ℤ 1)).coeff 1 = 1 := by
      change (MonoidAlgebra.mapDomainRingHom ℤ (toQuotNecklaceMonoid 0 3)
        (MonoidAlgebra.single 1 (1 : ℤ))).coeff 1 = 1
      simp [MonoidAlgebra.mapDomain_single]
    have h2 : (toQuotNecklaceRing ℤ 0 3 (neckGen ℤ 2)).coeff 1 = 0 := by
      change (MonoidAlgebra.mapDomainRingHom ℤ (toQuotNecklaceMonoid 0 3)
        (MonoidAlgebra.single 2 (1 : ℤ))).coeff 1 = 0
      simp [MonoidAlgebra.mapDomain_single, hne]
    have hnsmul : ∀ (k : ℕ) (f : QuotNecklaceRing ℤ 0 3),
        (k • f).coeff 1 = (k : ℤ) * f.coeff 1 := by
      intro k f
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Nat.cast_succ,
          add_mul, one_mul]
    rw [map_add, map_nsmul, map_add, map_nsmul, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hnsmul, hnsmul, h1, h2]
      at hcoeff
    norm_num at hcoeff

/-- Helper action of `QuotNecklaceMonoid m n` on `QuotCyclicMonoid m n` descending from
`cyclicPowEnd`. -/
@[expose]
def quotCyclicPowAction (m n : ℕ) (q : QuotNecklaceMonoid m n) (u : QuotCyclicMonoid m n) :
    QuotCyclicMonoid m n :=
  Quotient.liftOn₂' q u
    (fun k a ↦ toQuotCyclicMonoid m n (cyclicPowEnd k a))
    fun k₁ a₁ k₂ a₂ hk ha ↦ by
      apply (cyclicTailCon m n).eq.mpr
      change cyclicTailRel m n (k₁ * Multiplicative.toAdd a₁)
        (k₂ * Multiplicative.toAdd a₂)
      exact (cyclicTailMulCon m n).mul hk ha

lemma toQuotCyclicMonoid_cyclicPowEnd (m n k : ℕ) (x : Multiplicative ℕ) :
    toQuotCyclicMonoid m n (cyclicPowEnd k x) =
      quotCyclicPowAction m n (toQuotNecklaceMonoid m n k) (toQuotCyclicMonoid m n x) :=
  rfl

/-- Compatibility of `powPsi` with quotients (Lemma 2.7): if `ψ₁ ≡ ψ₂ mod (m + n = m)` in `Ψ`,
then `α ^ ψ₁ ≡ α ^ ψ₂ mod ℤ_{m,n}{f}`. -/
theorem powPsi_congr_of_quotEq {m n : ℕ} (α : FreeCompositionRing (Multiplicative ℕ))
    {ψ₁ ψ₂ : NecklaceRing ℕ} (h : toQuotNecklaceRing ℕ m n ψ₁ = toQuotNecklaceRing ℕ m n ψ₂) :
    QuotCompEq m n (powPsi α ψ₁) (powPsi α ψ₂) := by
  have hfactor : ∀ ψ : NecklaceRing ℕ,
      (toQuotCyclicCompRing m n).toNonUnitalRingHom (powPsi α ψ) =
        (toQuotNecklaceRing ℕ m n ψ).coeff.prod fun q c ↦
          (FreeCompositionRing.rename (quotCyclicPowAction m n q)
            (toQuotCyclicCompRing m n α)) ^ c := by
    intro ψ
    let φ : FreeCompositionRing (Multiplicative ℕ) →+* QuotCyclicCompRing m n :=
      FreeCompositionRing.rename (toQuotCyclicMonoid m n)
    change φ (ψ.coeff.prod fun k c ↦ (compRingPowEnd k α) ^ c) = _
    rw [map_finsuppProd]
    have hmap : (toQuotNecklaceRing ℕ m n ψ).coeff =
        ψ.coeff.mapDomain (toQuotNecklaceMonoid m n) := rfl
    rw [hmap, Finsupp.prod_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add])]
    refine Finsupp.prod_congr fun k _ ↦ ?_
    rw [map_pow]
    congr 1
    change FreeCompositionRing.rename (toQuotCyclicMonoid m n)
        (FreeCompositionRing.map (cyclicPowEnd k) α) =
      FreeCompositionRing.rename (quotCyclicPowAction m n (toQuotNecklaceMonoid m n k))
        (FreeCompositionRing.map (toQuotCyclicMonoid m n) α)
    rw [FreeCompositionRing.map_def, FreeCompositionRing.map_def,
      FreeCompositionRing.rename_rename, FreeCompositionRing.rename_rename]
    refine congr_arg (fun fn ↦ FreeCompositionRing.rename fn α) (funext fun y ↦ ?_)
    exact toQuotCyclicMonoid_cyclicPowEnd m n k y
  rw [quotCompEq_def]
  have h1 := hfactor ψ₁
  have h2 := hfactor ψ₂
  rw [h] at h1
  exact h1.trans h2.symm

/-! ### Necklace operators `φ_d` and cancellation-free decomposition `φ_d^+ - φ_d^-` -/

/-- The `d`-th necklace operator `φ_d := ∑_{e ∣ d} μ(e) [d / e] ∈ ℤΨ` (for `d ≥ 1`). -/
@[expose]
noncomputable def necklaceOp (d : ℕ) : NecklaceRing ℤ :=
  ∑ e ∈ d.divisors, MonoidAlgebra.single (d / e) (ArithmeticFunction.moebius e)

lemma necklaceOp_def (d : ℕ) :
    necklaceOp d = ∑ e ∈ d.divisors, MonoidAlgebra.single (d / e) (ArithmeticFunction.moebius e) :=
  rfl

/-- The positive part `φ_d^+ ∈ Ψ` of the `d`-th necklace operator. -/
@[expose]
noncomputable def necklaceOpPos (d : ℕ) : NecklaceRing ℕ :=
  ∑ e ∈ d.divisors, MonoidAlgebra.single (d / e) (ArithmeticFunction.moebius e).toNat

/-- The negative part `φ_d^- ∈ Ψ` of the `d`-th necklace operator. -/
@[expose]
noncomputable def necklaceOpNeg (d : ℕ) : NecklaceRing ℕ :=
  ∑ e ∈ d.divisors, MonoidAlgebra.single (d / e) (-(ArithmeticFunction.moebius e)).toNat

/-- Cancellation-free decomposition `φ_d = φ_d^+ - φ_d^-` in `ℤΨ`. -/
lemma necklaceOp_eq_pos_sub_neg (d : ℕ) :
    necklaceOp d =
      MonoidAlgebra.mapRingHom ℕ (Nat.castRingHom ℤ) (necklaceOpPos d) -
        MonoidAlgebra.mapRingHom ℕ (Nat.castRingHom ℤ) (necklaceOpNeg d) := by
  unfold necklaceOp necklaceOpPos necklaceOpNeg
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single,
    ← MonoidAlgebra.single_sub]
  congr 1
  change ArithmeticFunction.moebius e =
    ((ArithmeticFunction.moebius e).toNat : ℤ) - ((-(ArithmeticFunction.moebius e)).toNat : ℤ)
  omega

/-- The positive dynatomic composition element `Φ_{f,d}^+ := ([f] - [1])^{φ_d^+} ∈ ℤ{f}`. -/
@[expose]
noncomputable def dynatomicCompPos (d : ℕ) : FreeCompositionRing (Multiplicative ℕ) :=
  powPsi (FreeCompositionRing.gen (Multiplicative.ofAdd 1) -
    FreeCompositionRing.gen (Multiplicative.ofAdd 0)) (necklaceOpPos d)

/-- The negative dynatomic composition element `Φ_{f,d}^- := ([f] - [1])^{φ_d^-} ∈ ℤ{f}`. -/
@[expose]
noncomputable def dynatomicCompNeg (d : ℕ) : FreeCompositionRing (Multiplicative ℕ) :=
  powPsi (FreeCompositionRing.gen (Multiplicative.ofAdd 1) -
    FreeCompositionRing.gen (Multiplicative.ofAdd 0)) (necklaceOpNeg d)

/-! ### The `ℚΨ_{m,n}`-module isomorphism `ℚΨ_{m,n} ≃ ℚ[x]/(x^{m+n} - x^m)` -/

/-- Action of `NecklaceRing R` on `R[X]` determined by `[k] • g(X) = g(X^k)`. -/
@[expose]
noncomputable def polyNecklaceAction {R : Type*} [CommRing R] (ψ : NecklaceRing R) (g : R[X]) :
    R[X] :=
  ψ.coeff.sum fun k c ↦ Polynomial.C c * g.comp (Polynomial.X ^ k)

@[simp]
lemma polyNecklaceAction_zero {R : Type*} [CommRing R] (g : R[X]) :
    polyNecklaceAction (0 : NecklaceRing R) g = 0 := by
  simp [polyNecklaceAction]

lemma polyNecklaceAction_add {R : Type*} [CommRing R] (ψ₁ ψ₂ : NecklaceRing R) (g : R[X]) :
    polyNecklaceAction (ψ₁ + ψ₂) g = polyNecklaceAction ψ₁ g + polyNecklaceAction ψ₂ g := by
  unfold polyNecklaceAction
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro _
    simp
  · intro _ _ _
    simp [add_mul]

lemma polyNecklaceAction_single {R : Type*} [CommRing R] (k : ℕ) (c : R) (g : R[X]) :
    polyNecklaceAction (MonoidAlgebra.single k c) g =
      Polynomial.C c * g.comp (Polynomial.X ^ k) := by
  simp [polyNecklaceAction]

@[simp]
lemma polyNecklaceAction_one {R : Type*} [CommRing R] (g : R[X]) :
    polyNecklaceAction (1 : NecklaceRing R) g = g := by
  rw [MonoidAlgebra.one_def, polyNecklaceAction_single, Polynomial.C_1, one_mul, pow_one,
    Polynomial.comp_X]

@[simp]
lemma polyNecklaceAction_zero_right {R : Type*} [CommRing R] (ψ : NecklaceRing R) :
    polyNecklaceAction ψ (0 : R[X]) = 0 := by
  simp [polyNecklaceAction]

lemma polyNecklaceAction_add_right {R : Type*} [CommRing R] (ψ : NecklaceRing R) (g₁ g₂ : R[X]) :
    polyNecklaceAction ψ (g₁ + g₂) = polyNecklaceAction ψ g₁ + polyNecklaceAction ψ g₂ := by
  unfold polyNecklaceAction
  simp only [Polynomial.add_comp, mul_add]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_add_distrib]

lemma polyNecklaceAction_smul {R : Type*} [CommRing R] (c : R) (ψ : NecklaceRing R)
    (g : R[X]) :
    polyNecklaceAction (c • ψ) g = c • polyNecklaceAction ψ g := by
  unfold polyNecklaceAction
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun k _ ↦ ?_
  rw [smul_eq_mul, Polynomial.C_mul, mul_assoc, Polynomial.smul_eq_C_mul]

lemma polyNecklaceAction_smul_right {R : Type*} [CommRing R] (ψ : NecklaceRing R) (c : R)
    (g : R[X]) :
    polyNecklaceAction ψ (c • g) = c • polyNecklaceAction ψ g := by
  unfold polyNecklaceAction
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, mul_left_comm,
    ← Polynomial.smul_eq_C_mul]

lemma polyNecklaceAction_mul {R : Type*} [CommRing R] (ψ₁ ψ₂ : NecklaceRing R) (g : R[X]) :
    polyNecklaceAction (ψ₁ * ψ₂) g = polyNecklaceAction ψ₁ (polyNecklaceAction ψ₂ g) := by
  induction ψ₁ using MonoidAlgebra.induction_linear with
  | zero =>
    rw [zero_mul, polyNecklaceAction_zero, polyNecklaceAction_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, polyNecklaceAction_add, polyNecklaceAction_add, hx₁, hx₂]
  | single k c =>
    induction ψ₂ using MonoidAlgebra.induction_linear with
    | zero =>
      rw [mul_zero, polyNecklaceAction_zero, polyNecklaceAction_zero_right]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, polyNecklaceAction_add, hy₁, hy₂, polyNecklaceAction_add,
        polyNecklaceAction_add_right]
    | single l d =>
      rw [MonoidAlgebra.single_mul_single, polyNecklaceAction_single, polyNecklaceAction_single,
        polyNecklaceAction_single, Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc,
        ← Polynomial.C_mul, Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul]

/-- The polynomial `X^(m + n) - X^m` divides `X^(m * k + n * k) - X^(m * k)` for all `k ∈ ℕ`. -/
lemma X_pow_sub_dvd_comp_X_pow (m n k : ℕ) :
    (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]) ∣
      ((Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])).comp (Polynomial.X ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hleft : (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]) =
        Polynomial.X ^ m * (Polynomial.X ^ n - 1) := by
      rw [pow_add]
      ring
    have hright : ((Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])).comp (Polynomial.X ^ k) =
        Polynomial.X ^ (m * k) * ((Polynomial.X ^ k) ^ n - 1) := by
      simp only [Polynomial.sub_comp, Polynomial.X_pow_comp, ← pow_mul]
      rw [mul_add, pow_add]
      ring
    rw [hright, hleft]
    refine mul_dvd_mul (pow_dvd_pow Polynomial.X
      (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk))) ?_
    rw [← pow_mul, mul_comm k n, pow_mul]
    exact sub_one_dvd_pow_sub_one (Polynomial.X ^ n : ℚ[X]) k

lemma sub_dvd_comp_sub_comp {R : Type*} [CommRing R] (P A B : R[X]) :
    A - B ∣ P.comp A - P.comp B := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.add_comp, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n c =>
    rw [Polynomial.monomial_comp, Polynomial.monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow A B n) _

/-- Helper evaluating `P(X^a)` in `ℚ[X]/(X^{m+n} - X^m)` for `a` modulo `m + n = m`. -/
@[expose]
noncomputable def polyCompQuotPow (m n : ℕ) (P : ℚ[X]) (q : QuotNecklaceMonoid m n) :
    ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])} :=
  Quotient.liftOn' q
    (fun a ↦ Ideal.Quotient.mk _ (P.comp (Polynomial.X ^ a)))
    fun a b h ↦ by
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      rcases h with rfl | ⟨hx, hy, hmod⟩
      · rw [sub_self]
        exact dvd_zero _
      · obtain ⟨q₁, rfl⟩ : ∃ q₁, a = m + q₁ := ⟨a - m, (Nat.add_sub_of_le hx).symm⟩
        obtain ⟨q₂, rfl⟩ : ∃ q₂, b = m + q₂ := ⟨b - m, (Nat.add_sub_of_le hy).symm⟩
        have hq : q₁ ≡ q₂ [MOD n] := (Nat.ModEq.add_iff_left rfl).mp hmod
        have hdvd_pow : (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]) ∣
            Polynomial.X ^ (m + q₁) - Polynomial.X ^ (m + q₂) := by
          have hmul_lhs : (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]) =
              Polynomial.X ^ m * (Polynomial.X ^ n - 1) := by
            rw [pow_add]
            ring
          rw [hmul_lhs, pow_add, pow_add, ← mul_sub]
          exact mul_dvd_mul (dvd_refl (Polynomial.X ^ m : ℚ[X])) (by
            have hdiff : (Polynomial.X ^ q₁ - Polynomial.X ^ q₂ : ℚ[X]) =
                Polynomial.X ^ min q₁ q₂ *
                  (Polynomial.X ^ (q₁ - min q₁ q₂) - Polynomial.X ^ (q₂ - min q₁ q₂)) := by
              rw [mul_sub, ← pow_add, ← pow_add,
                Nat.add_sub_of_le (min_le_left q₁ q₂), Nat.add_sub_of_le (min_le_right q₁ q₂)]
            rw [hdiff]
            refine dvd_mul_of_dvd_right ?_ _
            rcases eq_or_ne n 0 with rfl | hn0
            · have hqeq : q₁ = q₂ := Nat.modEq_zero_iff.mp hq
              subst hqeq
              simp
            · rcases le_total q₁ q₂ with hle | hle
              · rw [min_eq_left hle, Nat.sub_self, pow_zero]
                obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hq
                have ht : q₂ - q₁ = n * k.toNat := by
                  have hn1 : (1 : ℤ) ≤ n := by omega
                  have hk0 : 0 ≤ k := by nlinarith
                  zify [hle] at hk ⊢
                  nlinarith [Int.toNat_of_nonneg hk0]
                rw [ht, pow_mul, ← neg_sub ((Polynomial.X ^ n : ℚ[X]) ^ k.toNat) 1]
                exact dvd_neg.mpr (sub_one_dvd_pow_sub_one (Polynomial.X ^ n : ℚ[X]) k.toNat)
              · rw [min_eq_right hle, Nat.sub_self, pow_zero]
                obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hq.symm
                have ht : q₁ - q₂ = n * k.toNat := by
                  have hn1 : (1 : ℤ) ≤ n := by omega
                  have hk0 : 0 ≤ k := by nlinarith
                  zify [hle] at hk ⊢
                  nlinarith [Int.toNat_of_nonneg hk0]
                rw [ht, pow_mul]
                exact sub_one_dvd_pow_sub_one (Polynomial.X ^ n : ℚ[X]) k.toNat)
        exact dvd_trans hdvd_pow (sub_dvd_comp_sub_comp P _ _)

lemma polyCompQuotPow_mk (m n : ℕ) (P : ℚ[X]) (a : ℕ) :
    polyCompQuotPow m n P (toQuotNecklaceMonoid m n a) =
      Ideal.Quotient.mk _ (P.comp (Polynomial.X ^ a)) :=
  rfl

/-- Descent of `polyNecklaceAction` to `ℚ[X] ⧸ Ideal.span {X^(m+n) - X^m}` factoring through
`QuotNecklaceRing ℚ m n`. -/
@[expose]
noncomputable def quotPolyAction (m n : ℕ) (ψ : QuotNecklaceRing ℚ m n)
    (g : ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :
    ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])} :=
  Quotient.liftOn' g
    (fun P ↦ ψ.coeff.sum fun q c ↦ c • polyCompQuotPow m n P q)
    fun P₁ P₂ hP ↦ by
      rw [Submodule.quotientRel_def, Ideal.mem_span_singleton] at hP
      rw [Finsupp.sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      refine Quotient.inductionOn' q fun a ↦ ?_
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton, ← Polynomial.sub_comp]
      obtain ⟨Q, hQ⟩ := hP
      exact dvd_trans (X_pow_sub_dvd_comp_X_pow m n a)
        ⟨Q.comp (Polynomial.X ^ a), by rw [hQ, Polynomial.mul_comp]⟩

lemma quotPolyAction_mk_poly (m n : ℕ) (ψ : QuotNecklaceRing ℚ m n) (P : ℚ[X]) :
    quotPolyAction m n ψ (Ideal.Quotient.mk _ P) =
      ψ.coeff.sum fun q c ↦ c • polyCompQuotPow m n P q :=
  Quotient.liftOn'_mk'' _ _ P

lemma quotPolyAction_mk (m n : ℕ) (ψ : NecklaceRing ℚ) (P : ℚ[X]) :
    quotPolyAction m n (toQuotNecklaceRing ℚ m n ψ) (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (polyNecklaceAction ψ P) := by
  have hmap : (toQuotNecklaceRing ℚ m n ψ).coeff =
      ψ.coeff.mapDomain (toQuotNecklaceMonoid m n) := rfl
  rw [quotPolyAction_mk_poly, hmap,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul]),
    polyNecklaceAction, map_finsuppSum]
  refine Finsupp.sum_congr fun k _ ↦ ?_
  rw [polyCompQuotPow_mk, ← Polynomial.smul_eq_C_mul]
  rfl

/-- Surjectivity of the canonical quotient ring homomorphism `RΨ →+* RΨ_{m,n}`. -/
lemma toQuotNecklaceRing_surjective (R : Type*) [Semiring R] (m n : ℕ) :
    Function.Surjective (toQuotNecklaceRing R m n) := by
  intro ψ
  induction ψ using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x₁ x₂ hx₁ hx₂ =>
    obtain ⟨y₁, rfl⟩ := hx₁
    obtain ⟨y₂, rfl⟩ := hx₂
    exact ⟨y₁ + y₂, map_add _ _ _⟩
  | single q c =>
    obtain ⟨k, rfl⟩ := (cyclicTailMulCon m n).mk'_surjective q
    refine ⟨MonoidAlgebra.single k c, ?_⟩
    change MonoidAlgebra.mapDomainRingHom R (toQuotNecklaceMonoid m n)
      (MonoidAlgebra.single k c) = _
    simp [MonoidAlgebra.mapDomain_single, toQuotNecklaceMonoid]

private lemma toQuotNecklaceRing_smul (m n : ℕ) (c : ℚ) (ψ : NecklaceRing ℚ) :
    toQuotNecklaceRing ℚ m n (c • ψ) = c • toQuotNecklaceRing ℚ m n ψ := by
  ext q
  change ((c • ψ).coeff.mapDomain (toQuotNecklaceMonoid m n)) q =
    (c • toQuotNecklaceRing ℚ m n ψ).coeff q
  rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul]
  rfl

private lemma quotPoly_mk_smul (m n : ℕ) (c : ℚ) (P : ℚ[X]) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])})
      (c • P) =
      c • Ideal.Quotient.mk _ P :=
  rfl

@[simp]
lemma quotPolyAction_zero (m n : ℕ)
    (g : ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :
    quotPolyAction m n 0 g = 0 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_zero (toQuotNecklaceRing ℚ m n), quotPolyAction_mk, polyNecklaceAction_zero,
    map_zero]

lemma quotPolyAction_add (m n : ℕ) (ψ₁ ψ₂ : QuotNecklaceRing ℚ m n)
    (g : ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :
    quotPolyAction m n (ψ₁ + ψ₂) g = quotPolyAction m n ψ₁ g + quotPolyAction m n ψ₂ g := by
  obtain ⟨a₁, rfl⟩ := toQuotNecklaceRing_surjective ℚ m n ψ₁
  obtain ⟨a₂, rfl⟩ := toQuotNecklaceRing_surjective ℚ m n ψ₂
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_add, quotPolyAction_mk, quotPolyAction_mk, quotPolyAction_mk,
    polyNecklaceAction_add, map_add]

@[simp]
lemma quotPolyAction_one (m n : ℕ)
    (g : ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :
    quotPolyAction m n 1 g = g := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_one (toQuotNecklaceRing ℚ m n), quotPolyAction_mk, polyNecklaceAction_one]

lemma quotPolyAction_mul (m n : ℕ) (ψ₁ ψ₂ : QuotNecklaceRing ℚ m n)
    (g : ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :
    quotPolyAction m n (ψ₁ * ψ₂) g = quotPolyAction m n ψ₁ (quotPolyAction m n ψ₂ g) := by
  obtain ⟨a₁, rfl⟩ := toQuotNecklaceRing_surjective ℚ m n ψ₁
  obtain ⟨a₂, rfl⟩ := toQuotNecklaceRing_surjective ℚ m n ψ₂
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_mul, quotPolyAction_mk, quotPolyAction_mk, quotPolyAction_mk,
    polyNecklaceAction_mul]

@[simp]
lemma quotPolyAction_zero_right (m n : ℕ) (ψ : QuotNecklaceRing ℚ m n) :
    quotPolyAction m n ψ 0 = 0 := by
  obtain ⟨a, rfl⟩ := toQuotNecklaceRing_surjective ℚ m n ψ
  rw [← map_zero (Ideal.Quotient.mk _), quotPolyAction_mk, polyNecklaceAction_zero_right,
    map_zero]

lemma quotPolyAction_add_right (m n : ℕ) (ψ : QuotNecklaceRing ℚ m n)
    (g₁ g₂ : ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :
    quotPolyAction m n ψ (g₁ + g₂) = quotPolyAction m n ψ g₁ + quotPolyAction m n ψ g₂ := by
  obtain ⟨a, rfl⟩ := toQuotNecklaceRing_surjective ℚ m n ψ
  obtain ⟨P₁, rfl⟩ := Ideal.Quotient.mk_surjective g₁
  obtain ⟨P₂, rfl⟩ := Ideal.Quotient.mk_surjective g₂
  rw [← map_add, quotPolyAction_mk, quotPolyAction_mk, quotPolyAction_mk,
    polyNecklaceAction_add_right, map_add]

lemma quotPolyAction_smul (m n : ℕ) (c : ℚ) (ψ : QuotNecklaceRing ℚ m n)
    (g : ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :
    quotPolyAction m n (c • ψ) g = c • quotPolyAction m n ψ g := by
  obtain ⟨a, rfl⟩ := toQuotNecklaceRing_surjective ℚ m n ψ
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← toQuotNecklaceRing_smul, quotPolyAction_mk, quotPolyAction_mk,
    polyNecklaceAction_smul, quotPoly_mk_smul]

lemma quotPolyAction_smul_right (m n : ℕ) (ψ : QuotNecklaceRing ℚ m n) (c : ℚ)
    (g : ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :
    quotPolyAction m n ψ (c • g) = c • quotPolyAction m n ψ g := by
  obtain ⟨a, rfl⟩ := toQuotNecklaceRing_surjective ℚ m n ψ
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← quotPoly_mk_smul, quotPolyAction_mk, quotPolyAction_mk,
    polyNecklaceAction_smul_right, quotPoly_mk_smul]

/-- Scalar multiplication of `NecklaceRing R` on `R[X]` via `polyNecklaceAction`. -/
@[expose, instance_reducible]
noncomputable def polyNecklaceSMul (R : Type*) [CommRing R] : SMul (NecklaceRing R) R[X] where
  smul := polyNecklaceAction

/-- `NecklaceRing R`-module structure on `R[X]` via `polyNecklaceAction`. -/
@[expose, instance_reducible]
noncomputable def polyNecklaceModule (R : Type*) [CommRing R] : Module (NecklaceRing R) R[X] :=
  let : SMul (NecklaceRing R) R[X] := polyNecklaceSMul R
  { one_smul := polyNecklaceAction_one
    mul_smul := polyNecklaceAction_mul
    smul_zero := polyNecklaceAction_zero_right
    smul_add := polyNecklaceAction_add_right
    add_smul := polyNecklaceAction_add
    zero_smul := polyNecklaceAction_zero }

/-- Scalar multiplication of `QuotNecklaceRing ℚ m n` on `ℚ[X]/(X^{m+n} - X^m)` via
`quotPolyAction`. -/
@[expose, instance_reducible]
noncomputable def quotPolyNecklaceSMul (m n : ℕ) :
    SMul (QuotNecklaceRing ℚ m n)
      (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) where
  smul := quotPolyAction m n

/-- `QuotNecklaceRing ℚ m n`-module structure on `ℚ[X]/(X^{m+n} - X^m)` via
`quotPolyAction`. -/
@[expose, instance_reducible]
noncomputable def quotPolyNecklaceModule (m n : ℕ) :
    Module (QuotNecklaceRing ℚ m n)
      (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :=
  let : SMul (QuotNecklaceRing ℚ m n)
      (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :=
    quotPolyNecklaceSMul m n
  { one_smul := quotPolyAction_one m n
    mul_smul := quotPolyAction_mul m n
    smul_zero := quotPolyAction_zero_right m n
    smul_add := quotPolyAction_add_right m n
    add_smul := quotPolyAction_add m n
    zero_smul := quotPolyAction_zero m n }

scoped[Papers.arxiv_2108_09333.NecklaceModule] attribute [instance]
  polyNecklaceSMul polyNecklaceModule quotPolyNecklaceSMul quotPolyNecklaceModule

/-- Evaluation of `QuotNecklaceRing ℚ m n` on `x ∈ ℚ[X]/(x^{m+n} - x^m)` as a `ℚ`-linear map. -/
@[expose]
noncomputable def quotNecklaceToQuotPolyLinear (m n : ℕ) :
    QuotNecklaceRing ℚ m n →ₗ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) where
  toFun ψ := quotPolyAction m n ψ (Ideal.Quotient.mk _ Polynomial.X)
  map_add' ψ₁ ψ₂ := by
    rw [quotPolyAction_mk_poly, quotPolyAction_mk_poly, quotPolyAction_mk_poly,
      MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])]
  map_smul' c ψ := by
    rw [quotPolyAction_mk_poly, quotPolyAction_mk_poly, RingHom.id_apply,
      MonoidAlgebra.coeff_smul,
      Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun q _ ↦ ?_
    rw [smul_eq_mul, mul_smul]

lemma quotNecklaceToQuotPolyLinear_one (m n : ℕ) :
    quotNecklaceToQuotPolyLinear m n 1 = Ideal.Quotient.mk _ Polynomial.X := by
  dsimp only [quotNecklaceToQuotPolyLinear]
  rw [LinearMap.coe_mk, AddHom.coe_mk, quotPolyAction_one]

lemma quotNecklaceToQuotPolyLinear_mul (m n : ℕ) (ψ₁ ψ₂ : QuotNecklaceRing ℚ m n) :
    quotNecklaceToQuotPolyLinear m n (ψ₁ * ψ₂) =
      quotPolyAction m n ψ₁ (quotNecklaceToQuotPolyLinear m n ψ₂) := by
  dsimp only [quotNecklaceToQuotPolyLinear]
  rw [LinearMap.coe_mk, AddHom.coe_mk, quotPolyAction_mul]

/-- `ℚ`-linear equivalence `QuotNecklaceRing ℚ m n ≃ₗ[ℚ] (Fin (m + n) →₀ ℚ)` for `1 ≤ n`. -/
@[expose]
noncomputable def quotNecklaceEquivFinsupp {m n : ℕ} (hn : 1 ≤ n) :
    QuotNecklaceRing ℚ m n ≃ₗ[ℚ] (Fin (m + n) →₀ ℚ) where
  toFun ψ := ψ.coeff.mapDomain (quotNecklaceMonoidEquivFin hn)
  invFun f := ⟨f.mapDomain (quotNecklaceMonoidEquivFin hn).symm⟩
  left_inv ψ := by
    ext q
    change ((ψ.coeff.mapDomain (quotNecklaceMonoidEquivFin hn)).mapDomain
      (quotNecklaceMonoidEquivFin hn).symm) q = ψ.coeff q
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  right_inv f := by
    ext i
    change ((f.mapDomain (quotNecklaceMonoidEquivFin hn).symm).mapDomain
      (quotNecklaceMonoidEquivFin hn)) i = f i
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  map_add' ψ₁ ψ₂ := by
    rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add]
  map_smul' c ψ := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul, RingHom.id_apply]

/-- Lemma 2.9: `quotNecklaceToQuotPolyLinear` is a `ℚ`-linear isomorphism
`ℚΨ_{m,n} ≃ₗ[ℚ] ℚ[x]/(x^{m+n} - x^m)`. -/
@[expose]
noncomputable def quotNecklaceEquivQuotPoly {m n : ℕ} (hn : 1 ≤ n) :
    QuotNecklaceRing ℚ m n ≃ₗ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) := by
  have hmonic : (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]).Monic := by
    refine Polynomial.monic_X_pow_sub ?_
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_add_of_pos_right hn)
  have hdeg : (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]).natDegree = m + n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (m + n)
    · rw [Polynomial.natDegree_X_pow (m + n), Polynomial.natDegree_X_pow m]
      exact Nat.lt_add_of_pos_right hn
  let pb := AdjoinRoot.powerBasis' hmonic
  let b := pb.basis
  have hdim : pb.dim = m + n := hdeg
  let e : QuotNecklaceRing ℚ m n ≃ₗ[ℚ] (Fin (m + n) →₀ ℚ) := quotNecklaceEquivFinsupp hn
  let e' : (Fin (m + n) →₀ ℚ) ≃ₗ[ℚ]
      AdjoinRoot (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]) :=
    (Finsupp.domLCongr (finCongr hdim.symm)).trans b.repr.symm
  have heq : ⇑(quotNecklaceToQuotPolyLinear m n) = ⇑(e.trans e') := by
    ext ψ
    have hψ : ψ = ψ.coeff.sum fun q c ↦ MonoidAlgebra.single q c := by
      ext q
      rw [Finsupp.sum, MonoidAlgebra.coeff_sum]
      exact DFunLike.congr_fun (Finsupp.sum_single ψ.coeff).symm q
    rw [LinearEquiv.trans_apply]
    conv_lhs => rw [hψ]
    conv_rhs => rw [hψ]
    simp only [map_finsuppSum]
    refine Finsupp.sum_congr fun q _ ↦ ?_
    obtain ⟨a, rfl⟩ := (cyclicTailMulCon m n).mk'_surjective q
    have hsingle : MonoidAlgebra.single ((cyclicTailMulCon m n).mk' a)
        (ψ.coeff ((cyclicTailMulCon m n).mk' a)) =
        toQuotNecklaceRing ℚ m n
          (MonoidAlgebra.single a (ψ.coeff ((cyclicTailMulCon m n).mk' a))) := by
      change MonoidAlgebra.single (toQuotNecklaceMonoid m n a) _ =
        MonoidAlgebra.mapDomainRingHom ℚ (toQuotNecklaceMonoid m n) (MonoidAlgebra.single a _)
      simp [MonoidAlgebra.mapDomain_single]
    rw [hsingle]
    dsimp only [quotNecklaceToQuotPolyLinear]
    rw [LinearMap.coe_mk, AddHom.coe_mk, quotPolyAction_mk,
      polyNecklaceAction_single, Polynomial.X_comp, ← hsingle]
    have he_single : e (MonoidAlgebra.single ((cyclicTailMulCon m n).mk' a)
        (ψ.coeff ((cyclicTailMulCon m n).mk' a))) =
        Finsupp.single (quotNecklaceMonoidEquivFin hn ((cyclicTailMulCon m n).mk' a))
          (ψ.coeff ((cyclicTailMulCon m n).mk' a)) := by
      change (MonoidAlgebra.single _ _).coeff.mapDomain _ = _
      rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
    rw [he_single]
    dsimp only [e']
    rw [LinearEquiv.trans_apply, Finsupp.domLCongr_single,
      Module.Basis.repr_symm_single, finCongr_apply, Fin.cast_mk, pb.basis_eq_pow]
    change Ideal.Quotient.mk _ (Polynomial.C (ψ.coeff ((cyclicTailMulCon m n).mk' a)) *
      Polynomial.X ^ a) =
      ψ.coeff ((cyclicTailMulCon m n).mk' a) • pb.gen ^ reduceCyclicTail m n a
    have hgen : pb.gen ^ reduceCyclicTail m n a =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])})
          (Polynomial.X ^ reduceCyclicTail m n a) := by
      rw [AdjoinRoot.powerBasis'_gen]
      rfl
    rw [hgen]
    have hred : Ideal.Quotient.mk
        (Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])})
        (Polynomial.X ^ a) =
        Ideal.Quotient.mk _ (Polynomial.X ^ reduceCyclicTail m n a) := by
      have hrel : cyclicTailRel m n a (reduceCyclicTail m n a) := by
        rw [cyclicTailRel_iff_reduce_eq]
        exact (reduceCyclicTail_idempotent hn a).symm
      have hcomp := congr_arg (polyCompQuotPow m n Polynomial.X)
        ((cyclicTailMulCon m n).eq.mpr hrel)
      change Ideal.Quotient.mk _ (Polynomial.X.comp (Polynomial.X ^ a)) =
        Ideal.Quotient.mk _ (Polynomial.X.comp (Polynomial.X ^ reduceCyclicTail m n a)) at hcomp
      rw [Polynomial.X_comp, Polynomial.X_comp] at hcomp
      exact hcomp
    change Ideal.Quotient.mk _ (Polynomial.C (ψ.coeff ((cyclicTailMulCon m n).mk' a)) *
      Polynomial.X ^ a) =
      ψ.coeff ((cyclicTailMulCon m n).mk' a) • Ideal.Quotient.mk _
        (Polynomial.X ^ reduceCyclicTail m n a)
    rw [← hred, ← Polynomial.smul_eq_C_mul]
    rfl
  exact LinearEquiv.ofBijective (quotNecklaceToQuotPolyLinear m n) (heq ▸ (e.trans e').bijective)

lemma quotNecklaceToQuotPolyLinear_injective {m n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (quotNecklaceToQuotPolyLinear m n) :=
  (quotNecklaceEquivQuotPoly hn).injective

section NecklaceModuleEquiv

open scoped Papers.arxiv_2108_09333.NecklaceModule

/-- Lemma 2.9: `quotNecklaceToQuotPolyLinear` is a `ℚΨ_{m,n}`-module isomorphism
`ℚΨ_{m,n} ≃ₗ[ℚΨ_{m,n}] ℚ[x]/(x^{m+n} - x^m)` sending `1` to `x̄`. -/
@[expose]
noncomputable def quotNecklaceModuleEquivQuotPoly {m n : ℕ} (hn : 1 ≤ n) :
    QuotNecklaceRing ℚ m n ≃ₗ[QuotNecklaceRing ℚ m n]
      (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :=
  let f : QuotNecklaceRing ℚ m n →ₗ[QuotNecklaceRing ℚ m n]
      (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])}) :=
    { toFun := quotNecklaceToQuotPolyLinear m n
      map_add' := (quotNecklaceToQuotPolyLinear m n).map_add
      map_smul' := fun ψ₁ ψ₂ ↦ by
        rw [smul_eq_mul, RingHom.id_apply]
        exact quotNecklaceToQuotPolyLinear_mul m n ψ₁ ψ₂ }
  LinearEquiv.ofBijective f (quotNecklaceEquivQuotPoly hn).bijective

@[simp]
lemma quotNecklaceModuleEquivQuotPoly_apply {m n : ℕ} (hn : 1 ≤ n)
    (ψ : QuotNecklaceRing ℚ m n) :
    quotNecklaceModuleEquivQuotPoly hn ψ = quotNecklaceToQuotPolyLinear m n ψ :=
  rfl

lemma quotNecklaceModuleEquivQuotPoly_one {m n : ℕ} (hn : 1 ≤ n) :
    quotNecklaceModuleEquivQuotPoly (m := m) hn 1 = Ideal.Quotient.mk _ Polynomial.X :=
  quotNecklaceToQuotPolyLinear_one m n

/-- Lemma 2.9: action of `[k] ∈ RΨ` on `g(x) ∈ R[x]` sends `g(x)` to `g(x^k)`. -/
lemma neckGen_smul_poly {R : Type*} [CommRing R] (k : ℕ) (g : R[X]) :
    neckGen R k • g = g.comp (Polynomial.X ^ k) := by
  change polyNecklaceAction (MonoidAlgebra.single k 1) g = _
  rw [polyNecklaceAction_single, Polynomial.C_1, one_mul]

/-- Lemma 2.9: the `ℚΨ`-action on `ℚ[x]` descends to `ℚ[x]/(x^{m+n} - x^m)` and factors
through `ℚΨ_{m,n}`. -/
lemma toQuotNecklaceRing_smul_mk (m n : ℕ) (ψ : NecklaceRing ℚ) (P : ℚ[X]) :
    toQuotNecklaceRing ℚ m n ψ •
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X])})
          P =
      Ideal.Quotient.mk _ (ψ • P) :=
  quotPolyAction_mk m n ψ P

/-- Lemma 2.9: the `ℚΨ_{m,n}`-module isomorphism `ℚΨ_{m,n} ≃ₗ ℚ[x]/(x^{m+n} - x^m)` is also
`ℚ`-linear. -/
lemma quotNecklaceModuleEquivQuotPoly_smul_rat {m n : ℕ} (hn : 1 ≤ n) (c : ℚ)
    (ψ : QuotNecklaceRing ℚ m n) :
    quotNecklaceModuleEquivQuotPoly hn (c • ψ) =
      c • quotNecklaceModuleEquivQuotPoly hn ψ := by
  rw [quotNecklaceModuleEquivQuotPoly_apply, quotNecklaceModuleEquivQuotPoly_apply, map_smul]

end NecklaceModuleEquiv

/-! ### Core, cocore, necklace polynomials `M_d(x)`, and Proposition 2.12 -/

/-- The core of a positive integer `d`: its largest squarefree factor
`UniqueFactorizationMonoid.radical d`. -/
@[expose]
noncomputable def core (d : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical d

/-- The cocore of a positive integer `d`: `d / core d`. -/
@[expose]
noncomputable def cocore (d : ℕ) : ℕ :=
  d / core d

lemma core_dvd (d : ℕ) : core d ∣ d :=
  UniqueFactorizationMonoid.radical_dvd_self

lemma core_pos (d : ℕ) : 1 ≤ core d :=
  Nat.pos_of_ne_zero UniqueFactorizationMonoid.radical_ne_zero

lemma cocore_mul_core (d : ℕ) : cocore d * core d = d :=
  Nat.div_mul_cancel (core_dvd d)

lemma cocore_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ cocore d := by
  have h := cocore_mul_core d
  rcases Nat.eq_zero_or_pos (cocore d) with hc | hc
  · rw [hc, zero_mul] at h
    omega
  · exact hc

lemma cocore_dvd_div_of_squarefree {d e : ℕ} (he : e ∣ d) (hsf : Squarefree e) :
    cocore d ∣ d / e := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [cocore]
  have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hd0 he
  have hcore_dvd : e ∣ core d :=
    (UniqueFactorizationMonoid.dvd_radical_iff hsf.isRadical hd0).mpr he
  obtain ⟨k, hk⟩ := hcore_dvd
  have hmul : d = (cocore d * k) * e := by
    calc d = cocore d * core d := (cocore_mul_core d).symm
      _ = cocore d * (e * k) := by rw [hk]
      _ = (cocore d * k) * e := by ring
  refine ⟨k, ?_⟩
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero he0)
    ((Nat.div_mul_cancel he).trans hmul)

lemma cocore_le_div_of_squarefree {d e : ℕ} (hd : 1 ≤ d) (he : e ∣ d) (hsf : Squarefree e) :
    cocore d ≤ d / e := by
  have hdvd := cocore_dvd_div_of_squarefree he hsf
  have hpos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd (by omega) he)
    (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at he; omega)
  exact Nat.le_of_dvd hpos hdvd

/-- The `d`-th necklace polynomial `M_d(x) := (1 / d) ∑_{e ∣ d} μ(e) x^{d/e} ∈ ℚ[x]`. -/
@[expose]
noncomputable def necklacePoly (d : ℕ) : ℚ[X] :=
  Polynomial.C ((d : ℚ)⁻¹) *
    ∑ e ∈ d.divisors, Polynomial.C (ArithmeticFunction.moebius e : ℚ) * Polynomial.X ^ (d / e)

lemma C_mul_necklacePoly {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.C (d : ℚ) * necklacePoly d =
      ∑ e ∈ d.divisors,
        Polynomial.C (ArithmeticFunction.moebius e : ℚ) * Polynomial.X ^ (d / e) := by
  unfold necklacePoly
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (by positivity), Polynomial.C_1, one_mul]

lemma polyNecklaceAction_necklaceOp_X (d : ℕ) :
    polyNecklaceAction (MonoidAlgebra.mapRingHom ℕ (Int.castRingHom ℚ)
      (necklaceOp d)) Polynomial.X =
      ∑ e ∈ d.divisors,
        Polynomial.C (ArithmeticFunction.moebius e : ℚ) * Polynomial.X ^ (d / e) := by
  unfold necklaceOp
  rw [map_sum]
  induction d.divisors using Finset.induction_on with
  | empty => simp [polyNecklaceAction_zero]
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he, polyNecklaceAction_add, ih,
      MonoidAlgebra.mapRingHom_single, polyNecklaceAction_single]
    simp

lemma X_pow_cocore_dvd_necklacePoly {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.X ^ cocore d ∣ necklacePoly d := by
  unfold necklacePoly
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun e he ↦ ?_) _
  by_cases hsf : Squarefree e
  · exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X
      (cocore_le_div_of_squarefree hd (Nat.dvd_of_mem_divisors he) hsf)) _
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

lemma toQuotNecklaceRing_mapRingHom {R S : Type*} [Semiring R] [Semiring S]
    (m n : ℕ) (f : R →+* S) (ψ : NecklaceRing R) :
    toQuotNecklaceRing S m n (MonoidAlgebra.mapRingHom ℕ f ψ) =
      MonoidAlgebra.mapRingHom (QuotNecklaceMonoid m n) f (toQuotNecklaceRing R m n ψ) := by
  ext q
  change (Finsupp.mapDomain (toQuotNecklaceMonoid m n) (ψ.coeff.mapRange f (map_zero f))) q =
    ((Finsupp.mapDomain (toQuotNecklaceMonoid m n) ψ.coeff).mapRange f (map_zero f)) q
  rw [← Finsupp.mapDomain_mapRange]
  exact fun _ _ ↦ map_add f _ _

/-- Proposition 2.12: if `1 ≤ n`, `1 ≤ d`, `m ≤ cocore d`, and `x^n - 1` divides `M_d(x)` in
`ℚ[x]`, then `φ_d = 0` in `ℤΨ_{m,n}` and `Φ_{f,d}^+ ≡ Φ_{f,d}^- mod ℤ_{m,n}{f}`. -/
theorem necklaceOp_quot_eq_zero {m n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hm : m ≤ cocore d) (hdvd : Polynomial.X ^ n - 1 ∣ necklacePoly d) :
    toQuotNecklaceRing ℤ m n (necklaceOp d) = 0 := by
  have hcoprime : IsCoprime (Polynomial.X ^ m : ℚ[X]) (Polynomial.X ^ n - 1) := by
    refine IsCoprime.pow_left ?_
    refine ⟨Polynomial.X ^ (n - 1), -1, ?_⟩
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc Polynomial.X ^ (n - 1) * Polynomial.X + (-1) * (Polynomial.X ^ n - (1 : ℚ[X]))
        = Polynomial.X ^ (n - 1 + 1) - Polynomial.X ^ n + (1 : ℚ[X]) := by
          rw [pow_succ]
          ring
      _ = Polynomial.X ^ n - Polynomial.X ^ n + (1 : ℚ[X]) := by rw [hn1]
      _ = 1 := by ring
  have hxm : Polynomial.X ^ m ∣ necklacePoly d :=
    dvd_trans (pow_dvd_pow Polynomial.X hm) (X_pow_cocore_dvd_necklacePoly hd)
  have hprod : (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]) ∣
      ∑ e ∈ d.divisors,
        Polynomial.C (ArithmeticFunction.moebius e : ℚ) * Polynomial.X ^ (d / e) := by
    have hsplit : (Polynomial.X ^ (m + n) - Polynomial.X ^ m : ℚ[X]) =
        Polynomial.X ^ m * (Polynomial.X ^ n - 1) := by
      rw [pow_add]
      ring
    rw [hsplit, ← C_mul_necklacePoly hd]
    exact dvd_mul_of_dvd_right (hcoprime.mul_dvd hxm hdvd) _
  let φ_rat : NecklaceRing ℚ :=
    MonoidAlgebra.mapRingHom ℕ (Int.castRingHom ℚ) (necklaceOp d)
  have hquot_zero : quotNecklaceToQuotPolyLinear m n (toQuotNecklaceRing ℚ m n φ_rat) = 0 := by
    dsimp only [quotNecklaceToQuotPolyLinear]
    rw [LinearMap.coe_mk, AddHom.coe_mk, quotPolyAction_mk, polyNecklaceAction_necklaceOp_X]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr hprod
  have hinj := quotNecklaceToQuotPolyLinear_injective (m := m) hn
  have hrat_zero : toQuotNecklaceRing ℚ m n φ_rat = 0 := hinj (hquot_zero.trans (map_zero _).symm)
  ext q
  have hq_rat : (toQuotNecklaceRing ℚ m n φ_rat).coeff q = 0 := by simp [hrat_zero]
  rw [toQuotNecklaceRing_mapRingHom, MonoidAlgebra.coeff_mapRingHom,
    Int.coe_castRingHom, Int.cast_eq_zero] at hq_rat
  exact hq_rat

/-- Consequence of Proposition 2.12 in `ℤ{f}`: under the same hypotheses,
`Φ_{f,d}^+ ≡ Φ_{f,d}^- mod ℤ_{m,n}{f}`. -/
theorem dynatomicCompPos_congr_neg {m n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hm : m ≤ cocore d) (hdvd : Polynomial.X ^ n - 1 ∣ necklacePoly d) :
    QuotCompEq m n (dynatomicCompPos d) (dynatomicCompNeg d) := by
  have h0 := necklaceOp_quot_eq_zero hn hd hm hdvd
  rw [necklaceOp_eq_pos_sub_neg, map_sub, sub_eq_zero] at h0
  refine powPsi_congr_of_quotEq _ ?_
  ext q
  have hq := congr_arg (fun f : QuotNecklaceRing ℤ m n ↦ f.coeff q) h0
  rw [toQuotNecklaceRing_mapRingHom, toQuotNecklaceRing_mapRingHom,
    MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom] at hq
  exact Nat.cast_injective hq

end Papers.arxiv_2108_09333
