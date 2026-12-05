module

public import PaperLib.InformationTheory.Coding.BSymbol
public import Papers.arxiv_2110_00805.GaussSums
public import Papers.arxiv_2110_00805.Preliminaries

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, Ferruh Ozbudak,
   "Complete b-symbol weight distribution of some irreducible cyclic codes", arXiv:2110.00805
   (v1), https://arxiv.org/abs/2110.00805. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Exact $b$-Symbol Hamming Weights of Irreducible Cyclic Codes

This module formalizes the projective $b$-symbol weight decomposition and exact codeword $b$-symbol
Hamming weight formulas of Zhu, Shi, and Özbudak (*Complete $b$-symbol weight distribution of some
irreducible cyclic codes*, `arXiv:2110.00805v1`, Sections 3, 4, and 5):

1. **Character-sum proof of the projective $b$-symbol weight identity (Section 5 Appendix and
   Section 4 Eq. (19))**: proves by additive character orthogonality over the $b$-dimensional
   $F$-subspace $V = \mathrm{span}_F \{1, \eta^N, \dots, \eta^{(b-1)N}\} \le E$ and its projective
   decomposition $V \setminus \{0\} = \bigsqcup_{\theta \in \mathcal{P}(b)} F^\times \theta$ that
   for $1 \le b \le r$,
   $$q^{b - 1} w_b(c(a)) = \sum_{\theta \in \mathcal{P}(b)} w_H(c(\theta a))
   \quad\text{and}\quad
   q^{b - 1} w_b(\hat{c}(a)) = \sum_{\theta \in \mathcal{P}(b)} w_H(\hat{c}(\theta a)).$$
2. **Exact $b$-symbol weight for $2 \le b < r$ (Theorem 3.1 and Section 4 Eqs. (20)–(23))**:
   combines the projective decomposition with the quadratic Gauss sum evaluation of
   $w_H(\hat{c}(x))$ to determine $w_b(c(a))$ explicitly in all four cases determined by
   $p \bmod 4 \in \{1, 3\}$ and whether $a \in E^\times$ is a square or non-square, expressed in
   terms of $\mu(b)$.
3. **Exact $b$-symbol weight for $r \le b$ (Theorem 3.2 and Section 4.2)**:
   proves that every nonzero codeword $c(a)$ ($a \in E^\times$) has constant $b$-symbol weight
   $w_b(c(a)) = n$ whenever $r \le b$ (in particular for $r \le b < n$).

## Main declarations

- `Papers.arxiv_2110_00805.pow_card_sub_one_mul_bSymbolWeight_codeword`,
  `Papers.arxiv_2110_00805.pow_card_sub_one_mul_bSymbolWeight_extCodeword`: Section 5 Appendix and
  Section 4 Eq. (19) projective weight decomposition identities.
- `Papers.arxiv_2110_00805.bSymbolWeight_codeword_of_isSquare_of_mod_four_eq_one`,
  `Papers.arxiv_2110_00805.bSymbolWeight_codeword_of_not_isSquare_of_mod_four_eq_one`,
  `Papers.arxiv_2110_00805.bSymbolWeight_codeword_of_isSquare_of_mod_four_eq_three`,
  `Papers.arxiv_2110_00805.bSymbolWeight_codeword_of_not_isSquare_of_mod_four_eq_three`,
  `Papers.arxiv_2110_00805.bSymbolWeight_codeword_of_isSquare`,
  `Papers.arxiv_2110_00805.bSymbolWeight_codeword_of_not_isSquare`: Theorem 3.1 exact $b$-symbol
  weights for $2 \le b < r$.
- `Papers.arxiv_2110_00805.bSymbolWeight_codeword_of_finrank_le`: Theorem 3.2 constant
  $b$-symbol weight $w_b(c(a)) = n$ for $r \le b$.

## Source correspondence

`main.tex`:
- Section 3, Theorem 3.1 (`\label{theorem.complete.b.symbol.C.b.small}`, lines 310–338) and
  Section 4, Eqs. (20)–(23) (`\label{ep10.proof.Theorem.small.b}`–
  `\label{ep13.proof.Theorem.small.b}`, lines 575–613):
  `bSymbolWeight_codeword_of_isSquare_of_mod_four_eq_one`,
  `bSymbolWeight_codeword_of_not_isSquare_of_mod_four_eq_one`,
  `bSymbolWeight_codeword_of_isSquare_of_mod_four_eq_three`,
  `bSymbolWeight_codeword_of_not_isSquare_of_mod_four_eq_three`,
  `bSymbolWeight_codeword_of_isSquare`,
  `bSymbolWeight_codeword_of_not_isSquare`.
- Section 3, Theorem 3.2 (`\label{theorem.complete.b.symbol.C.b.large}`, lines 348–353) and
  Section 4.2 (lines 614–636): `bSymbolWeight_codeword_of_finrank_le`.
- Section 4, Eq. (19) (`\label{ep9.proof.Theorem.small.b}`, lines 568–572) and Section 5 Appendix
  (lines 811–830): `pow_card_sub_one_mul_bSymbolWeight_codeword`,
  `pow_card_sub_one_mul_bSymbolWeight_extCodeword`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00805

attribute [local instance] ZMod.algebra

/-! ### 1. Character-Sum Proof of the Projective $b$-Symbol Weight Identity (Appendix & Eq. (19)) -/

section ProjectiveWeightIdentity

private lemma traceAddChar_trace_eq {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p] (w : E) :
    FiniteField.traceAddChar p F (Algebra.trace F E w) = FiniteField.traceAddChar p E w := by
  let _ : Module.Finite (ZMod p) F := Module.Finite.of_finite
  let _ : Module.Finite F E := Module.Finite.of_finite
  let _ : Module.Finite (ZMod p) E := Module.Finite.of_finite
  have : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap (ZMod p) E x = algebraMap F E (algebraMap (ZMod p) F x)
    exact DFunLike.congr_fun
      (Subsingleton.elim (algebraMap (ZMod p) E) ((algebraMap F E).comp (algebraMap (ZMod p) F))) x
  have htr : Algebra.trace (ZMod p) F (Algebra.trace F E w) = Algebra.trace (ZMod p) E w :=
    Algebra.trace_trace (R := ZMod p) (S := F) (T := E) w
  simp only [FiniteField.traceAddChar_apply, htr]

private lemma traceAddChar_mul_trace_eq {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p] (y : F) (w : E) :
    FiniteField.traceAddChar p F (y * Algebra.trace F E w) =
      FiniteField.traceAddChar p E (algebraMap F E y * w) := by
  rw [← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def, traceAddChar_trace_eq]

private lemma bSymbolRead_codeword_eq_zero_iff {F E : Type*} [Field F]
    [Field E] [Algebra F E] {n N b : ℕ} {η : E} (hn_pos : 0 < n) (hpow : (η ^ N) ^ n = 1)
    (a : E) (i : Fin n) :
    TauCeti.bSymbolRead b n (codeword F n N η a) i = 0 ↔
      ∀ u ∈ Submodule.span F (Set.range fun j : Fin b ↦ (η ^ N) ^ (j : ℕ)),
        Algebra.trace F E (a * (η ^ N) ^ (i : ℕ) * u) = 0 := by
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  constructor
  · intro h0 u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun u₁ u₂ _ _ h1 h2 ↦ by rw [mul_add, map_add, h1, h2, add_zero])
      (fun c u₁ _ h1 ↦ by rw [Algebra.mul_smul_comm, LinearMap.map_smul, h1, smul_zero]) hu
    rintro _ ⟨j, rfl⟩
    have hj := congrFun h0 j
    rw [TauCeti.bSymbolRead_apply_val, codeword_apply, Pi.zero_apply] at hj
    have hmod : (η ^ N) ^ ((i.1 + j.1) % n) = (η ^ N) ^ (i.1 + j.1) := by
      conv_rhs => rw [← Nat.div_add_mod (i.1 + j.1) n]
      rw [pow_add, pow_mul, hpow, one_pow, one_mul]
    rw [hmod, pow_add, ← mul_assoc] at hj
    exact hj
  · intro hall
    ext j
    rw [TauCeti.bSymbolRead_apply_val, codeword_apply, Pi.zero_apply]
    have hmod : (η ^ N) ^ ((i.1 + j.1) % n) = (η ^ N) ^ (i.1 + j.1) := by
      conv_rhs => rw [← Nat.div_add_mod (i.1 + j.1) n]
      rw [pow_add, pow_mul, hpow, one_pow, one_mul]
    rw [hmod, pow_add, ← mul_assoc]
    exact hall _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma sum_subspace_traceAddChar_eq_card {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (V : Submodule F E) [Fintype V] (z : E)
    (hall : ∀ u ∈ V, Algebra.trace F E (z * u) = 0) :
    (∑ u : V, FiniteField.traceAddChar p E (z * (u : E))) = (Fintype.card V : ℂ) := by
  have h1 : ∀ u : V, FiniteField.traceAddChar p E (z * (u : E)) = 1 := by
    intro u
    rw [← traceAddChar_trace_eq (F := F), hall u.1 u.2, AddChar.map_zero_eq_one]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma sum_subspace_traceAddChar_eq_zero {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (V : Submodule F E) [Fintype V] (z : E)
    (hall : ¬ ∀ u ∈ V, Algebra.trace F E (z * u) = 0) :
    (∑ u : V, FiniteField.traceAddChar p E (z * (u : E))) = 0 := by
  classical
  let _ := Fintype.ofFinite F
  push Not at hall
  obtain ⟨u₀, hu₀, hne⟩ := hall
  let u₀V : V := ⟨u₀, hu₀⟩
  have hshift : ∀ y : F,
      (∑ u : V, FiniteField.traceAddChar p E (z * (u : E))) =
        ∑ u : V, FiniteField.traceAddChar p E (z * ((u + y • u₀V : V) : E)) := by
    intro y
    symm
    exact Finset.sum_bij (fun u _ ↦ u + y • u₀V) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun v _ ↦ ⟨v - y • u₀V, Finset.mem_univ _, sub_add_cancel v _⟩)
      (fun _ _ ↦ rfl)
  have hmul : (Fintype.card F : ℂ) * (∑ u : V, FiniteField.traceAddChar p E (z * (u : E))) = 0 := by
    calc
      (Fintype.card F : ℂ) * (∑ u : V, FiniteField.traceAddChar p E (z * (u : E)))
          = ∑ _y : F, ∑ u : V, FiniteField.traceAddChar p E (z * (u : E)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ y : F, ∑ u : V, FiniteField.traceAddChar p E (z * ((u + y • u₀V : V) : E)) := by
            refine Finset.sum_congr rfl fun y _ ↦ hshift y
      _ = ∑ u : V, ∑ y : F,
            FiniteField.traceAddChar p F (Algebra.trace F E (z * (u : E)) +
              y * Algebra.trace F E (z * u₀)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← traceAddChar_trace_eq (F := F), Submodule.coe_add, Submodule.coe_smul,
              mul_add, map_add, Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
      _ = ∑ u : V, (FiniteField.traceAddChar p F (Algebra.trace F E (z * (u : E))) *
            ∑ y : F, FiniteField.traceAddChar p F (y * Algebra.trace F E (z * u₀))) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
      _ = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            have horth := FiniteField.sum_traceAddChar_mul p (Algebra.trace F E (z * u₀))
            rw [ite_eq_right hne] at horth
            simp_rw [mul_comm _ (Algebra.trace F E (z * u₀))]
            rw [horth, mul_zero]
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hmul).resolve_left hq_ne

private lemma sum_subspace_eq_one_add_projSet {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Finite E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] {N b : ℕ} {η : E}
    (hli : LinearIndependent F (fun j : Fin b ↦ (η ^ N) ^ (j : ℕ)))
    (V : Submodule F E) [Fintype V]
    (hV : V = Submodule.span F (Set.range fun j : Fin b ↦ (η ^ N) ^ (j : ℕ))) (z : E) :
    (∑ u : V, FiniteField.traceAddChar p E (z * (u : E))) =
      1 + ∑ θ ∈ projSet F N η b, ∑ y : Fˣ,
        FiniteField.traceAddChar p F ((y : F) * Algebra.trace F E (θ * z)) := by
  classical
  have h0 := Finset.add_sum_erase (Finset.univ : Finset V)
    (fun u : V ↦ FiniteField.traceAddChar p E (z * (u : E))) (Finset.mem_univ (0 : V))
  rw [ZeroMemClass.coe_zero, mul_zero, AddChar.map_zero_eq_one] at h0
  rw [← h0]
  congr 1
  let f : Fˣ × projSet F N η b → V := fun q ↦
    ⟨(q.1 : F) • (q.2 : E), by
      rw [hV]
      obtain ⟨j, c, -, -, hc⟩ := mem_projSet_iff.mp q.2.2
      rw [hc, Finset.smul_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  have hf_mem : ∀ q : Fˣ × projSet F N η b, f q ∈ (Finset.univ : Finset V).erase 0 := by
    intro q
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0'
    have hval : (q.1 : F) • (q.2 : E) = 0 := congrArg Subtype.val h0'
    rcases smul_eq_zero.mp hval with hu | hθ
    · exact Units.ne_zero q.1 hu
    · exact zero_notMem_projSet hli (hθ ▸ q.2.2)
  have hsum_bij :
      (∑ u ∈ (Finset.univ : Finset V).erase 0, FiniteField.traceAddChar p E (z * (u : E))) =
        ∑ q : Fˣ × projSet F N η b, FiniteField.traceAddChar p E (z * ((f q : V) : E)) := by
    refine (Finset.sum_bij (fun q _ ↦ f q) (fun q _ ↦ hf_mem q) ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro q₁ _ q₂ _ h
      have hval : (q₁.1 : F) • (q₁.2 : E) = (q₂.1 : F) • (q₂.2 : E) := congrArg Subtype.val h
      obtain ⟨_, _, huniq⟩ := existsUnique_units_smul_projSet hli
        (hV ▸ (f q₂).2) (fun h0' ↦ (Finset.mem_erase.mp (hf_mem q₂)).1 (Subtype.ext h0'))
      exact (huniq q₁ hval).trans (huniq q₂ rfl).symm
    · intro u hu
      have hu0 : (u : E) ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h0')
      obtain ⟨q, hq, _⟩ := existsUnique_units_smul_projSet hli (hV ▸ u.2) hu0
      exact ⟨q, Finset.mem_univ _, Subtype.ext hq⟩
  have hsum_prod :
      (∑ q : Fˣ × projSet F N η b, FiniteField.traceAddChar p E (z * ((f q : V) : E))) =
        ∑ θ ∈ projSet F N η b, ∑ y : Fˣ,
          FiniteField.traceAddChar p E (z * ((y : F) • θ)) := by
    rw [Fintype.sum_prod_type_right (f := fun q : Fˣ × projSet F N η b ↦
      FiniteField.traceAddChar p E (z * ((f q : V) : E)))]
    exact Finset.sum_attach (projSet F N η b) fun θ ↦
      ∑ y : Fˣ, FiniteField.traceAddChar p E (z * ((y : F) • θ))
  rw [hsum_bij, hsum_prod]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [traceAddChar_mul_trace_eq]
  congr 1
  rw [Algebra.smul_def]
  ring

/-- **Section 5 Appendix identity**: for `1 ≤ b ≤ Module.finrank F E`,
`Fintype.card F ^ (b - 1) * TauCeti.bSymbolWeight b (codeword F n N η a) =
  ∑ θ ∈ projSet F N η b, hammingNorm (codeword F n N η (θ * a))`. -/
theorem pow_card_sub_one_mul_bSymbolWeight_codeword {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] {n N b : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) (hb1 : 1 ≤ b) (hbr : b ≤ Module.finrank F E)
    (a : E) :
    Fintype.card F ^ (b - 1) * TauCeti.bSymbolWeight b (codeword F n N η a) =
      ∑ θ ∈ projSet F N η b, hammingNorm (codeword F n N η (θ * a)) := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  have hli : LinearIndependent F (fun j : Fin b ↦ (η ^ N) ^ (j : ℕ)) :=
    linearIndependent_pow_N hnN hgcd hη hbr
  have hpow : (η ^ N) ^ n = 1 := (isPrimitiveRoot_pow_N hn_pos hnN hη).pow_eq_one
  let V : Submodule F E := Submodule.span F (Set.range fun j : Fin b ↦ (η ^ N) ^ (j : ℕ))
  have _ : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range _)
  have _ : Finite V := Module.finite_of_finite F
  let _ := Fintype.ofFinite V
  have hV_dim : Module.finrank F V = b := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hV_card : Fintype.card V = Fintype.card F ^ b := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := V), hV_dim]
  -- Left evaluation of `∑ i : Fin n, ∑ u : V, ψ_E(a * (η^N)^i * u)`
  have hlhs :
      (∑ i : Fin n, ∑ u : V, FiniteField.traceAddChar p E (a * (η ^ N) ^ (i : ℕ) * (u : E))) =
        (Fintype.card F : ℂ) ^ b *
          ((n : ℂ) - (TauCeti.bSymbolWeight b (codeword F n N η a) : ℂ)) := by
    have hterm : ∀ i : Fin n,
        (∑ u : V, FiniteField.traceAddChar p E (a * (η ^ N) ^ (i : ℕ) * (u : E))) =
          if TauCeti.bSymbolRead b n (codeword F n N η a) i = 0 then
            (Fintype.card F : ℂ) ^ b
          else 0 := by
      intro i
      by_cases hread : TauCeti.bSymbolRead b n (codeword F n N η a) i = 0
      · have hall := (bSymbolRead_codeword_eq_zero_iff hn_pos hpow a i).mp hread
        rw [sum_subspace_traceAddChar_eq_card V _ hall, ite_eq_left hread, hV_card, Nat.cast_pow]
      · have hall : ¬ ∀ u ∈ V, Algebra.trace F E (a * (η ^ N) ^ (i : ℕ) * u) = 0 :=
          fun h ↦ hread ((bSymbolRead_codeword_eq_zero_iff hn_pos hpow a i).mpr h)
        rw [sum_subspace_traceAddChar_eq_zero V _ hall, ite_eq_right hread]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ TauCeti.bSymbolRead b n (codeword F n N η a) i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hle : (Finset.univ.filter fun i : Fin n ↦
        TauCeti.bSymbolRead b n (codeword F n N η a) i = 0).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hzero_card :
        (Finset.univ.filter fun i : Fin n ↦
            TauCeti.bSymbolRead b n (codeword F n N η a) i = 0).card =
          n - TauCeti.bSymbolWeight b (codeword F n N η a) := by
      rw [TauCeti.bSymbolWeight_def, hammingNorm]
      simp only [ne_eq]
      exact Nat.eq_sub_of_add_eq hpart
    have hw_le : TauCeti.bSymbolWeight b (codeword F n N η a) ≤ n :=
      TauCeti.bSymbolWeight_le b (codeword F n N η a)
    rw [hzero_card, Nat.cast_sub hw_le, mul_comm]
  -- Inner sum for each `θ ∈ projSet`
  have hθ_sum : ∀ θ : E,
      (n : ℂ) + ∑ i : Fin n, ∑ y : Fˣ,
          FiniteField.traceAddChar p F ((y : F) * Algebra.trace F E (θ * (a * (η ^ N) ^ (i : ℕ)))) =
        (Fintype.card F : ℂ) * ((n : ℂ) - (hammingNorm (codeword F n N η (θ * a)) : ℂ)) := by
    intro θ
    have hsplit : ∀ i : Fin n,
        1 + (∑ y : Fˣ, FiniteField.traceAddChar p F
            ((y : F) * Algebra.trace F E (θ * (a * (η ^ N) ^ (i : ℕ))))) =
          if Algebra.trace F E (θ * a * (η ^ N) ^ (i : ℕ)) = 0 then
            (Fintype.card F : ℂ)
          else 0 := by
      intro i
      have hy0 := Finset.add_sum_erase (Finset.univ : Finset F)
        (fun y : F ↦
          FiniteField.traceAddChar p F (y * Algebra.trace F E (θ * a * (η ^ N) ^ (i : ℕ))))
        (Finset.mem_univ (0 : F))
      rw [zero_mul, AddChar.map_zero_eq_one] at hy0
      have herase :
          (∑ y ∈ (Finset.univ : Finset F).erase 0,
            FiniteField.traceAddChar p F (y * Algebra.trace F E (θ * a * (η ^ N) ^ (i : ℕ)))) =
          ∑ y : Fˣ, FiniteField.traceAddChar p F
            ((y : F) * Algebra.trace F E (θ * (a * (η ^ N) ^ (i : ℕ)))) := by
        refine Finset.sum_bij (fun y hy ↦ Units.mk0 y (Finset.mem_erase.mp hy).1)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
          (fun u _ ↦ ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
          (fun x _ ↦ by simp [mul_assoc])
      rw [← herase, hy0]
      have horth :=
        FiniteField.sum_traceAddChar_mul p (Algebra.trace F E (θ * a * (η ^ N) ^ (i : ℕ)))
      simpa [mul_comm] using horth
    calc
      (n : ℂ) + ∑ i : Fin n, ∑ y : Fˣ,
          FiniteField.traceAddChar p F ((y : F) * Algebra.trace F E (θ * (a * (η ^ N) ^ (i : ℕ))))
          = ∑ i : Fin n, (1 + ∑ y : Fˣ, FiniteField.traceAddChar p F
              ((y : F) * Algebra.trace F E (θ * (a * (η ^ N) ^ (i : ℕ))))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
      _ = ∑ i : Fin n,
            (if Algebra.trace F E (θ * a * (η ^ N) ^ (i : ℕ)) = 0 then
              (Fintype.card F : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ hsplit i
      _ = ((Finset.univ.filter fun i : Fin n ↦
            Algebra.trace F E (θ * a * (η ^ N) ^ (i : ℕ)) = 0).card : ℂ) *
              (Fintype.card F : ℂ) := by
            rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
      _ = (Fintype.card F : ℂ) * ((n : ℂ) - (hammingNorm (codeword F n N η (θ * a)) : ℂ)) := by
            have hpart := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin n)))
              (p := fun i : Fin n ↦ Algebra.trace F E (θ * a * (η ^ N) ^ (i : ℕ)) = 0)
            rw [Finset.card_univ, Fintype.card_fin] at hpart
            have hzero_c :
                (Finset.univ.filter fun i : Fin n ↦
                    Algebra.trace F E (θ * a * (η ^ N) ^ (i : ℕ)) = 0).card =
                  n - hammingNorm (codeword F n N η (θ * a)) := by
              rw [hammingNorm]
              simp only [codeword_apply, ne_eq]
              exact Nat.eq_sub_of_add_eq hpart
            have hw_le : hammingNorm (codeword F n N η (θ * a)) ≤ n :=
              hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin n)
            rw [hzero_c, Nat.cast_sub hw_le, mul_comm]
  -- Right evaluation via projective decomposition
  have hrhs :
      (∑ i : Fin n, ∑ u : V, FiniteField.traceAddChar p E (a * (η ^ N) ^ (i : ℕ) * (u : E))) =
        (Fintype.card F : ℂ) ^ b * (n : ℂ) -
          (Fintype.card F : ℂ) * ∑ θ ∈ projSet F N η b,
            (hammingNorm (codeword F n N η (θ * a)) : ℂ) := by
    have hdecomp :
        (∑ i : Fin n, ∑ u : V, FiniteField.traceAddChar p E (a * (η ^ N) ^ (i : ℕ) * (u : E))) =
          (n : ℂ) + ∑ θ ∈ projSet F N η b, ∑ i : Fin n, ∑ y : Fˣ,
            FiniteField.traceAddChar p F
              ((y : F) * Algebra.trace F E (θ * (a * (η ^ N) ^ (i : ℕ)))) := by
      have h1 :
          (∑ i : Fin n, ∑ u : V, FiniteField.traceAddChar p E (a * (η ^ N) ^ (i : ℕ) * (u : E))) =
            ∑ i : Fin n, (1 + ∑ θ ∈ projSet F N η b, ∑ y : Fˣ,
              FiniteField.traceAddChar p F
                ((y : F) * Algebra.trace F E (θ * (a * (η ^ N) ^ (i : ℕ))))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact sum_subspace_eq_one_add_projSet hli V rfl (a * (η ^ N) ^ (i : ℕ))
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_comm]
    rw [hdecomp]
    have hP_card : (((Fintype.card F - 1) * (projSet F N η b).card : ℕ) : ℂ) =
        ((Fintype.card F ^ b - 1 : ℕ) : ℂ) := congrArg Nat.cast (card_projSet hli).1
    have hq_ge : 1 ≤ Fintype.card F := Fintype.one_lt_card.le
    have hqb_ge : 1 ≤ Fintype.card F ^ b := Nat.one_le_pow b _ hq_ge
    push_cast [Nat.cast_sub hq_ge, Nat.cast_sub hqb_ge] at hP_card
    have hrew :
        (∑ θ ∈ projSet F N η b, ∑ i : Fin n, ∑ y : Fˣ,
            FiniteField.traceAddChar p F
              ((y : F) * Algebra.trace F E (θ * (a * (η ^ N) ^ (i : ℕ))))) =
          ∑ θ ∈ projSet F N η b,
            ((Fintype.card F : ℂ) * ((n : ℂ) - (hammingNorm (codeword F n N η (θ * a)) : ℂ)) -
              (n : ℂ)) := by
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [← hθ_sum θ]
      ring
    rw [hrew]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    linear_combination (n : ℂ) * hP_card
  have heq_c :
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) ^ (b - 1) *
          (TauCeti.bSymbolWeight b (codeword F n N η a) : ℂ)) =
        (Fintype.card F : ℂ) *
          ∑ θ ∈ projSet F N η b, (hammingNorm (codeword F n N η (θ * a)) : ℂ) := by
    have hpow_b : (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (b - 1) =
        (Fintype.card F : ℂ) ^ b := by
      rw [← pow_succ', Nat.sub_add_cancel hb1]
    have hdiff := hlhs.symm.trans hrhs
    calc
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) ^ (b - 1) *
          (TauCeti.bSymbolWeight b (codeword F n N η a) : ℂ))
          = (Fintype.card F : ℂ) ^ b *
              (TauCeti.bSymbolWeight b (codeword F n N η a) : ℂ) := by
            rw [← mul_assoc, hpow_b]
      _ = (Fintype.card F : ℂ) ^ b * (n : ℂ) -
            ((Fintype.card F : ℂ) ^ b *
              ((n : ℂ) - (TauCeti.bSymbolWeight b (codeword F n N η a) : ℂ))) := by ring
      _ = (Fintype.card F : ℂ) ^ b * (n : ℂ) -
            ((Fintype.card F : ℂ) ^ b * (n : ℂ) -
              (Fintype.card F : ℂ) * ∑ θ ∈ projSet F N η b,
                (hammingNorm (codeword F n N η (θ * a)) : ℂ)) := by rw [hdiff]
      _ = (Fintype.card F : ℂ) *
            ∑ θ ∈ projSet F N η b, (hammingNorm (codeword F n N η (θ * a)) : ℂ) := by ring
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcancel := mul_left_cancel₀ hq_ne heq_c
  apply Nat.cast_injective (R := ℂ)
  push_cast
  exact hcancel

/-- **Section 4 Eq. (19)**: for `1 ≤ b ≤ Module.finrank F E`,
`Fintype.card F ^ (b - 1) * TauCeti.bSymbolWeight b (extCodeword F N η a) =
  ∑ θ ∈ projSet F N η b, hammingNorm (extCodeword F N η (θ * a))`. -/
theorem pow_card_sub_one_mul_bSymbolWeight_extCodeword {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] {n N b : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) (hb1 : 1 ≤ b) (hbr : b ≤ Module.finrank F E)
    (a : E) :
    Fintype.card F ^ (b - 1) * TauCeti.bSymbolWeight b (extCodeword F N η a) =
      ∑ θ ∈ projSet F N η b, hammingNorm (extCodeword F N η (θ * a)) := by
  have hη_pow : η ^ (Fintype.card E - 1) = 1 := hη.pow_eq_one
  rw [← mul_bSymbolWeight_codeword hn_pos hnN hη_pow b a]
  simp_rw [← mul_hammingNorm_codeword hn_pos hnN hη_pow]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Fintype.card F ^ (b - 1)) N, mul_assoc,
    pow_card_sub_one_mul_bSymbolWeight_codeword hn_pos hnN hgcd hη hb1 hbr a]

end ProjectiveWeightIdentity

/-! ### 2. Exact $b$-Symbol Weight for $2 \le b < r$ (Theorem 3.1) -/

section SmallBSymbolWeight

private lemma isSquare_mul_iff_of_ne_zero {E : Type*} [Field E] {a : E} (ha : a ≠ 0)
    (hsq : IsSquare a) (θ : E) :
    IsSquare (θ * a) ↔ IsSquare θ := by
  obtain ⟨s, rfl⟩ := hsq
  have hs0 : s ≠ 0 := fun h0 ↦ ha (by simp [h0])
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t * s⁻¹, ?_⟩
    calc
      θ = (θ * (s * s)) * (s * s)⁻¹ := by rw [mul_inv_cancel_right₀ (mul_ne_zero hs0 hs0)]
      _ = (t * t) * (s * s)⁻¹ := by rw [ht]
      _ = (t * s⁻¹) * (t * s⁻¹) := by rw [mul_inv]; ring
  · rintro ⟨t, rfl⟩
    exact ⟨t * s, by ring⟩

private lemma isSquare_mul_iff_not_of_not_isSquare {E : Type*} [Field E] [Finite E]
    {a : E} (hnsq : ¬ IsSquare a) {θ : E} (hθ : θ ≠ 0) :
    IsSquare (θ * a) ↔ ¬ IsSquare θ := by
  classical
  let _ := Fintype.ofFinite E
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hnsq IsSquare.zero
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hθ ha0),
    ← quadraticChar_neg_one_iff_not_isSquare, map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]
  constructor <;> intro h <;> linear_combination -h

private lemma pos_of_mul_eq_card_sub_one {E : Type*} [Field E] [Fintype E] {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1) :
    0 < n ∧ 0 < N := by
  have hgt : 1 < Fintype.card E := Fintype.one_lt_card
  have hn_pos : 0 < n := by
    by_contra! h0
    interval_cases n
    omega
  have hN_pos : 0 < N := by
    by_contra! h0
    interval_cases N
    omega
  exact ⟨hn_pos, hN_pos⟩

private lemma bSymbolWeight_codeword_eq_linear_mu {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] {r n N b : ℕ} (hfin : Module.finrank F E = r)
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) (hb1 : 1 ≤ b) (hbr : b ≤ r) (a : E)
    (w_same w_diff : ℚ)
    (hS : ∀ θ ∈ projSet F N η b, IsSquare θ →
      (hammingNorm (extCodeword F N η (θ * a)) : ℚ) = w_same)
    (hNS : ∀ θ ∈ projSet F N η b, ¬ IsSquare θ →
      (hammingNorm (extCodeword F N η (θ * a)) : ℚ) = w_diff) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      (((Fintype.card F : ℚ) ^ b - 1) /
          ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) * w_diff +
        ((mu F N η b : ℚ) / ((N : ℚ) * (Fintype.card F : ℚ) ^ (b - 1))) * (w_same - w_diff) := by
  classical
  obtain ⟨hn_pos, hN_pos⟩ := pos_of_mul_eq_card_sub_one hnN
  have hli : LinearIndependent F (fun j : Fin b ↦ (η ^ N) ^ (j : ℕ)) :=
    linearIndependent_pow_N hnN hgcd hη (hfin ▸ hbr)
  have hη_pow : η ^ (Fintype.card E - 1) = 1 := hη.pow_eq_one
  have hsum_nat := pow_card_sub_one_mul_bSymbolWeight_codeword hn_pos hnN hgcd hη hb1
    (hfin ▸ hbr) a
  have hsum_ext :
      (Fintype.card F ^ (b - 1) * N : ℚ) * (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
        ∑ θ ∈ projSet F N η b, (hammingNorm (extCodeword F N η (θ * a)) : ℚ) := by
    have h1 : N * (Fintype.card F ^ (b - 1) * TauCeti.bSymbolWeight b (codeword F n N η a)) =
        ∑ θ ∈ projSet F N η b, hammingNorm (extCodeword F N η (θ * a)) := by
      rw [hsum_nat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ ↦ mul_hammingNorm_codeword hn_pos hnN hη_pow (θ * a)
    have hcast := congrArg (Nat.cast : ℕ → ℚ) h1
    push_cast at hcast
    linear_combination hcast
  let S := (projSet F N η b).filter fun θ : E ↦ IsSquare θ
  let NS := (projSet F N η b).filter fun θ : E ↦ ¬ IsSquare θ
  have hpart_sum :
      (∑ θ ∈ projSet F N η b, (hammingNorm (extCodeword F N η (θ * a)) : ℚ)) =
        (∑ θ ∈ S, (hammingNorm (extCodeword F N η (θ * a)) : ℚ)) +
          ∑ θ ∈ NS, (hammingNorm (extCodeword F N η (θ * a)) : ℚ) :=
    (Finset.sum_filter_add_sum_filter_not (projSet F N η b) (fun θ : E ↦ IsSquare θ) _).symm
  have hS_card : (S.card : ℚ) = (mu F N η b : ℚ) := by rw [mu_eq_card_filter]
  have hP_card : (((Fintype.card F - 1) * (projSet F N η b).card : ℕ) : ℚ) =
      ((Fintype.card F ^ b - 1 : ℕ) : ℚ) := congrArg Nat.cast (card_projSet hli).1
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hqb_ge : 1 ≤ Fintype.card F ^ b := Nat.one_le_pow b _ hq_gt.le
  push_cast [Nat.cast_sub hq_gt.le, Nat.cast_sub hqb_ge] at hP_card
  have hNS_card : (NS.card : ℚ) = ((projSet F N η b).card : ℚ) - (mu F N η b : ℚ) := by
    have hc := Finset.card_filter_add_card_filter_not (s := projSet F N η b)
      (p := fun θ : E ↦ IsSquare θ)
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hc
    push_cast at hcast
    rw [hS_card] at hcast
    linear_combination hcast
  have hS_val : (∑ θ ∈ S, (hammingNorm (extCodeword F N η (θ * a)) : ℚ)) =
      (mu F N η b : ℚ) * w_same := by
    have hcongr : (∑ θ ∈ S, (hammingNorm (extCodeword F N η (θ * a)) : ℚ)) = ∑ _θ ∈ S, w_same := by
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      exact hS θ (Finset.mem_filter.mp hθ).1 (Finset.mem_filter.mp hθ).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hS_card]
  have hNS_val : (∑ θ ∈ NS, (hammingNorm (extCodeword F N η (θ * a)) : ℚ)) =
      (((projSet F N η b).card : ℚ) - (mu F N η b : ℚ)) * w_diff := by
    have hcongr :
        (∑ θ ∈ NS, (hammingNorm (extCodeword F N η (θ * a)) : ℚ)) = ∑ _θ ∈ NS, w_diff := by
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      exact hNS θ (Finset.mem_filter.mp hθ).1 (Finset.mem_filter.mp hθ).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hNS_card]
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq1_ne : (Fintype.card F : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (Fintype.card F : ℚ) := Nat.one_lt_cast.mpr hq_gt
    linarith
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hP_div : ((projSet F N η b).card : ℚ) =
      ((Fintype.card F : ℚ) ^ b - 1) / ((Fintype.card F : ℚ) - 1) := by
    rw [← hP_card, mul_div_cancel_left₀ _ hq1_ne]
  rw [hpart_sum, hS_val, hNS_val, hP_div] at hsum_ext
  have hmul_eq :
      ((Fintype.card F : ℚ) ^ (b - 1) * (N : ℚ)) *
          (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
        ((Fintype.card F : ℚ) ^ (b - 1) * (N : ℚ)) *
          ((((Fintype.card F : ℚ) ^ b - 1) /
              ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
            w_diff +
            ((mu F N η b : ℚ) / ((N : ℚ) * (Fintype.card F : ℚ) ^ (b - 1))) *
              (w_same - w_diff)) := by
    rw [hsum_ext]
    field_simp [hq_ne, hq1_ne, hN_ne]
    ring
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hq_ne) hN_ne) hmul_eq

private lemma bSymbolWeight_codeword_of_sign_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] {r n N b : ℕ} (hfin : Module.finrank F E = r)
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) (hb1 : 1 ≤ b) (hbr : b ≤ r) {a : E}
    (ha : a ≠ 0) (hsq : IsSquare a) (s : ℚ)
    (hsq_eval : ∀ x : E, x ≠ 0 → IsSquare x →
      (hammingNorm (extCodeword F N η x) : ℚ) =
        (Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) - s * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ))
    (hnsq_eval : ∀ x : E, ¬ IsSquare x →
      (hammingNorm (extCodeword F N η x) : ℚ) =
        (Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) + s * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      (((Fintype.card F : ℚ) ^ b - 1) /
          ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
        ((Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) + s * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) +
        (2 * (mu F N η b : ℚ) * s * ((Fintype.card F : ℚ) - 1) *
          (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  obtain ⟨_, hN_pos⟩ := pos_of_mul_eq_card_sub_one hnN
  have hli : LinearIndependent F (fun j : Fin b ↦ (η ^ N) ^ (j : ℕ)) :=
    linearIndependent_pow_N hnN hgcd hη (hfin ▸ hbr)
  rw [bSymbolWeight_codeword_eq_linear_mu hfin hnN hgcd hη hb1 hbr a _ _
    (fun θ hθ hθ_sq ↦ hsq_eval (θ * a)
      (mul_ne_zero (fun h0 ↦ zero_notMem_projSet hli (h0 ▸ hθ)) ha)
      ((isSquare_mul_iff_of_ne_zero ha hsq θ).mpr hθ_sq))
    (fun θ _ hθ_nsq ↦ hnsq_eval (θ * a)
      (fun hsq' ↦ hθ_nsq ((isSquare_mul_iff_of_ne_zero ha hsq θ).mp hsq')))]
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hqb_eq :
      (Fintype.card F : ℚ) ^ (b - 1) * (Fintype.card F : ℚ) = (Fintype.card F : ℚ) ^ b := by
    rw [← pow_succ, Nat.sub_add_cancel hb1]
  congr 1
  rw [← hqb_eq]
  field_simp [hq_ne, hN_ne]
  ring

private lemma bSymbolWeight_codeword_of_sign_not_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] {r n N b : ℕ} (hfin : Module.finrank F E = r)
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) (hb1 : 1 ≤ b) (hbr : b ≤ r) {a : E}
    (hnsq : ¬ IsSquare a) (s : ℚ)
    (hsq_eval : ∀ x : E, x ≠ 0 → IsSquare x →
      (hammingNorm (extCodeword F N η x) : ℚ) =
        (Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) - s * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ))
    (hnsq_eval : ∀ x : E, ¬ IsSquare x →
      (hammingNorm (extCodeword F N η x) : ℚ) =
        (Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) + s * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      (((Fintype.card F : ℚ) ^ b - 1) /
          ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
        ((Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) - s * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) -
        (2 * (mu F N η b : ℚ) * s * ((Fintype.card F : ℚ) - 1) *
          (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  obtain ⟨_, hN_pos⟩ := pos_of_mul_eq_card_sub_one hnN
  have ha : a ≠ 0 := by
    rintro rfl
    exact hnsq IsSquare.zero
  have hli : LinearIndependent F (fun j : Fin b ↦ (η ^ N) ^ (j : ℕ)) :=
    linearIndependent_pow_N hnN hgcd hη (hfin ▸ hbr)
  rw [bSymbolWeight_codeword_eq_linear_mu hfin hnN hgcd hη hb1 hbr a _ _
    (fun θ hθ hθ_sq ↦ hnsq_eval (θ * a) (fun hsq' ↦
      (isSquare_mul_iff_not_of_not_isSquare hnsq
        (fun h0 ↦ zero_notMem_projSet hli (h0 ▸ hθ))).mp hsq' hθ_sq))
    (fun θ hθ hθ_nsq ↦
      have hθ0 : θ ≠ 0 := fun h0 ↦ zero_notMem_projSet hli (h0 ▸ hθ)
      hsq_eval (θ * a) (mul_ne_zero hθ0 ha)
        ((isSquare_mul_iff_not_of_not_isSquare hnsq hθ0).mpr hθ_nsq))]
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hqb_eq :
      (Fintype.card F : ℚ) ^ (b - 1) * (Fintype.card F : ℚ) = (Fintype.card F : ℚ) ^ b := by
    rw [← pow_succ, Nat.sub_add_cancel hb1]
  rw [← hqb_eq]
  have hq1_ne : (Fintype.card F : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (Fintype.card F : ℚ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
    linarith
  field_simp [hq_ne, hq1_ne, hN_ne]
  ring

private lemma hammingNorm_extCodeword_eq_card_filter {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] (N : ℕ) (η a : E) :
    hammingNorm (extCodeword F N η a) =
      (Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
        Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card := by
  rw [hammingNorm]
  simp only [extCodeword_apply]

private lemma hammingNorm_extCodeword_eq_of_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {x : E} (hx : x ≠ 0) (hsq : IsSquare x) :
    (hammingNorm (extCodeword F N η x) : ℚ) =
      (Fintype.card E : ℚ) -
        ((Fintype.card E : ℚ) - (if p % 4 = 1 then 1 else (-1 : ℚ) ^ (e * r / 2)) *
          ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ) := by
  rw [hammingNorm_extCodeword_eq_card_filter,
    card_trace_mul_pow_N_ne_zero_of_isSquare hp_odd hcardF hfin hr_even hr_pos hnN hgcd hη hx hsq]
  split_ifs <;> ring

private lemma hammingNorm_extCodeword_eq_of_not_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {x : E} (hnsq : ¬ IsSquare x) :
    (hammingNorm (extCodeword F N η x) : ℚ) =
      (Fintype.card E : ℚ) -
        ((Fintype.card E : ℚ) + (if p % 4 = 1 then 1 else (-1 : ℚ) ^ (e * r / 2)) *
          ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ) := by
  rw [hammingNorm_extCodeword_eq_card_filter,
    card_trace_mul_pow_N_ne_zero_of_not_isSquare hp_odd hcardF hfin hr_even hr_pos hnN hgcd
      hη hnsq]
  split_ifs <;> ring

/-- **Theorem 3.1 (Case 1)**: for `2 ≤ b < r`, `p % 4 = 1`, and nonzero square `a : E`,
explicit formula for `TauCeti.bSymbolWeight b (codeword F n N η a)`. -/
theorem bSymbolWeight_codeword_of_isSquare_of_mod_four_eq_one {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] (hp_mod : p % 4 = 1) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) {a : E}
    (ha : a ≠ 0) (hsq : IsSquare a) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      (((Fintype.card F : ℚ) ^ b - 1) /
          ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
        ((Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) + ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) +
        (2 * (mu F N η b : ℚ) * ((Fintype.card F : ℚ) - 1) *
          (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  have h1 := bSymbolWeight_codeword_of_sign_isSquare hfin hnN hgcd hη (by omega) hbr.le ha hsq 1
    (fun x hx hsq_x ↦ by
      rw [hammingNorm_extCodeword_eq_of_isSquare (by omega) hcardF hfin hr_even (by omega) hnN
        hgcd hη hx hsq_x, ite_eq_left hp_mod])
    (fun x hnsq_x ↦ by
      rw [hammingNorm_extCodeword_eq_of_not_isSquare (by omega) hcardF hfin hr_even (by omega) hnN
        hgcd hη hnsq_x, ite_eq_left hp_mod])
  simpa only [one_mul, mul_one] using h1

/-- **Theorem 3.1 (Case 2)**: for `2 ≤ b < r`, `p % 4 = 1`, and non-square `a : E`,
explicit formula for `TauCeti.bSymbolWeight b (codeword F n N η a)`. -/
theorem bSymbolWeight_codeword_of_not_isSquare_of_mod_four_eq_one {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ}
    [Fact p.Prime] [CharP F p] [CharP E p] (hp_mod : p % 4 = 1) {e r : ℕ}
    (hcardF : Fintype.card F = p ^ e) (hfin : Module.finrank F E = r) (hr_even : Even r)
    (hr_ge : 2 ≤ r) {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) {a : E}
    (hnsq : ¬ IsSquare a) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      (((Fintype.card F : ℚ) ^ b - 1) /
          ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
        ((Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) - ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) -
        (2 * (mu F N η b : ℚ) * ((Fintype.card F : ℚ) - 1) *
          (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  have h1 := bSymbolWeight_codeword_of_sign_not_isSquare hfin hnN hgcd hη (by omega) hbr.le hnsq 1
    (fun x hx hsq_x ↦ by
      rw [hammingNorm_extCodeword_eq_of_isSquare (by omega) hcardF hfin hr_even (by omega) hnN
        hgcd hη hx hsq_x, ite_eq_left hp_mod])
    (fun x hnsq_x ↦ by
      rw [hammingNorm_extCodeword_eq_of_not_isSquare (by omega) hcardF hfin hr_even (by omega) hnN
        hgcd hη hnsq_x, ite_eq_left hp_mod])
  simpa only [one_mul, mul_one] using h1

/-- **Theorem 3.1 (Case 3)**: for `2 ≤ b < r`, `p % 4 = 3`, and nonzero square `a : E`,
explicit formula for `TauCeti.bSymbolWeight b (codeword F n N η a)`. -/
theorem bSymbolWeight_codeword_of_isSquare_of_mod_four_eq_three {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] (hp_mod : p % 4 = 3) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) {a : E}
    (ha : a ≠ 0) (hsq : IsSquare a) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      (((Fintype.card F : ℚ) ^ b - 1) /
          ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
        ((Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) + (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) +
        (2 * (mu F N η b : ℚ) * (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
          (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  have hp_ne1 : p % 4 ≠ 1 := by omega
  have h1 := bSymbolWeight_codeword_of_sign_isSquare hfin hnN hgcd hη (by omega) hbr.le ha hsq
    ((-1 : ℚ) ^ (e * r / 2))
    (fun x hx hsq_x ↦ by
      rw [hammingNorm_extCodeword_eq_of_isSquare (by omega) hcardF hfin hr_even (by omega) hnN
        hgcd hη hx hsq_x, ite_eq_right hp_ne1])
    (fun x hnsq_x ↦ by
      rw [hammingNorm_extCodeword_eq_of_not_isSquare (by omega) hcardF hfin hr_even (by omega) hnN
        hgcd hη hnsq_x, ite_eq_right hp_ne1])
  simpa only [mul_assoc] using h1

/-- **Theorem 3.1 (Case 4)**: for `2 ≤ b < r`, `p % 4 = 3`, and non-square `a : E`,
explicit formula for `TauCeti.bSymbolWeight b (codeword F n N η a)`. -/
theorem bSymbolWeight_codeword_of_not_isSquare_of_mod_four_eq_three {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ}
    [Fact p.Prime] [CharP F p] [CharP E p] (hp_mod : p % 4 = 3) {e r : ℕ}
    (hcardF : Fintype.card F = p ^ e) (hfin : Module.finrank F E = r) (hr_even : Even r)
    (hr_ge : 2 ≤ r) {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) {a : E}
    (hnsq : ¬ IsSquare a) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      (((Fintype.card F : ℚ) ^ b - 1) /
          ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
        ((Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) - (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) -
        (2 * (mu F N η b : ℚ) * (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
          (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  have hp_ne1 : p % 4 ≠ 1 := by omega
  have h1 := bSymbolWeight_codeword_of_sign_not_isSquare hfin hnN hgcd hη (by omega) hbr.le hnsq
    ((-1 : ℚ) ^ (e * r / 2))
    (fun x hx hsq_x ↦ by
      rw [hammingNorm_extCodeword_eq_of_isSquare (by omega) hcardF hfin hr_even (by omega) hnN
        hgcd hη hx hsq_x, ite_eq_right hp_ne1])
    (fun x hnsq_x ↦ by
      rw [hammingNorm_extCodeword_eq_of_not_isSquare (by omega) hcardF hfin hr_even (by omega) hnN
        hgcd hη hnsq_x, ite_eq_right hp_ne1])
  simpa only [mul_assoc] using h1

private lemma odd_prime_mod_four {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hp_prime : Nat.Prime p := Fact.out
  obtain ⟨m, rfl⟩ := hp_prime.odd_of_ne_two hp_odd
  omega

/-- **Theorem 3.1 (combined square branch)**: for `2 ≤ b < r` and nonzero square `a : E`,
combined piecewise formula for `TauCeti.bSymbolWeight b (codeword F n N η a)`. -/
theorem bSymbolWeight_codeword_of_isSquare {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) {a : E}
    (ha : a ≠ 0) (hsq : IsSquare a) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      if p % 4 = 1 then
        (((Fintype.card F : ℚ) ^ b - 1) /
            ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
          ((Fintype.card E : ℚ) -
            ((Fintype.card E : ℚ) + ((Fintype.card F : ℚ) - 1) *
              (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) +
          (2 * (mu F N η b : ℚ) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b)
      else
        (((Fintype.card F : ℚ) ^ b - 1) /
            ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
          ((Fintype.card E : ℚ) -
            ((Fintype.card E : ℚ) + (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
              (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) +
          (2 * (mu F N η b : ℚ) * (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  rcases odd_prime_mod_four hp_odd with h1 | h3
  · rw [ite_eq_left h1]
    exact bSymbolWeight_codeword_of_isSquare_of_mod_four_eq_one h1 hcardF hfin hr_even hr_ge hnN
      hgcd hη hb2 hbr ha hsq
  · rw [ite_eq_right (by omega)]
    exact bSymbolWeight_codeword_of_isSquare_of_mod_four_eq_three h3 hcardF hfin hr_even hr_ge
      hnN hgcd hη hb2 hbr ha hsq

/-- **Theorem 3.1 (combined non-square branch)**: for `2 ≤ b < r` and non-square `a : E`,
combined piecewise formula for `TauCeti.bSymbolWeight b (codeword F n N η a)`. -/
theorem bSymbolWeight_codeword_of_not_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP F p] [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_ge : 2 ≤ r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb2 : 2 ≤ b) (hbr : b < r) {a : E}
    (hnsq : ¬ IsSquare a) :
    (TauCeti.bSymbolWeight b (codeword F n N η a) : ℚ) =
      if p % 4 = 1 then
        (((Fintype.card F : ℚ) ^ b - 1) /
            ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
          ((Fintype.card E : ℚ) -
            ((Fintype.card E : ℚ) - ((Fintype.card F : ℚ) - 1) *
              (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) -
          (2 * (mu F N η b : ℚ) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b)
      else
        (((Fintype.card F : ℚ) ^ b - 1) /
            ((N : ℚ) * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (b - 1))) *
          ((Fintype.card E : ℚ) -
            ((Fintype.card E : ℚ) - (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
              (Fintype.card F : ℚ) ^ (r / 2)) / (Fintype.card F : ℚ)) -
          (2 * (mu F N η b : ℚ) * (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
            (Fintype.card F : ℚ) ^ (r / 2)) / ((N : ℚ) * (Fintype.card F : ℚ) ^ b) := by
  rcases odd_prime_mod_four hp_odd with h1 | h3
  · rw [ite_eq_left h1]
    exact bSymbolWeight_codeword_of_not_isSquare_of_mod_four_eq_one h1 hcardF hfin hr_even hr_ge
      hnN hgcd hη hb2 hbr hnsq
  · rw [ite_eq_right (by omega)]
    exact bSymbolWeight_codeword_of_not_isSquare_of_mod_four_eq_three h3 hcardF hfin hr_even
      hr_ge hnN hgcd hη hb2 hbr hnsq

end SmallBSymbolWeight

/-! ### 3. Exact $b$-Symbol Weight for $r \le b$ (Theorem 3.2) -/

section LargeBSymbolWeight

/-- **Theorem 3.2**: for `Module.finrank F E ≤ b` (in particular `r ≤ b < n`) and any nonzero
`a : E`, the $b$-symbol Hamming weight of `codeword F n N η a` is `n`. -/
theorem bSymbolWeight_codeword_of_finrank_le {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hbr : Module.finrank F E ≤ b)
    {a : E} (ha : a ≠ 0) :
    TauCeti.bSymbolWeight b (codeword F n N η a) = n := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  obtain ⟨hn_pos, _⟩ := pos_of_mul_eq_card_sub_one hnN
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (η ^ N) ^ n = 1 := (isPrimitiveRoot_pow_N hn_pos hnN hη).pow_eq_one
  set r := Module.finrank F E
  have hli : LinearIndependent F (fun j : Fin r ↦ (η ^ N) ^ (j : ℕ)) :=
    linearIndependent_pow_N hnN hgcd hη le_rfl
  have hspan_top : Submodule.span F (Set.range fun j : Fin r ↦ (η ^ N) ^ (j : ℕ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hη_ne : η ≠ 0 := hη.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have hread_ne : ∀ i : Fin n, TauCeti.bSymbolRead b n (codeword F n N η a) i ≠ 0 := by
    intro i h0
    have htr_pow :
        ∀ j : Fin r, Algebra.trace F E ((a * (η ^ N) ^ (i : ℕ)) * (η ^ N) ^ (j : ℕ)) = 0 := by
      intro j
      have hj := congrFun h0 ⟨j.1, lt_of_lt_of_le j.2 hbr⟩
      rw [TauCeti.bSymbolRead_apply_val, codeword_apply, Pi.zero_apply] at hj
      have hmod : (η ^ N) ^ ((i.1 + j.1) % n) = (η ^ N) ^ (i.1 + j.1) := by
        conv_rhs => rw [← Nat.div_add_mod (i.1 + j.1) n]
        rw [pow_add, pow_mul, hpow, one_pow, one_mul]
      rw [hmod, pow_add, ← mul_assoc] at hj
      exact hj
    have htr_all : ∀ x : E, Algebra.trace F E ((a * (η ^ N) ^ (i : ℕ)) * x) = 0 := by
      intro x
      have hx : x ∈ Submodule.span F (Set.range fun j : Fin r ↦ (η ^ N) ^ (j : ℕ)) := by
        rw [hspan_top]
        trivial
      refine Submodule.span_induction ?_ (by simp)
        (fun u₁ u₂ _ _ h1 h2 ↦ by rw [mul_add, map_add, h1, h2, add_zero])
        (fun c u₁ _ h1 ↦ by rw [Algebra.mul_smul_comm, LinearMap.map_smul, h1, smul_zero]) hx
      rintro _ ⟨j, rfl⟩
      exact htr_pow j
    obtain ⟨y, hy⟩ : ∃ y : E, Algebra.trace F E y ≠ 0 := by
      by_contra! h
      exact Algebra.trace_ne_zero F E (LinearMap.ext fun y ↦ by simpa using h y)
    have hne : a * (η ^ N) ^ (i : ℕ) ≠ 0 := mul_ne_zero ha (pow_ne_zero _ (pow_ne_zero _ hη_ne))
    have h0' := htr_all ((a * (η ^ N) ^ (i : ℕ))⁻¹ * y)
    rw [mul_inv_cancel_left₀ hne] at h0'
    exact hy h0'
  rw [TauCeti.bSymbolWeight_def, hammingNorm]
  have huniv :
      (Finset.univ.filter fun i : Fin n ↦
          TauCeti.bSymbolRead b n (codeword F n N η a) i ≠ 0) = Finset.univ := by
    ext i
    simp [hread_ne i]
  rw [huniv, Finset.card_univ, Fintype.card_fin]

end LargeBSymbolWeight

end Papers.arxiv_2110_00805
