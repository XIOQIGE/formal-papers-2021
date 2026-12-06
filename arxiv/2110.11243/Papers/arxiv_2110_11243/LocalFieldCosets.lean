module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, "Characterization of
   Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields
   of Prime Characteristics", arXiv:2110.11243, https://arxiv.org/abs/2110.11243. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Local Fields of Prime Characteristic and Coset Representatives

This module formalizes the coset-representative enumeration $u : \mathbb{N} \to K$ of
$\mathcal{O}_K$ in $K^+$ from Section 2.1 of M. Y. Bhat, *Characterization of Nonhomogeneous
Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields of Prime
Characteristics* (`arXiv:2110.11243`), over a nonarchimedean local field $K$ of prime
characteristic $p > 0$.

## Main declarations

* `Papers.«arxiv-2110.11243».IsResidueBasisLifts`,
  `Papers.«arxiv-2110.11243».exists_residue_basis_lifts`: existence via Teichmüller lifts of a
  multiplicatively closed $\mathbb{F}_p$-basis of residue-field lifts
  $\{\zeta_0, \dots, \zeta_{c-1}\} \subset \mathcal{O}_K$ with $\zeta_0 = 1$ and
  $q = |\kappa_K| = p^c$.
* `Papers.«arxiv-2110.11243».digitBlock`, `Papers.«arxiv-2110.11243».cosetRep`: base-$p$ digit
  blocks and the canonical enumeration $u : \mathbb{N} \to K$ of coset representatives of
  $\mathcal{O}_K$ in $K^+$.
* `Papers.«arxiv-2110.11243».cosetRep_mul_pow_add`,
  `Papers.«arxiv-2110.11243».cosetRep_eq_zero_iff`,
  `Papers.«arxiv-2110.11243».cosetRep_add_mem_range`,
  `Papers.«arxiv-2110.11243».range_cosetRep_vadd`,
  `Papers.«arxiv-2110.11243».existsUnique_cosetRep_sub_mem_integer`: algebraic and coset-partition
  properties of $u(n)$ in prime characteristic $p > 0$.

## Source correspondence

* `main.tex` (Section 2.1, lines 54–87):
  - Coset representatives $u(n)$ (lines 73–86): `IsResidueBasisLifts`,
    `exists_residue_basis_lifts`, `cosetRep`, `cosetRep_mul_pow_add`, `cosetRep_eq_zero_iff`,
    `range_cosetRep_vadd`, `existsUnique_cosetRep_sub_mem_integer`.

## Formalization notes

* Line 67 of `main.tex` writes $\mathfrak{B}^k = \{x \in K : |x| < q^{-k}\}$ (strict inequality),
  whereas $|\mathfrak{p}| = q^{-1}$ yields the non-strict inequality $|x| \le q^{-k}$
  (`TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le`).
-/

public section

open Filter Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2110_11243

section ResidueBasis

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] hp in
private lemma charP_integer : CharP 𝒪[K] p :=
  ⟨fun n ↦ by rw [← Subtype.coe_inj, Subring.coe_natCast, ZeroMemClass.coe_zero,
    CharP.cast_eq_zero_iff K p]⟩

private lemma charP_residueField : CharP 𝓀[K] p := by
  have : CharP 𝒪[K] p := charP_integer K p
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun hdiv ↦ ?_⟩⟩
  · by_contra hndiv
    have hcop : Nat.Coprime n p := ((hp.out.coprime_iff_not_dvd).mpr hndiv).symm
    have huv := Nat.gcd_eq_gcd_ab n p
    rw [hcop.gcd_eq_one, Nat.cast_one] at huv
    have h1 := congrArg (Int.cast : ℤ → 𝓀[K]) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, hn, zero_mul, zero_add]
      at h1
    rw [← map_natCast (IsLocalRing.residue 𝒪[K]) p, CharP.cast_eq_zero 𝒪[K] p, map_zero,
      zero_mul] at h1
    exact zero_ne_one h1.symm
  · obtain ⟨k, rfl⟩ := hdiv
    rw [Nat.cast_mul, ← map_natCast (IsLocalRing.residue 𝒪[K]) p,
      CharP.cast_eq_zero 𝒪[K] p, map_zero, zero_mul]

/-- Predicate expressing that $\{\zeta_0, \dots, \zeta_{c-1}\} \subset \mathcal{O}_K$ has
$|\kappa_K| = p^c$, $\zeta_0 = 1$, residues forming an $\mathbb{F}_p$-basis of $\kappa_K$, and
$\mathbb{F}_p$-span closed under multiplication in $\mathcal{O}_K$. -/
@[expose] def IsResidueBasisLifts {c : ℕ} (hc : 0 < c) (ζ : Fin c → K) : Prop :=
  Nat.card 𝓀[K] = p ^ c ∧
  ∃ (hζ_int : ∀ i, ζ i ∈ 𝒪[K]),
    ζ ⟨0, hc⟩ = 1 ∧
    (∀ (a : Fin c → ZMod p),
      (∑ i : Fin c, (a i).val • IsLocalRing.residue 𝒪[K] ⟨ζ i, hζ_int i⟩) = 0 → a = 0) ∧
    (∀ i j : Fin c, ∃ a : Fin c → ZMod p, ζ i * ζ j = ∑ k : Fin c, (a k).val • ζ k)

private lemma teichmullerLift_add_of_charP (c : ℕ) (hcard : Nat.card 𝓀[K] = p ^ c)
    (a b : 𝓀[K]) :
    teichmullerLift K (a + b) = teichmullerLift K a + teichmullerLift K b := by
  have : CharP 𝒪[K] p := charP_integer K p
  symm
  rw [eq_teichmullerLift_iff]
  refine ⟨by simp, ?_⟩
  rw [hcard, add_pow_char_pow, ← hcard, teichmullerLift_pow_natCard, teichmullerLift_pow_natCard]

private lemma teichmullerLift_nsmul_of_charP (c : ℕ) (hcard : Nat.card 𝓀[K] = p ^ c)
    (n : ℕ) (a : 𝓀[K]) :
    teichmullerLift K (n • a) = n • teichmullerLift K a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, teichmullerLift_add_of_charP K p c hcard, ih]

/-- Existence of a family $\{\zeta_0, \dots, \zeta_{c-1}\} \subset \mathcal{O}_K$ with
$\zeta_0 = 1$, $|\kappa_K| = p^c$, residues forming an $\mathbb{F}_p$-basis of $\kappa_K$, and
$\mathbb{F}_p$-span closed under multiplication (constructed via Teichmüller lifts). -/
theorem exists_residue_basis_lifts :
    ∃ (c : ℕ) (hc : 0 < c) (ζ : Fin c → K), IsResidueBasisLifts K p hc ζ := by
  classical
  have : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have : CharP 𝓀[K] p := charP_residueField K p
  let _ : Algebra (ZMod p) 𝓀[K] := ZMod.algebra 𝓀[K] p
  let c := Module.finrank (ZMod p) 𝓀[K]
  have hc : 0 < c := Module.finrank_pos
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hcard_q : Nat.card 𝓀[K] = p ^ c := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := 𝓀[K]), ZMod.card]
  let b_any : Module.Basis (Fin c) (ZMod p) 𝓀[K] := Module.finBasisOfFinrankEq (ZMod p) 𝓀[K] rfl
  have hex_i0 : ∃ i₀ : Fin c, b_any.repr 1 i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : (1 : 𝓀[K]) = 0 := by
      rw [← b_any.sum_repr 1]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    exact one_ne_zero h1
  rcases hex_i0 with ⟨i₀, hi₀⟩
  let b₁ : Module.Basis (Fin c) (ZMod p) 𝓀[K] := b_any.reindex (Equiv.swap ⟨0, hc⟩ i₀)
  have hb₁_repr : b₁.repr 1 ⟨0, hc⟩ ≠ 0 := by simpa [b₁] using hi₀
  let v : Fin c → 𝓀[K] := fun i ↦ if i = ⟨0, hc⟩ then 1 else b₁ i
  have hli_v : LinearIndependent (ZMod p) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hsplit : a ⟨0, hc⟩ • (1 : 𝓀[K]) +
        ∑ i ∈ Finset.univ.erase ⟨0, hc⟩, a i • b₁ i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hc⟩)] at ha
      convert ha using 1
      dsimp only [v]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1]
    have ha0 : a ⟨0, hc⟩ = 0 := by
      have hcoord := congrArg (fun z : 𝓀[K] ↦ b₁.repr z ⟨0, hc⟩) hsplit
      simp only [map_add, map_smul, map_sum, map_zero, Finsupp.coe_add, Finsupp.coe_smul,
        Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Module.Basis.repr_self] at hcoord
      have hsum0 : (∑ x ∈ Finset.univ.erase ⟨0, hc⟩,
          a x • Finsupp.single x (1 : ZMod p)) ⟨0, hc⟩ = 0 := by
        have hmem : ∀ z ∈ Finset.univ.erase (⟨0, hc⟩ : Fin c), z ≠ (⟨0, hc⟩ : Fin c) :=
          fun z hz ↦ (Finset.mem_erase.mp hz).1
        generalize Finset.univ.erase (⟨0, hc⟩ : Fin c) = S at hmem ⊢
        induction S using Finset.cons_induction with
        | empty => simp
        | @cons y s hy ih =>
          rw [Finset.sum_cons, Finsupp.add_apply, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne' (hmem y (Finset.mem_cons_self y s)), smul_zero, zero_add]
          exact ih fun z hz ↦ hmem z (Finset.mem_cons_of_mem hz)
      rw [hsum0, add_zero, mul_eq_zero] at hcoord
      exact hcoord.resolve_right hb₁_repr
    intro i
    by_cases hi : i = ⟨0, hc⟩
    · exact hi ▸ ha0
    · have hsum_b₁ : (∑ j : Fin c, (if j = ⟨0, hc⟩ then (0 : ZMod p) else a j) • b₁ j) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hc⟩),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_smul, zero_add]
        rw [ha0, zero_smul, zero_add] at hsplit
        convert hsplit using 2 with j hj
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1]
      have hzero_j := Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hsum_b₁ i
      simpa [hi] using hzero_j
  let b : Module.Basis (Fin c) (ZMod p) 𝓀[K] :=
    basisOfLinearIndependentOfCardEqFinrank hli_v (by simp [c])
  have hb0 : b ⟨0, hc⟩ = 1 := by simp [b, v]
  let x : Fin c → 𝒪[K] := fun i ↦ teichmullerLift K (b i)
  refine ⟨c, hc, fun i ↦ (x i : K), hcard_q, fun i ↦ (x i).2, ?_, fun a ha ↦ ?_, fun i j ↦ ?_⟩
  · change ((teichmullerLift K (b ⟨0, hc⟩) : 𝒪[K]) : K) = 1
    rw [hb0, map_one, OneMemClass.coe_one]
  · have ha' : (∑ i : Fin c, a i • b i) = 0 := by
      convert ha using 2 with i _
      dsimp only [x]
      rw [residue_teichmullerLift, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent a ha')
  · let a : Fin c → ZMod p := fun k ↦ b.repr (b i * b j) k
    refine ⟨a, ?_⟩
    have hsum_b : b i * b j = ∑ k : Fin c, (a k).val • b k := by
      conv_lhs => rw [← b.sum_repr (b i * b j)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    have hlift_sum : teichmullerLift K (b i * b j) =
        ∑ k : Fin c, (a k).val • teichmullerLift K (b k) := by
      rw [hsum_b]
      induction (Finset.univ : Finset (Fin c)) using Finset.cons_induction with
      | empty => simp
      | @cons k s hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons, teichmullerLift_add_of_charP K p c hcard_q,
          teichmullerLift_nsmul_of_charP K p c hcard_q, ih]
    calc ((x i : 𝒪[K]) : K) * ((x j : 𝒪[K]) : K)
      _ = ((teichmullerLift K (b i * b j) : 𝒪[K]) : K) := by rw [map_mul]; rfl
      _ = ((∑ k : Fin c, (a k).val • teichmullerLift K (b k) : 𝒪[K]) : K) := by rw [hlift_sum]
      _ = ∑ k : Fin c, (a k).val • ((x k : 𝒪[K]) : K) := by
          change algebraMap 𝒪[K] K (∑ k : Fin c, (a k).val • teichmullerLift K (b k)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_nsmul]; rfl

end ResidueBasis

section BasePDigits

private lemma base_p_digit_bounds {p c : ℕ} [Fact p.Prime] (coeff : Fin c → ℕ)
    (hcoeff_lt : ∀ i : Fin c, coeff i < p) :
    (∑ i : Fin c, coeff i * p ^ (i : ℕ)) < p ^ c ∧
      ∀ i : Fin c, ((∑ j : Fin c, coeff j * p ^ (j : ℕ)) / p ^ (i : ℕ)) % p = coeff i := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set d : ℕ := ∑ i : Fin c, coeff i * p ^ (i : ℕ)
  refine ⟨?_, fun i ↦ ?_⟩
  · have hbound : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ j < m, f j < p) →
        (∑ j ∈ Finset.range m, f j * p ^ j) < p ^ m := by
      intro m f hf
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have h1 := ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
        have h2 : f m ≤ p - 1 := Nat.le_pred_of_lt (hf m (Nat.lt_succ_self m))
        calc (∑ j ∈ Finset.range m, f j * p ^ j) + f m * p ^ m
          _ < p ^ m + (p - 1) * p ^ m := add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
          _ = p ^ m * p := by
              rw [Nat.sub_mul, one_mul, mul_comm p (p ^ m),
                Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hp_pos)]
    have hsum_eq : d = ∑ j ∈ Finset.range c,
        (if hj : j < c then coeff ⟨j, hj⟩ else 0) * p ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hsum_eq]
    exact hbound c _ fun j hj ↦ by simp [hj, hcoeff_lt ⟨j, hj⟩]
  · have hsplit : d = (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
        coeff j * p ^ (j : ℕ)) + coeff i * p ^ (i : ℕ) +
        (∑ j ∈ Finset.filter (fun j : Fin c ↦ (i : ℕ) < (j : ℕ)) Finset.univ,
        coeff j * p ^ (j : ℕ)) := by
      dsimp only [d]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin c ↦ (j : ℕ) ≤ (i : ℕ))]
      congr 1
      · rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.filter (fun j : Fin c ↦ (j : ℕ) ≤ (i : ℕ)) Finset.univ)
          (fun j : Fin c ↦ (j : ℕ) < (i : ℕ))]
        congr 1
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · have hsingle : Finset.filter (fun j : Fin c ↦ ¬(j : ℕ) < (i : ℕ))
              (Finset.filter (fun j : Fin c ↦ (j : ℕ) ≤ (i : ℕ)) Finset.univ) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hsingle, Finset.sum_singleton]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hlow_lt : (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
        coeff j * p ^ (j : ℕ)) < p ^ (i : ℕ) := by
      have hsub : (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
          coeff j * p ^ (j : ℕ)) ≤ ∑ m ∈ Finset.range (i : ℕ), (p - 1) * p ^ m := by
        calc (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
              coeff j * p ^ (j : ℕ))
          _ ≤ ∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
                (p - 1) * p ^ (j : ℕ) :=
              Finset.sum_le_sum fun j _ ↦
                Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hcoeff_lt j))
          _ = ∑ m ∈ (Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ).image
                Fin.val, (p - 1) * p ^ m := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
          _ ≤ ∑ m ∈ Finset.range (i : ℕ), (p - 1) * p ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
              intro x hx
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rcases hx with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr hj
      have hgeom : (∑ m ∈ Finset.range (i : ℕ), (p - 1) * p ^ m) + 1 = p ^ (i : ℕ) := by
        induction (i : ℕ) with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have : p ^ m * p = (p - 1) * p ^ m + p ^ m := by
            rw [Nat.sub_mul, one_mul, mul_comm p (p ^ m)]
            exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp_pos)).symm
          omega
      omega
    have hhigh_dvd : p ^ ((i : ℕ) + 1) ∣
        (∑ j ∈ Finset.filter (fun j : Fin c ↦ (i : ℕ) < (j : ℕ)) Finset.univ,
          coeff j * p ^ (j : ℕ)) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hj) _
    rcases hhigh_dvd with ⟨M, hM⟩
    have hpow_pos : 0 < p ^ (i : ℕ) := pow_pos hp_pos _
    rw [hsplit, hM, pow_succ,
      add_assoc (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ, _),
      show coeff i * p ^ (i : ℕ) + p ^ (i : ℕ) * p * M =
        (coeff i + p * M) * p ^ (i : ℕ) by ring,
      Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow_lt, zero_add,
      add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hcoeff_lt i)]

private lemma mod_pow_succ_eq {p m : ℕ} (hp : 0 < p) (d : ℕ) :
    d % p ^ (m + 1) = p ^ m * ((d / p ^ m) % p) + d % p ^ m := by
  have hpow_pos : 0 < p ^ m := pow_pos hp m
  have h1 : d = p ^ m * (d / p ^ m) + d % p ^ m := (Nat.div_add_mod d (p ^ m)).symm
  have h2 : d / p ^ m = p * (d / p ^ (m + 1)) + (d / p ^ m) % p := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod (d / p ^ m) p).symm
  have hlt : p ^ m * ((d / p ^ m) % p) + d % p ^ m < p ^ (m + 1) := by
    have hd1 : (d / p ^ m) % p ≤ p - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hp)
    have hd2 : d % p ^ m < p ^ m := Nat.mod_lt _ hpow_pos
    calc p ^ m * ((d / p ^ m) % p) + d % p ^ m
      _ ≤ p ^ m * (p - 1) + (p ^ m - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hd1) (Nat.le_pred_of_lt hd2)
      _ < p ^ m * (p - 1) + p ^ m :=
          Nat.add_lt_add_left (Nat.sub_lt hpow_pos zero_lt_one) _
      _ = p ^ (m + 1) := by
          rw [pow_succ, Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp)]
  conv_lhs => rw [h1, h2]
  rw [mul_add, ← mul_assoc, ← pow_succ, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

end BasePDigits

section CosetRepresentatives

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Base-$p$ digit block $u(d) = (\sum_{i=0}^{c-1} a_i \zeta_i)\,\varpi^{-1}$
for $0 \le d < p^c$. -/
noncomputable def digitBlock (p c : ℕ) (ζ : Fin c → K) (π : Kˣ) (d : ℕ) : K :=
  (∑ i : Fin c, ((d / p ^ (i : ℕ)) % p : ℕ) • ζ i) * ((π⁻¹ : Kˣ) : K)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem digitBlock_def (p c : ℕ) (ζ : Fin c → K) (π : Kˣ) (d : ℕ) :
    digitBlock p c ζ π d =
      (∑ i : Fin c, ((d / p ^ (i : ℕ)) % p : ℕ) • ζ i) * ((π⁻¹ : Kˣ) : K) := by rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
@[simp, grind =]
theorem digitBlock_zero (p c : ℕ) (ζ : Fin c → K) (π : Kˣ) :
    digitBlock p c ζ π 0 = 0 := by simp [digitBlock]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma digitBlock_add_eq (ζ : Fin c → K) (π : Kˣ) (a b : ℕ) :
    ∃ d < p ^ c, digitBlock p c ζ π a + digitBlock p c ζ π b = digitBlock p c ζ π d := by
  have hp_char : ∀ y : K, p • y = 0 := fun y ↦ by
    rw [nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
  let coeff : Fin c → ℕ := fun i ↦ ((a / p ^ (i : ℕ)) % p + (b / p ^ (i : ℕ)) % p) % p
  let d : ℕ := ∑ i : Fin c, coeff i * p ^ (i : ℕ)
  obtain ⟨hd_lt, hd_digit⟩ := base_p_digit_bounds coeff fun i ↦
    Nat.mod_lt _ (Fact.out : p.Prime).pos
  refine ⟨d, hd_lt, ?_⟩
  simp only [digitBlock, ← add_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hd_digit i, ← add_nsmul]
  dsimp only [coeff]
  have hmod := Nat.mod_add_div ((a / p ^ (i : ℕ)) % p + (b / p ^ (i : ℕ)) % p) p
  calc (((a / p ^ (i : ℕ)) % p + (b / p ^ (i : ℕ)) % p) • ζ i)
    _ = (((a / p ^ (i : ℕ)) % p + (b / p ^ (i : ℕ)) % p) % p +
          p * (((a / p ^ (i : ℕ)) % p + (b / p ^ (i : ℕ)) % p) / p)) • ζ i := by rw [hmod]
    _ = (((a / p ^ (i : ℕ)) % p + (b / p ^ (i : ℕ)) % p) % p) • ζ i := by
          rw [add_nsmul, mul_nsmul, hp_char, nsmul_zero, add_zero]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma digitBlock_sub_eq (ζ : Fin c → K) (π : Kˣ) (a b : ℕ) :
    ∃ d < p ^ c, digitBlock p c ζ π a - digitBlock p c ζ π b = digitBlock p c ζ π d := by
  have hp_char : ∀ y : K, p • y = 0 := fun y ↦ by
    rw [nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
  have hneg : -digitBlock p c ζ π b = (p - 1) • digitBlock p c ζ π b := by
    refine (eq_neg_of_add_eq_zero_left ?_).symm
    rw [← succ_nsmul, Nat.sub_add_cancel (Fact.out : p.Prime).pos, hp_char]
  have hmul : ∀ t : ℕ, ∃ e < p ^ c, t • digitBlock p c ζ π b = digitBlock p c ζ π e := by
    intro t
    induction t with
    | zero => exact ⟨0, pow_pos (Fact.out : p.Prime).pos c, by simp⟩
    | succ t iht =>
      rcases iht with ⟨e, _, he⟩
      rw [succ_nsmul, he]
      exact digitBlock_add_eq ζ π e b
  rcases hmul (p - 1) with ⟨e, _, he⟩
  rcases digitBlock_add_eq (K := K) ζ π a e with ⟨d, hd_lt, hd_eq⟩
  exact ⟨d, hd_lt, by rw [sub_eq_add_neg, hneg, he, hd_eq]⟩

private lemma digitBlock_mem_integer_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {d : ℕ} (hd : d < p ^ c) :
    digitBlock p c ζ π d ∈ 𝒪[K] ↔ d = 0 := by
  have : CharP 𝓀[K] p := charP_residueField K p
  let _ : Algebra (ZMod p) 𝓀[K] := ZMod.algebra 𝓀[K] p
  rcases hζ with ⟨_, hζ_int, _, hζ_li, _⟩
  refine ⟨fun hmem ↦ ?_, fun h0 ↦ by simp [h0]⟩
  let s : 𝒪[K] := ∑ i : Fin c, ((d / p ^ (i : ℕ)) % p : ℕ) • ⟨ζ i, hζ_int i⟩
  have hs_val : (s : K) = ∑ i : Fin c, ((d / p ^ (i : ℕ)) % p : ℕ) • ζ i := by simp [s]
  have hs_max : s ∈ 𝓂[K] := by
    rw [isUniformizer_iff_exists_irreducible] at hπ
    rcases hπ with ⟨ϖ, hϖ, hϖπ⟩
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    have hmul : (s : K) = (ϖ : K) * digitBlock p c ζ π d := by
      rw [digitBlock, hs_val, hϖπ, mul_comm ((π : K)), mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, mul_one]
    refine ⟨⟨digitBlock p c ζ π d, hmem⟩, Subtype.ext hmul⟩
  have hres0 : IsLocalRing.residue 𝒪[K] s = 0 :=
    (IsLocalRing.residue_eq_zero_iff (x := s)).mpr hs_max
  rw [map_sum] at hres0
  let a : Fin c → ZMod p := fun i ↦ (((d / p ^ (i : ℕ)) % p : ℕ) : ZMod p)
  have ha_eq : (∑ i : Fin c, (a i).val • IsLocalRing.residue 𝒪[K] ⟨ζ i, hζ_int i⟩) = 0 := by
    convert hres0 using 2 with i _
    have hlt : (d / p ^ (i : ℕ)) % p < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
    dsimp only [a]
    rw [ZMod.val_natCast_of_lt hlt, map_nsmul]
  have ha0 := hζ_li a ha_eq
  have hdigit0 : ∀ i : Fin c, (d / p ^ (i : ℕ)) % p = 0 := fun i ↦ by
    have hi := congrFun ha0 i
    have hlt : (d / p ^ (i : ℕ)) % p < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
    simpa [a, ZMod.val_natCast_of_lt hlt] using congrArg ZMod.val hi
  have hzero_below : ∀ m ≤ c, d % p ^ m = 0 := by
    intro m hm
    induction m with
    | zero => exact Nat.mod_one d
    | succ m ih =>
      have hm' : m < c := Nat.lt_of_succ_le hm
      rw [mod_pow_succ_eq (Fact.out : p.Prime).pos, ih (Nat.le_of_lt hm'), hdigit0 ⟨m, hm'⟩]
      simp
  rw [← Nat.mod_eq_of_lt hd, hzero_below c le_rfl]

open scoped NNRat in
private lemma uniformizer_inv_abs {π : Kˣ} (hπ : IsUniformizer K π) :
    normalizedAbsoluteValue K ((π⁻¹ : Kˣ) : K) = (Nat.card 𝓀[K] : ℚ≥0) := by
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ, hϖπ⟩
  have hpi_abs : normalizedAbsoluteValue K (π : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ := by
    rw [← hϖπ]; exact normalizedAbsoluteValue_irreducible hϖ
  have hone : normalizedAbsoluteValue K (π : K) *
      normalizedAbsoluteValue K ((π⁻¹ : Kˣ) : K) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [hpi_abs] at hone
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact ((inv_mul_eq_one₀ hq0).mp hone).symm

open scoped NNRat in
private lemma digitBlock_abs_of_ne_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {d : ℕ} (hd0 : d ≠ 0) (hd : d < p ^ c) :
    normalizedAbsoluteValue K (digitBlock p c ζ π d) = (Nat.card 𝓀[K] : ℚ≥0) := by
  have hζ_int := hζ.2.1
  let s : 𝒪[K] := ∑ i : Fin c, ((d / p ^ (i : ℕ)) % p : ℕ) • ⟨ζ i, hζ_int i⟩
  have hs_not_max : s ∉ 𝓂[K] := by
    intro hmax
    have hmem : digitBlock p c ζ π d ∈ 𝒪[K] := by
      rw [isUniformizer_iff_exists_irreducible] at hπ
      rcases hπ with ⟨ϖ, hϖ, hϖπ⟩
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmax
      rcases hmax with ⟨y, hy⟩
      have hyK : (s : K) = (π : K) * (y : K) := by
        simpa [hϖπ] using congrArg Subtype.val hy
      have hsK : (s : K) = ∑ i : Fin c, ((d / p ^ (i : ℕ)) % p : ℕ) • ζ i := by simp [s]
      have heq : digitBlock p c ζ π d = (y : K) := by
        rw [digitBlock, ← hsK, hyK, mul_comm (π : K), mul_assoc, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, mul_one]
      rw [heq]; exact y.2
    exact hd0 ((digitBlock_mem_integer_iff hζ hπ hd).mp hmem)
  have hs_unit : IsUnit s := (IsLocalRing.notMem_maximalIdeal).mp hs_not_max
  have hs_abs : normalizedAbsoluteValue K (s : K) = 1 := by
    rw [normalizedAbsoluteValue_eq_one_iff]
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mp hs_unit
  have hdb_eq : digitBlock p c ζ π d = (s : K) * ((π⁻¹ : Kˣ) : K) := by
    rw [digitBlock]; congr 1; simp [s]
  rw [hdb_eq, map_mul, hs_abs, one_mul, uniformizer_inv_abs hπ]

/-- Canonical enumeration $u : \mathbb{N} \to K$ of coset representatives of $\mathcal{O}_K$ in
$K^+$ over a local field of prime characteristic $p > 0$ with residue cardinality $q = p^c$. -/
noncomputable def cosetRep (p c : ℕ) (ζ : Fin c → K) (π : Kˣ) : ℕ → K
  | 0 => 0
  | n + 1 =>
    if _hq : 1 < p ^ c then
      digitBlock p c ζ π ((n + 1) % (p ^ c)) +
        cosetRep p c ζ π ((n + 1) / (p ^ c)) * ((π⁻¹ : Kˣ) : K)
    else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) _hq

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
@[simp, grind =]
theorem cosetRep_zero (p c : ℕ) (ζ : Fin c → K) (π : Kˣ) :
    cosetRep p c ζ π 0 = 0 := by simp [cosetRep]

end CosetRepresentatives

section CosetRepExplicit

variable {K : Type*} [Field K]

theorem cosetRep_step (p c : ℕ) [Fact p.Prime] (hc : 0 < c) (ζ : Fin c → K) (π : Kˣ) (n : ℕ) :
    cosetRep p c ζ π n =
      digitBlock p c ζ π (n % (p ^ c)) + cosetRep p c ζ π (n / (p ^ c)) * ((π⁻¹ : Kˣ) : K) := by
  have hq : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  cases n with
  | zero => simp
  | succ n =>
    simp only [cosetRep, hq, ↓reduceDIte]

/-- For $0 \le n < q = p^c$, $u(n)$ agrees with the single-digit block `digitBlock`. -/
theorem cosetRep_of_lt (p c : ℕ) [Fact p.Prime] (hc : 0 < c) (ζ : Fin c → K) (π : Kˣ)
    {n : ℕ} (hn : n < p ^ c) :
    cosetRep p c ζ π n = digitBlock p c ζ π n := by
  rw [cosetRep_step p c hc ζ π n, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn, cosetRep_zero,
    zero_mul, add_zero]

/-- Base-$q$ shift identity $u(r q^k + s) = u(r)\,\varpi^{-k} + u(s)$ for $0 \le s < q^k$. -/
theorem cosetRep_mul_pow_add (p c : ℕ) [Fact p.Prime] (hc : 0 < c) (ζ : Fin c → K) (π : Kˣ)
    (r k s : ℕ) (hs : s < (p ^ c) ^ k) :
    cosetRep p c ζ π (r * (p ^ c) ^ k + s) =
      cosetRep p c ζ π r * ((π ^ (-(k : ℤ)) : Kˣ) : K) + cosetRep p c ζ π s := by
  have hq_pos : 0 < p ^ c := pow_pos (Fact.out : p.Prime).pos c
  induction k generalizing r s with
  | zero =>
    have hs0 : s = 0 := by simpa using hs
    subst hs0; simp
  | succ k ih =>
    have hmod : (r * (p ^ c) ^ (k + 1) + s) % (p ^ c) = s % (p ^ c) := by
      rw [pow_succ, ← mul_assoc, Nat.mul_add_mod_self_right]
    have hdiv : (r * (p ^ c) ^ (k + 1) + s) / (p ^ c) = r * (p ^ c) ^ k + s / (p ^ c) := by
      rw [pow_succ, ← mul_assoc, Nat.add_div_of_dvd_right (dvd_mul_left _ _),
        Nat.mul_div_cancel _ hq_pos]
    have hs_div : s / (p ^ c) < (p ^ c) ^ k := by
      rw [Nat.div_lt_iff_lt_mul hq_pos]; rwa [← pow_succ]
    rw [cosetRep_step p c hc, hmod, hdiv, ih r (s / (p ^ c)) hs_div,
      cosetRep_step p c hc ζ π s]
    have hpow : ((π ^ (-(k : ℤ)) : Kˣ) : K) * ((π⁻¹ : Kˣ) : K) =
        ((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]; congr 2; omega
    calc digitBlock p c ζ π (s % p ^ c) +
          (cosetRep p c ζ π r * ((π ^ (-(k : ℤ)) : Kˣ) : K) +
            cosetRep p c ζ π (s / p ^ c)) * ((π⁻¹ : Kˣ) : K)
      _ = cosetRep p c ζ π r * (((π ^ (-(k : ℤ)) : Kˣ) : K) * ((π⁻¹ : Kˣ) : K)) +
            (digitBlock p c ζ π (s % p ^ c) +
              cosetRep p c ζ π (s / p ^ c) * ((π⁻¹ : Kˣ) : K)) := by ring
      _ = cosetRep p c ζ π r * ((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) +
            (digitBlock p c ζ π (s % p ^ c) +
              cosetRep p c ζ π (s / p ^ c) * ((π⁻¹ : Kˣ) : K)) := by rw [hpow]

end CosetRepExplicit

section CosetRepresentatives

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

open scoped NNRat in
private lemma abs_add_eq_left_of_lt {x y : K}
    (hlt : normalizedAbsoluteValue K y < normalizedAbsoluteValue K x) :
    normalizedAbsoluteValue K (x + y) = normalizedAbsoluteValue K x := by
  refine le_antisymm
    ((isNonarchimedean_normalizedAbsoluteValue x y).trans (max_le le_rfl hlt.le)) ?_
  have hle := isNonarchimedean_normalizedAbsoluteValue (x + y) (-y)
  have hneg : normalizedAbsoluteValue K (-y) = normalizedAbsoluteValue K y := by
    refine (sq_eq_sq₀ zero_le zero_le).mp ?_
    rw [sq, sq, ← map_mul, ← map_mul, neg_mul_neg]
  rw [add_neg_cancel_right, hneg] at hle
  rcases le_max_iff.mp hle with h1 | h2
  · exact h1
  · exact absurd h2 (not_le.mpr hlt)

open scoped NNRat in
private lemma cosetRep_abs_ge_of_ne_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ∀ n : ℕ, n ≠ 0 →
      (Nat.card 𝓀[K] : ℚ≥0) ≤ normalizedAbsoluteValue K (cosetRep p c ζ π n) := by
  have hq : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hq_gt1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0
    rw [cosetRep_step p c hc]
    have hdiv_lt : n / (p ^ c) < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hq
    have hmod_lt : n % (p ^ c) < p ^ c := Nat.mod_lt _ (zero_lt_one.trans hq)
    by_cases hd0 : n / (p ^ c) = 0
    · have hm0 : n % (p ^ c) ≠ 0 := fun hm0 ↦ hn0 (by
        rw [← Nat.div_add_mod n (p ^ c), hm0, hd0]; simp)
      simp only [hd0, cosetRep_zero, zero_mul, add_zero]
      exact (digitBlock_abs_of_ne_zero hζ hπ hm0 hmod_lt).ge
    · have ihd := ih (n / p ^ c) hdiv_lt hd0
      have htail_ge : (Nat.card 𝓀[K] : ℚ≥0) * (Nat.card 𝓀[K] : ℚ≥0) ≤
          normalizedAbsoluteValue K
            (cosetRep p c ζ π (n / p ^ c) * ((π⁻¹ : Kˣ) : K)) := by
        rw [map_mul, uniformizer_inv_abs hπ]
        exact mul_le_mul_of_nonneg_right ihd (by positivity)
      have hq_lt_qq : (Nat.card 𝓀[K] : ℚ≥0) <
          (Nat.card 𝓀[K] : ℚ≥0) * (Nat.card 𝓀[K] : ℚ≥0) := by
        simpa using mul_lt_mul_of_pos_left hq_gt1 (zero_lt_one.trans hq_gt1)
      have hdb_le : normalizedAbsoluteValue K (digitBlock p c ζ π (n % p ^ c)) ≤
          (Nat.card 𝓀[K] : ℚ≥0) := by
        by_cases hm0 : n % p ^ c = 0
        · simp [hm0]
        · exact (digitBlock_abs_of_ne_zero hζ hπ hm0 hmod_lt).le
      have hlt : normalizedAbsoluteValue K (digitBlock p c ζ π (n % p ^ c)) <
          normalizedAbsoluteValue K
            (cosetRep p c ζ π (n / p ^ c) * ((π⁻¹ : Kˣ) : K)) :=
        lt_of_le_of_lt hdb_le (lt_of_lt_of_le hq_lt_qq htail_ge)
      rw [add_comm, abs_add_eq_left_of_lt hlt]
      exact le_trans hq_lt_qq.le htail_ge

/-- $u(n) \in \mathcal{O}_K \iff n = 0$. -/
theorem cosetRep_mem_integer_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ∀ n : ℕ, cosetRep p c ζ π n ∈ 𝒪[K] ↔ n = 0 := by
  have hq_gt1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  intro n
  refine ⟨fun hmem ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hn0
  rw [mem_integer_iff_normalizedAbsoluteValue_le_one] at hmem
  exact not_le.mpr (lt_of_lt_of_le hq_gt1 (cosetRep_abs_ge_of_ne_zero hζ hπ n hn0)) hmem

/-- $u(n) = 0 \iff n = 0$ (Section 2.1, line 86). -/
theorem cosetRep_eq_zero_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (n : ℕ) :
    cosetRep p c ζ π n = 0 ↔ n = 0 :=
  ⟨fun h0 ↦ (cosetRep_mem_integer_iff hζ hπ n).mp (h0 ▸ zero_mem 𝒪[K]), fun h0 ↦ by simp [h0]⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Closure of $\mathcal{Z} = \{u(n) : n \in \mathbb{N}\}$ under addition in
characteristic $p > 0$. -/
theorem cosetRep_add_mem_range {hc : 0 < c} (ζ : Fin c → K) (π : Kˣ) :
    ∀ ℓ k : ℕ, ∃ m : ℕ, cosetRep p c ζ π ℓ + cosetRep p c ζ π k = cosetRep p c ζ π m := by
  have hq : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro k
    by_cases hℓ0 : ℓ = 0
    · exact ⟨k, by simp [hℓ0]⟩
    · obtain ⟨d, hd_lt, hd_eq⟩ := digitBlock_add_eq (K := K) ζ π (ℓ % p ^ c) (k % p ^ c)
      obtain ⟨m', hm'⟩ := ih (ℓ / p ^ c) (Nat.div_lt_self (Nat.pos_of_ne_zero hℓ0) hq) (k / p ^ c)
      refine ⟨m' * (p ^ c) + d, ?_⟩
      have h1 : cosetRep p c ζ π (m' * (p ^ c) + d) =
          digitBlock p c ζ π d + cosetRep p c ζ π m' * ((π⁻¹ : Kˣ) : K) := by
        have hstep := cosetRep_step p c hc ζ π (m' * (p ^ c) + d)
        rw [add_comm (m' * p ^ c) d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt,
          Nat.add_mul_div_right _ _ (zero_lt_one.trans hq), Nat.div_eq_of_lt hd_lt, zero_add]
          at hstep
        rw [add_comm d (m' * p ^ c)] at hstep
        exact hstep
      rw [h1, ← hm', ← hd_eq, cosetRep_step p c hc ζ π ℓ, cosetRep_step p c hc ζ π k]
      ring

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Invariance of $\{u(k) : k \in \mathbb{N}\}$ under translation by $u(\ell)$ (line 86):
$\{u(\ell) + u(k) : k \in \mathbb{N}_0\} = \{u(k) : k \in \mathbb{N}_0\}$. -/
theorem range_cosetRep_vadd {hc : 0 < c} (ζ : Fin c → K) (π : Kˣ) (ℓ : ℕ) :
    {cosetRep p c ζ π ℓ + cosetRep p c ζ π k | k : ℕ} = Set.range (cosetRep p c ζ π) := by
  ext x
  simp only [mem_ofPred_eq, mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    rcases cosetRep_add_mem_range (hc := hc) ζ π ℓ k with ⟨m, hm⟩
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, rfl⟩
    have hp_char : ∀ y : K, p • y = 0 := fun y ↦ by
      rw [nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
    have hex_neg : ∃ r : ℕ, -cosetRep p c ζ π ℓ = cosetRep p c ζ π r := by
      have hmul : ∀ t : ℕ, ∃ r : ℕ, t • cosetRep p c ζ π ℓ = cosetRep p c ζ π r := by
        intro t
        induction t with
        | zero => exact ⟨0, by simp⟩
        | succ t iht =>
          rcases iht with ⟨r, hr⟩
          rw [succ_nsmul, hr]
          exact cosetRep_add_mem_range (hc := hc) ζ π r ℓ
      rcases hmul (p - 1) with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have hsum0 : (p - 1) • cosetRep p c ζ π ℓ + cosetRep p c ζ π ℓ = 0 := by
        rw [← succ_nsmul, Nat.sub_add_cancel (Fact.out : p.Prime).pos, hp_char]
      exact (eq_neg_of_add_eq_zero_left (hr ▸ hsum0)).symm
    rcases hex_neg with ⟨r, hr⟩
    rcases cosetRep_add_mem_range (hc := hc) ζ π r m with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc cosetRep p c ζ π ℓ + cosetRep p c ζ π k
      _ = cosetRep p c ζ π ℓ + (cosetRep p c ζ π r + cosetRep p c ζ π m) := by rw [hk]
      _ = (cosetRep p c ζ π ℓ + -cosetRep p c ζ π ℓ) + cosetRep p c ζ π m := by rw [← hr]; ring
      _ = cosetRep p c ζ π m := by simp

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Difference of two coset representatives lies in $\mathcal{Z} = \mathrm{range}(u)$. -/
theorem cosetRep_sub_mem_range {hc : 0 < c} (ζ : Fin c → K) (π : Kˣ) (ℓ k : ℕ) :
    ∃ m : ℕ, cosetRep p c ζ π ℓ - cosetRep p c ζ π k = cosetRep p c ζ π m := by
  have hmem : cosetRep p c ζ π ℓ ∈ {cosetRep p c ζ π k + cosetRep p c ζ π m | m : ℕ} := by
    rw [range_cosetRep_vadd (hc := hc) ζ π k]
    exact ⟨ℓ, rfl⟩
  rcases hmem with ⟨m, hm⟩
  exact ⟨m, sub_eq_of_eq_add' hm.symm⟩

open scoped NNRat in
/-- Distinctness of coset representatives: $u(m) - u(n) \in \mathcal{O}_K \iff m = n$. -/
theorem cosetRep_sub_mem_integer_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ∀ m n : ℕ, cosetRep p c ζ π m - cosetRep p c ζ π n ∈ 𝒪[K] ↔ m = n := by
  have : CharP 𝓀[K] p := charP_residueField K p
  let _ : Algebra (ZMod p) 𝓀[K] := ZMod.algebra 𝓀[K] p
  have hπ_int : (π : K) ∈ 𝒪[K] := by
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, _, hϖπ⟩
    exact hϖπ ▸ ϖ.2
  have hζ_int := hζ.2.1
  have hζ_li := hζ.2.2.2.1
  have hq : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hq_gt1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n
    refine ⟨fun hmem ↦ ?_, fun hmn ↦ by subst hmn; simp⟩
    by_cases hm0 : m = 0
    · subst hm0
      rw [cosetRep_zero, zero_sub, neg_mem_iff, cosetRep_mem_integer_iff hζ hπ] at hmem
      exact hmem.symm
    · have hmod_eq : m % (p ^ c) = n % (p ^ c) := by
        obtain ⟨d', hd'_lt, hd'_eq⟩ := digitBlock_sub_eq (K := K) ζ π (m % p ^ c) (n % p ^ c)
        have hd'_int : digitBlock p c ζ π d' ∈ 𝒪[K] := by
          by_contra hnot
          have hd'0 : d' ≠ 0 := fun h0 ↦ hnot (by simp [h0])
          have hdiff_abs := digitBlock_abs_of_ne_zero hζ hπ hd'0 hd'_lt
          have htot : cosetRep p c ζ π m - cosetRep p c ζ π n =
              digitBlock p c ζ π d' +
                (cosetRep p c ζ π (m / p ^ c) - cosetRep p c ζ π (n / p ^ c)) *
                  ((π⁻¹ : Kˣ) : K) := by
            rw [cosetRep_step p c hc ζ π m, cosetRep_step p c hc ζ π n, ← hd'_eq]; ring
          have hmem_abs := (mem_integer_iff_normalizedAbsoluteValue_le_one _).mp hmem
          rw [htot] at hmem_abs
          rcases cosetRep_sub_mem_range (hc := hc) ζ π (m / p ^ c) (n / p ^ c) with ⟨t, ht⟩
          rw [ht] at hmem_abs
          by_cases ht0 : t = 0
          · simp only [ht0, cosetRep_zero, zero_mul, add_zero, hdiff_abs] at hmem_abs
            exact not_le.mpr hq_gt1 hmem_abs
          · have htail_ge : (Nat.card 𝓀[K] : ℚ≥0) * (Nat.card 𝓀[K] : ℚ≥0) ≤
                normalizedAbsoluteValue K (cosetRep p c ζ π t * ((π⁻¹ : Kˣ) : K)) := by
              rw [map_mul, uniformizer_inv_abs hπ]
              exact mul_le_mul_of_nonneg_right
                (cosetRep_abs_ge_of_ne_zero hζ hπ t ht0) (by positivity)
            have hq_lt_qq : (Nat.card 𝓀[K] : ℚ≥0) <
                (Nat.card 𝓀[K] : ℚ≥0) * (Nat.card 𝓀[K] : ℚ≥0) := by
              simpa using mul_lt_mul_of_pos_left hq_gt1 (zero_lt_one.trans hq_gt1)
            have hlt_abs : normalizedAbsoluteValue K (digitBlock p c ζ π d') <
                normalizedAbsoluteValue K (cosetRep p c ζ π t * ((π⁻¹ : Kˣ) : K)) :=
              lt_of_eq_of_lt hdiff_abs (lt_of_lt_of_le hq_lt_qq htail_ge)
            rw [add_comm, abs_add_eq_left_of_lt hlt_abs] at hmem_abs
            exact not_le.mpr (lt_of_lt_of_le (lt_trans hq_gt1 hq_lt_qq) htail_ge) hmem_abs
        rw [digitBlock_mem_integer_iff hζ hπ hd'_lt] at hd'_int
        subst hd'_int
        rw [digitBlock_zero, sub_eq_zero] at hd'_eq
        have hdigits : ∀ i : Fin c,
            ((m % p ^ c) / p ^ (i : ℕ)) % p = ((n % p ^ c) / p ^ (i : ℕ)) % p := by
          intro i
          have hs0 : (∑ j : Fin c, (((m % p ^ c) / p ^ (j : ℕ)) % p : ℕ) • ζ j) =
              (∑ j : Fin c, (((n % p ^ c) / p ^ (j : ℕ)) % p : ℕ) • ζ j) := by
            have hmul := congrArg (fun x : K ↦ x * (π : K)) hd'_eq
            simpa [digitBlock, mul_assoc, ← Units.val_mul] using hmul
          let s1 : 𝒪[K] := ∑ j : Fin c,
            (((m % p ^ c) / p ^ (j : ℕ)) % p : ℕ) • ⟨ζ j, hζ_int j⟩
          let s2 : 𝒪[K] := ∑ j : Fin c,
            (((n % p ^ c) / p ^ (j : ℕ)) % p : ℕ) • ⟨ζ j, hζ_int j⟩
          have hs12 : s1 = s2 := Subtype.ext (by simpa [s1, s2] using hs0)
          have hres12 := congrArg (IsLocalRing.residue 𝒪[K]) hs12
          rw [map_sum, map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hres12
          let a : Fin c → ZMod p := fun j ↦
            ((((m % p ^ c) / p ^ (j : ℕ)) % p : ℕ) : ZMod p) -
              ((((n % p ^ c) / p ^ (j : ℕ)) % p : ℕ) : ZMod p)
          have ha_eq : (∑ j : Fin c, (a j).val • IsLocalRing.residue 𝒪[K] ⟨ζ j, hζ_int j⟩) = 0 := by
            convert hres12 using 2 with j _
            rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
              ← Nat.cast_smul_eq_nsmul (ZMod p), ← Nat.cast_smul_eq_nsmul (ZMod p),
              ZMod.natCast_zmod_val, ← sub_smul]
          have hai := congrFun (hζ_li a ha_eq) i
          have hsub0 : ((((m % p ^ c) / p ^ (i : ℕ)) % p : ℕ) : ZMod p) =
              ((((n % p ^ c) / p ^ (i : ℕ)) % p : ℕ) : ZMod p) := sub_eq_zero.mp hai
          have hlt1 : ((m % p ^ c) / p ^ (i : ℕ)) % p < p :=
            Nat.mod_lt _ (Fact.out : p.Prime).pos
          have hlt2 : ((n % p ^ c) / p ^ (i : ℕ)) % p < p :=
            Nat.mod_lt _ (Fact.out : p.Prime).pos
          simpa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] using
            congrArg ZMod.val hsub0
        have hrecon : ∀ k ≤ c, (m % p ^ c) % p ^ k = (n % p ^ c) % p ^ k := by
          intro k hk
          induction k with
          | zero => simp [Nat.mod_one]
          | succ k ihk =>
            have hk' : k < c := Nat.lt_of_succ_le hk
            rw [mod_pow_succ_eq (Fact.out : p.Prime).pos,
              mod_pow_succ_eq (Fact.out : p.Prime).pos, ihk (Nat.le_of_lt hk'), hdigits ⟨k, hk'⟩]
        have hmod1 := Nat.mod_eq_of_lt (Nat.mod_lt m (zero_lt_one.trans hq))
        have hmod2 := Nat.mod_eq_of_lt (Nat.mod_lt n (zero_lt_one.trans hq))
        rw [← hmod1, ← hmod2, hrecon c le_rfl]
      have hdiv_mem : cosetRep p c ζ π (m / p ^ c) - cosetRep p c ζ π (n / p ^ c) ∈ 𝒪[K] := by
        have hstep_diff : cosetRep p c ζ π m - cosetRep p c ζ π n =
            (cosetRep p c ζ π (m / p ^ c) - cosetRep p c ζ π (n / p ^ c)) *
              ((π⁻¹ : Kˣ) : K) := by
          rw [cosetRep_step p c hc ζ π m, cosetRep_step p c hc ζ π n, hmod_eq]; ring
        rw [hstep_diff] at hmem
        have hmul_int : ((cosetRep p c ζ π (m / p ^ c) - cosetRep p c ζ π (n / p ^ c)) *
            ((π⁻¹ : Kˣ) : K)) * (π : K) ∈ 𝒪[K] :=
          mul_mem hmem hπ_int
        have hcancel : ((cosetRep p c ζ π (m / p ^ c) - cosetRep p c ζ π (n / p ^ c)) *
            ((π⁻¹ : Kˣ) : K)) * (π : K) =
            cosetRep p c ζ π (m / p ^ c) - cosetRep p c ζ π (n / p ^ c) := by
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        rwa [hcancel] at hmul_int
      have hdiv_eq : m / p ^ c = n / p ^ c :=
        (ih (m / p ^ c) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hq) (n / p ^ c)).mp hdiv_mem
      rw [← Nat.div_add_mod m (p ^ c), ← Nat.div_add_mod n (p ^ c), hdiv_eq, hmod_eq]

/-- Injectivity of the coset-representative enumeration $u : \mathbb{N} \to K$. -/
theorem cosetRep_injective {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Function.Injective (cosetRep p c ζ π) := fun m n hmn ↦
  (cosetRep_sub_mem_integer_iff hζ hπ m n).mp (by rw [hmn, sub_self]; exact zero_mem 𝒪[K])

private lemma exists_digitBlock_sub_mem_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {x : K} (hx : x ∈ valuationBall K (-1)) :
    ∃ d < p ^ c, x - digitBlock p c ζ π d ∈ 𝒪[K] := by
  have : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have : CharP 𝓀[K] p := charP_residueField K p
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  let _ : Algebra (ZMod p) 𝓀[K] := ZMod.algebra 𝓀[K] p
  have hζ_int := hζ.2.1
  have hζ_li := hζ.2.2.2.1
  have hxπ : x * (π : K) ∈ 𝒪[K] := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-1), mem_smul_set] at hx
    rcases hx with ⟨y, hy, rfl⟩
    change (((π ^ (-1 : ℤ) : Kˣ) : K) * y) * (π : K) ∈ 𝒪[K]
    rw [mul_comm ((π ^ (-1 : ℤ) : Kˣ) : K) y, mul_assoc, ← Units.val_mul,
      zpow_neg_one, inv_mul_cancel, Units.val_one, mul_one]
    exact hy
  let b_vec : Fin c → 𝓀[K] := fun i ↦ IsLocalRing.residue 𝒪[K] ⟨ζ i, hζ_int i⟩
  have hli : LinearIndependent (ZMod p) b_vec := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha' : (∑ i : Fin c, (a i).val • IsLocalRing.residue 𝒪[K] ⟨ζ i, hζ_int i⟩) = 0 := by
      convert ha using 2 with i _
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    exact funext_iff.mp (hζ_li a ha')
  have hcard_fin : Fintype.card (Fin c) = Module.finrank (ZMod p) 𝓀[K] := by
    have h1 : Fintype.card 𝓀[K] = p ^ Module.finrank (ZMod p) 𝓀[K] := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := 𝓀[K]), ZMod.card]
    have h2 : Fintype.card 𝓀[K] = p ^ c := by rw [← Nat.card_eq_fintype_card, hζ.1]
    rw [Fintype.card_fin]
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt (h2.symm.trans h1)
  let b : Module.Basis (Fin c) (ZMod p) 𝓀[K] :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard_fin
  have hb_apply : ∀ i : Fin c, b i = IsLocalRing.residue 𝒪[K] ⟨ζ i, hζ_int i⟩ :=
    fun i ↦ by simp [b, b_vec]
  let r : 𝓀[K] := IsLocalRing.residue 𝒪[K] ⟨x * (π : K), hxπ⟩
  let coeff : Fin c → ℕ := fun i ↦ (b.repr r i).val
  let d : ℕ := ∑ i : Fin c, coeff i * p ^ (i : ℕ)
  obtain ⟨hd_lt, hd_digit⟩ := base_p_digit_bounds coeff fun i ↦ ZMod.val_lt _
  refine ⟨d, hd_lt, ?_⟩
  let s : 𝒪[K] := ∑ i : Fin c, ((d / p ^ (i : ℕ)) % p : ℕ) • ⟨ζ i, hζ_int i⟩
  have hres_s : IsLocalRing.residue 𝒪[K] s = r := by
    rw [map_sum]
    have hsum_b : (∑ i : Fin c, b.repr r i • b i) = r := b.sum_repr r
    convert hsum_b using 2 with i _
    rw [map_nsmul, hd_digit i, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val,
      hb_apply i]
  have hsub_max : ⟨x * (π : K), hxπ⟩ - s ∈ 𝓂[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres_s, sub_self]
  rw [isUniformizer_iff_exists_irreducible] at hπ
  rcases hπ with ⟨ϖ, hϖ, hϖπ⟩
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hsub_max
  rcases hsub_max with ⟨y, hy⟩
  have hyK : x * (π : K) - (s : K) = (π : K) * (y : K) := by
    simpa [hϖπ] using congrArg Subtype.val hy
  have hsK : (s : K) = ∑ i : Fin c, ((d / p ^ (i : ℕ)) % p : ℕ) • ζ i := by simp [s]
  have hxe : x - digitBlock p c ζ π d = (y : K) := by
    rw [digitBlock, ← hsK]
    have h1 : (x - (s : K) * ((π⁻¹ : Kˣ) : K)) * (π : K) = (y : K) * (π : K) := by
      calc (x - (s : K) * ((π⁻¹ : Kˣ) : K)) * (π : K)
        _ = x * (π : K) - (s : K) * (((π⁻¹ : Kˣ) : K) * (π : K)) := by ring
        _ = x * (π : K) - (s : K) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = (π : K) * (y : K) := hyK
        _ = (y : K) * (π : K) := mul_comm _ _
    exact mul_right_cancel₀ π.ne_zero h1
  rw [hxe]; exact y.2

/-- Completeness and uniqueness of coset representatives of $\mathcal{O}_K$ in $K^+$:
for every $x \in K$, there exists a unique $n \in \mathbb{N}$ such that
$x - u(n) \in \mathcal{O}_K$. -/
theorem existsUnique_cosetRep_sub_mem_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (x : K) :
    ∃! n : ℕ, x - cosetRep p c ζ π n ∈ 𝒪[K] := by
  have hex_ball : ∃ k : ℕ, x ∈ valuationBall K (-(k : ℤ)) := by
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    · set v : ℤ := (normalizedValuation K (Units.mk0 x hx0)).toAdd
      refine ⟨(-v).toNat, ?_⟩
      rw [mem_valuationBall_iff]; right
      have hc0 := normalizedValuationWithZero_coe (Units.mk0 x hx0)
      rw [Units.val_mk0] at hc0
      rw [hc0, ← ofAdd_toAdd (normalizedValuation K (Units.mk0 x hx0)),
        ← WithZero.exp_eq_coe_ofAdd]
      exact WithZero.exp_le_exp.mpr (by omega)
  have hex : ∀ k : ℕ, ∀ y ∈ valuationBall K (-(k : ℤ)),
      ∃ n : ℕ, y - cosetRep p c ζ π n ∈ 𝒪[K] := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [Nat.cast_zero, neg_zero, valuationBall_zero] at hy
      exact ⟨0, by simpa using hy⟩
    | succ k ih =>
      intro y hy
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-((k + 1 : ℕ) : ℤ)),
        mem_smul_set] at hy
      rcases hy with ⟨z, hz, rfl⟩
      have hpow_step : ((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * ((π ^ k : Kˣ) : K) =
          ((π ^ (-1 : ℤ) : Kˣ) : K) := by
        rw [← Units.val_mul, ← zpow_natCast, ← zpow_add]
        congr 2; omega
      have hyπ : (((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) • z) * ((π ^ k : Kˣ) : K) ∈
          valuationBall K (-1) := by
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-1), mem_smul_set]
        refine ⟨z, hz, ?_⟩
        change ((π ^ (-1 : ℤ) : Kˣ) : K) * z =
          (((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * z) * ((π ^ k : Kˣ) : K)
        rw [mul_right_comm ((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) z, hpow_step]
      obtain ⟨d, hd_lt, hd_mem⟩ := exists_digitBlock_sub_mem_integer hζ hπ hyπ
      have hy' : (((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) • z) -
          digitBlock p c ζ π d * ((π ^ (-(k : ℤ)) : Kˣ) : K) ∈
          valuationBall K (-(k : ℤ)) := by
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(k : ℤ)), mem_smul_set]
        refine ⟨(((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) • z) * ((π ^ k : Kˣ) : K) -
          digitBlock p c ζ π d, hd_mem, ?_⟩
        change ((π ^ (-(k : ℤ)) : Kˣ) : K) *
            ((((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * z) * ((π ^ k : Kˣ) : K) -
              digitBlock p c ζ π d) =
          (((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * z) -
            digitBlock p c ζ π d * ((π ^ (-(k : ℤ)) : Kˣ) : K)
        have h1 : ((π ^ (-(k : ℤ)) : Kˣ) : K) *
            ((((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * z) * ((π ^ k : Kˣ) : K)) =
            ((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * z := by
          rw [mul_left_comm, ← Units.val_mul, ← zpow_natCast, ← zpow_add, neg_add_cancel,
            zpow_zero, Units.val_one, mul_one]
        calc ((π ^ (-(k : ℤ)) : Kˣ) : K) *
              ((((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * z) * ((π ^ k : Kˣ) : K) -
                digitBlock p c ζ π d)
          _ = ((π ^ (-(k : ℤ)) : Kˣ) : K) *
                ((((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * z) * ((π ^ k : Kˣ) : K)) -
                digitBlock p c ζ π d * ((π ^ (-(k : ℤ)) : Kˣ) : K) := by ring
          _ = ((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) * z -
                digitBlock p c ζ π d * ((π ^ (-(k : ℤ)) : Kˣ) : K) := by rw [h1]
      obtain ⟨s, hs⟩ := ih _ hy'
      have hd_rep : digitBlock p c ζ π d * ((π ^ (-(k : ℤ)) : Kˣ) : K) =
          cosetRep p c ζ π (d * (p ^ c) ^ k) := by
        have hmul := cosetRep_mul_pow_add p c hc ζ π d k 0
          (pow_pos (pow_pos (Fact.out : p.Prime).pos c) k)
        rw [add_zero, cosetRep_zero, add_zero, cosetRep_of_lt p c hc ζ π hd_lt] at hmul
        exact hmul.symm
      obtain ⟨n, hn⟩ := cosetRep_add_mem_range (hc := hc) ζ π (d * (p ^ c) ^ k) s
      refine ⟨n, ?_⟩
      have hdiff : (((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) • z) - cosetRep p c ζ π n =
          ((((π ^ (-((k + 1 : ℕ) : ℤ)) : Kˣ) : K) • z) -
            digitBlock p c ζ π d * ((π ^ (-(k : ℤ)) : Kˣ) : K)) - cosetRep p c ζ π s := by
        rw [← hn, hd_rep]; ring
      rw [hdiff]; exact hs
  rcases hex_ball with ⟨k, hk⟩
  obtain ⟨n, hn⟩ := hex k x hk
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  have hsub : cosetRep p c ζ π m - cosetRep p c ζ π n ∈ 𝒪[K] := by
    have : cosetRep p c ζ π m - cosetRep p c ζ π n =
        (x - cosetRep p c ζ π n) - (x - cosetRep p c ζ π m) := by ring
    rw [this]; exact sub_mem hn hm
  exact (cosetRep_sub_mem_integer_iff hζ hπ m n).mp hsub

/-- The unique index $n \in \mathbb{N}$ such that $x - u(n) \in \mathcal{O}_K$. -/
noncomputable def cosetIndex {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (x : K) : ℕ :=
  Classical.choose (existsUnique_cosetRep_sub_mem_integer hζ hπ x)

theorem sub_cosetRep_cosetIndex_mem_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (x : K) :
    x - cosetRep p c ζ π (cosetIndex hζ hπ x) ∈ 𝒪[K] :=
  (Classical.choose_spec (existsUnique_cosetRep_sub_mem_integer hζ hπ x)).1

theorem cosetIndex_eq_of_sub_mem_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {x : K} {n : ℕ} (hn : x - cosetRep p c ζ π n ∈ 𝒪[K]) :
    cosetIndex hζ hπ x = n :=
  ((Classical.choose_spec (existsUnique_cosetRep_sub_mem_integer hζ hπ x)).2 n hn).symm

@[simp, grind =]
theorem cosetIndex_cosetRep {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (n : ℕ) :
    cosetIndex hζ hπ (cosetRep p c ζ π n) = n :=
  cosetIndex_eq_of_sub_mem_integer hζ hπ (by simp)

@[simp, grind =]
theorem cosetIndex_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    cosetIndex hζ hπ 0 = 0 :=
  cosetIndex_eq_of_sub_mem_integer hζ hπ (by simp)

/-- Every $x \in K$ lies in $u(\mathrm{cosetIndex}(x)) + \mathcal{O}_K$. -/
theorem mem_vadd_integer_cosetIndex {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (x : K) :
    x ∈ cosetRep p c ζ π (cosetIndex hζ hπ x) +ᵥ (𝒪[K] : Set K) := by
  rw [Set.mem_vadd_set]
  exact ⟨x - cosetRep p c ζ π (cosetIndex hζ hπ x),
    sub_cosetRep_cosetIndex_mem_integer hζ hπ x, add_sub_cancel _ _⟩

end CosetRepresentatives

end Papers.arxiv_2110_11243
