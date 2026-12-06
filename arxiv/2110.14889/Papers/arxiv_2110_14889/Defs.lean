module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889 (v3),
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Projective Spaces and $(m, \varepsilon)$-Kakeya Sets over $\mathbb{Z}/N\mathbb{Z}$

Core geometric definitions from Section 1 of Manik Dhar, *"The Kakeya Set Conjecture for
$\mathbb{Z}/N\mathbb{Z}$ for general $N$"* (`arXiv:2110.14889v3`):

- Unimodular vectors in $(\mathbb{Z}/N\mathbb{Z})^n$ and the projective space
  $\mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ modulo $(\mathbb{Z}/N\mathbb{Z})^\times$.
- Equivalence between unimodularity modulo each prime-power factor $p_i^{k_i} \parallel N$ and
  generating the unit ideal in $\mathbb{Z}/N\mathbb{Z}$, invariance under
  $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$, modular reduction of projective directions, and
  transitivity of $\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$ on
  $\mathbb{P}(\mathbb{Z}/p^k\mathbb{Z})^{n-1}$.
- Affine lines, projective lines, $m$-rich lines, $(m, \varepsilon)$-Kakeya sets, Kakeya sets, and
  the Hickman--Wright Kakeya set conjecture over $\mathbb{Z}/N\mathbb{Z}$.

## Main declarations

- `IsUnimodular`, `UnimodularVec`, `unitMulSetoid`, `ProjectiveSpaceZMod`
- `ProjectiveSpaceZMod.rep`, `ProjectiveSpaceZMod.glAct`, `ProjectiveSpaceZMod.cast`,
  `ProjectiveSpaceZMod.glAct_primePow_transitive`
- `affineLine`, `projectiveLine`, `card_projectiveLine`
- `IsRichLine`, `richDirections`, `IsMEpsKakeya`, `IsKakeya`, `isKakeya_iff_isMEpsKakeya`
- `KakeyaConjectureZMod`

## Source correspondence

- Definition 1.1 (`body.tex:4-6`): `IsUnimodular`, `ProjectiveSpaceZMod`
- Definition 1.2 (`body.tex:12-14`): `IsRichLine`
- Definition 1.3 (`body.tex:18-22`): `IsMEpsKakeya`, `IsKakeya`, `isKakeya_iff_isMEpsKakeya`
- Conjecture 1.4 (`body.tex:26-29`): `KakeyaConjectureZMod`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14889

open Finset Matrix

/-- A vector $u \in (\mathbb{Z}/N\mathbb{Z})^n$ (with $1 \le N$) is unimodular if for every prime
$p \mid N$, its reduction modulo $p^{v_p(N)}$ has at least one unit coordinate. -/
@[nolint defsWithUnderscore]
def IsUnimodular (N n : ℕ) (u : Fin n → ZMod N) : Prop :=
  1 ≤ N ∧ ∀ p ∈ N.primeFactors,
    ∃ i : Fin n, IsUnit (ZMod.castHom (Nat.ordProj_dvd N p)
      (ZMod (p ^ N.factorization p)) (u i))

theorem isUnimodular_def (N n : ℕ) (u : Fin n → ZMod N) :
    IsUnimodular N n u = (1 ≤ N ∧ ∀ p ∈ N.primeFactors,
      ∃ i : Fin n, IsUnit (ZMod.castHom (Nat.ordProj_dvd N p)
        (ZMod (p ^ N.factorization p)) (u i))) := by
  rfl

/-- Subtype of unimodular vectors in $(\mathbb{Z}/N\mathbb{Z})^n$. -/
@[nolint defsWithUnderscore]
abbrev UnimodularVec (N n : ℕ) := {u : Fin n → ZMod N // IsUnimodular N n u}

private lemma isUnit_castHom_self_eq {N M : ℕ} (hdiv : M ∣ N) (heq : M = N) (x : ZMod N) :
    IsUnit (ZMod.castHom hdiv (ZMod M) x) ↔ IsUnit x := by
  subst heq
  simp

private lemma isUnit_mul_unit_left {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    IsUnit ((u : R) * x) ↔ IsUnit x := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨u⁻¹ * w, ?_⟩
    calc
      ((u⁻¹ * w : Rˣ) : R) = (u⁻¹ : Rˣ) * (w : R) := rfl
      _ = (u⁻¹ : Rˣ) * ((u : R) * x) := by rw [hw]
      _ = ((u⁻¹ * u : Rˣ) : R) * x := by simp
      _ = x := by simp
  · exact fun hx ↦ u.isUnit.mul hx

/-- Scalar multiplication by $(\mathbb{Z}/N\mathbb{Z})^\times$ preserves unimodularity. -/
theorem isUnimodular_units_smul {N n : ℕ} (c : (ZMod N)ˣ) {u : Fin n → ZMod N} :
    IsUnimodular N n (c • u) ↔ IsUnimodular N n u := by
  rw [isUnimodular_def, isUnimodular_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ exists_congr fun i ↦ ?_
  let φ := ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (p ^ N.factorization p))
  let cu : (ZMod (p ^ N.factorization p))ˣ := Units.map φ.toMonoidHom c
  have hmap : φ ((c • u) i) = (cu : ZMod (p ^ N.factorization p)) * φ (u i) := by
    change φ ((c : ZMod N) * u i) = _
    exact map_mul φ (c : ZMod N) (u i)
  change IsUnit (φ ((c • u) i)) ↔ IsUnit (φ (u i))
  rw [hmap]
  exact isUnit_mul_unit_left cu (φ (u i))

/-- Over a prime power $p^k$ ($1 \le k$), unimodularity is having at least one unit coordinate. -/
theorem isUnimodular_primePow_iff {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (u : Fin n → ZMod (p ^ k)) :
    IsUnimodular (p ^ k) n u ↔ ∃ i : Fin n, IsUnit (u i) := by
  have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have hfac : p ^ (p ^ k).factorization p = p ^ k := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  rw [isUnimodular_def]
  simp only [hpos, true_and, hpf, mem_singleton, forall_eq]
  exact exists_congr fun i ↦ isUnit_castHom_self_eq (Nat.ordProj_dvd (p ^ k) p) hfac (u i)

/-- Standard basis vectors are unimodular for $1 \le N$. -/
theorem isUnimodular_single {N n : ℕ} (hN : 1 ≤ N) (i : Fin n) :
    IsUnimodular N n (Pi.single i 1) := by
  refine ⟨hN, fun p _ ↦ ⟨i, ?_⟩⟩
  rw [Pi.single_eq_same, map_one]
  exact isUnit_one

/-- For $1 \le N$, unimodularity is equivalent to the coordinates generating the unit ideal in
$\mathbb{Z}/N\mathbb{Z}$. -/
theorem isUnimodular_iff_ideal_span_eq_top {N n : ℕ} (hN : 1 ≤ N) (u : Fin n → ZMod N) :
    IsUnimodular N n u ↔ Ideal.span (Set.range u) = ⊤ := by
  have : NeZero N := ⟨by omega⟩
  rw [isUnimodular_def, Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨_, hu⟩
    have hcop : ∀ p ∈ N.primeFactors, ¬ ∀ i : Fin n, p ∣ (u i).val := by
      intro p hp hall
      obtain ⟨i, hi⟩ := hu p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hfac1 : 1 ≤ N.factorization p := Nat.Prime.factorization_pos_of_dvd hprime (by omega)
        (Nat.dvd_of_mem_primeFactors hp)
      have : NeZero (p ^ N.factorization p) := ⟨Nat.ne_of_gt (Nat.pow_pos hprime.pos)⟩
      let M := p ^ N.factorization p
      let φ : ZMod N →+* ZMod M := ZMod.castHom (Nat.ordProj_dvd N p) (ZMod M)
      have hφ_eq : φ (u i) = ((u i).val : ZMod M) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (u i)]
        exact map_natCast φ (u i).val
      change IsUnit (φ (u i)) at hi
      rw [hφ_eq, ZMod.isUnit_iff_coprime] at hi
      have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega)
      exact hprime.not_dvd_one (hi ▸ Nat.dvd_gcd (hall i) hp_dvd_M)
    let g : ℕ := Finset.univ.gcd fun i : Fin n ↦ (u i).val
    have hgN : Nat.Coprime g N := by
      refine Nat.coprime_of_dvd fun p hp hpg hpN ↦ ?_
      have hpmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩
      exact hcop p hpmem fun i ↦ hpg.trans (Finset.gcd_dvd (Finset.mem_univ i))
    have hmem : ∀ S : Finset (Fin n),
        ((S.gcd fun i ↦ (u i).val : ℕ) : ZMod N) ∈
          Submodule.span (ZMod N) (Set.range u) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.gcd_insert]
        let A := (u a).val
        let B := s.gcd fun i ↦ (u i).val
        change ((Nat.gcd A B : ℕ) : ZMod N) ∈ _
        have hbez := Nat.gcd_eq_gcd_ab A B
        have hbezZ : ((Nat.gcd A B : ℕ) : ZMod N) =
            (A.gcdA B : ZMod N) * u a + (A.gcdB B : ZMod N) * (B : ZMod N) := by
          have := congrArg (Int.cast : ℤ → ZMod N) hbez
          simpa [A, ZMod.natCast_zmod_val, mul_comm] using this
        rw [hbezZ]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
          (Submodule.smul_mem _ _ ih)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hmem Finset.univ)
    obtain ⟨gu, hgu⟩ := (ZMod.isUnit_iff_coprime g N).mpr hgN
    refine ⟨fun i ↦ (gu⁻¹ : (ZMod N)ˣ) * c i, ?_⟩
    calc
      ∑ i : Fin n, ((gu⁻¹ : (ZMod N)ˣ) * c i) * u i
        = (gu⁻¹ : (ZMod N)ˣ) * ∑ i : Fin n, c i * u i := by simp [Finset.mul_sum, mul_assoc]
      _ = (gu⁻¹ : (ZMod N)ˣ) * (g : ZMod N) := by rw [hc]
      _ = (gu⁻¹ : (ZMod N)ˣ) * (gu : ZMod N) := by rw [hgu]
      _ = 1 := Units.inv_mul gu
  · rintro ⟨c, hc⟩
    refine ⟨hN, fun p hp ↦ ?_⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfac1 : 1 ≤ N.factorization p := Nat.Prime.factorization_pos_of_dvd hprime (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
    have : Fact p.Prime := ⟨hprime⟩
    let M := p ^ N.factorization p
    have : NeZero M := ⟨Nat.ne_of_gt (Nat.pow_pos hprime.pos)⟩
    let φ : ZMod N →+* ZMod M := ZMod.castHom (Nat.ordProj_dvd N p) (ZMod M)
    let ψ : ZMod M →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
    have hsum1 : ∑ i : Fin n, ψ (φ (c i)) * ψ (φ (u i)) = 1 := by
      have := congrArg (ψ.comp φ) hc
      simpa [map_sum, map_mul, map_one] using this
    by_contra! hall
    have hzero : ∀ i : Fin n, ψ (φ (u i)) = 0 := by
      intro i
      have hnotunit : ¬ IsUnit (((φ (u i)).val : ℕ) : ZMod M) := by
        rw [ZMod.natCast_zmod_val]
        exact hall i
      rw [ZMod.isUnit_iff_coprime] at hnotunit
      have hdvd_p : p ∣ (φ (u i)).val :=
        hprime.dvd_iff_not_coprime.mpr fun hcp ↦ hnotunit (hcp.symm.pow_right _)
      have hψ_val : ψ (φ (u i)) = ((φ (u i)).val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (φ (u i))]
        exact map_natCast ψ (φ (u i)).val
      rw [hψ_val, ZMod.natCast_eq_zero_iff]
      exact hdvd_p
    simp only [hzero, mul_zero, sum_const_zero] at hsum1
    exact zero_ne_one hsum1

/-- Modular reduction preserves unimodularity when $1 \le N$ and $N \mid M$ ($1 \le M$). -/
theorem IsUnimodular.cast {M N n : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hdiv : N ∣ M)
    {u : Fin n → ZMod M} (hu : IsUnimodular M n u) :
    IsUnimodular N n (fun i ↦ ZMod.castHom hdiv (ZMod N) (u i)) := by
  rw [isUnimodular_iff_ideal_span_eq_top hM, Ideal.eq_top_iff_one,
    Ideal.mem_span_range_iff_exists_fun] at hu
  rw [isUnimodular_iff_ideal_span_eq_top hN, Ideal.eq_top_iff_one,
    Ideal.mem_span_range_iff_exists_fun]
  obtain ⟨c, hc⟩ := hu
  let φ := ZMod.castHom hdiv (ZMod N)
  refine ⟨fun i ↦ φ (c i), ?_⟩
  have hmap := congrArg φ hc
  simpa [φ, map_sum, map_mul, map_one] using hmap

/-- Left multiplication by $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ preserves unimodularity. -/
theorem isUnimodular_mulVec_gl {N n : ℕ} (W : Matrix.GeneralLinearGroup (Fin n) (ZMod N))
    {u : Fin n → ZMod N} :
    IsUnimodular N n (W.val.mulVec u) ↔ IsUnimodular N n u := by
  by_cases hN : 1 ≤ N
  · rw [isUnimodular_iff_ideal_span_eq_top hN, isUnimodular_iff_ideal_span_eq_top hN,
      Ideal.eq_top_iff_one, Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun,
      Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun j ↦ ∑ i : Fin n, c i * W.val i j, ?_⟩
      calc
        ∑ j : Fin n, (∑ i : Fin n, c i * W.val i j) * u j
          = ∑ i : Fin n, c i * ∑ j : Fin n, W.val i j * u j := by
              simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
        _ = ∑ i : Fin n, c i * W.val.mulVec u i := rfl
        _ = 1 := hc
    · rintro ⟨c, hc⟩
      refine ⟨fun j ↦ ∑ i : Fin n, c i * (W⁻¹).val i j, ?_⟩
      calc
        ∑ j : Fin n, (∑ i : Fin n, c i * (W⁻¹).val i j) * W.val.mulVec u j
          = ∑ i : Fin n, c i * ∑ j : Fin n, (W⁻¹).val i j * W.val.mulVec u j := by
              simp only [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ i : Fin n, c i * (((W⁻¹).val.mulVec (W.val.mulVec u)) i) := rfl
        _ = ∑ i : Fin n, c i * (((W⁻¹.val * W.val).mulVec u) i) := by
              simp only [Matrix.mulVec_mulVec]
        _ = ∑ i : Fin n, c i * u i := by simp
        _ = 1 := hc
  · simp [isUnimodular_def, hN]

/-- Equivalence relation identifying unimodular vectors up to scalar multiples in
$(\mathbb{Z}/N\mathbb{Z})^\times$. -/
@[nolint defsWithUnderscore]
def unitMulSetoid (N n : ℕ) : Setoid (UnimodularVec N n) where
  r u v := ∃ c : (ZMod N)ˣ, c • u.1 = v.1
  iseqv :=
    { refl := fun u ↦ ⟨1, one_smul _ _⟩
      symm := fun ⟨c, hc⟩ ↦ ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₂ * c₁, by rw [mul_smul, h₁, h₂]⟩ }

/-- The projective space $\mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ of unimodular vectors in
$(\mathbb{Z}/N\mathbb{Z})^n$ modulo unit scalar multiples (Definition 1.1). -/
@[nolint defsWithUnderscore]
abbrev ProjectiveSpaceZMod (N n : ℕ) := Quotient (unitMulSetoid N n)

@[nolint defsWithUnderscore]
noncomputable instance instFintypeProjectiveSpaceZMod (N n : ℕ) [NeZero N] :
    Fintype (ProjectiveSpaceZMod N n) := by
  classical
  exact Quotient.fintype (unitMulSetoid N n)

@[nolint defsWithUnderscore]
noncomputable instance instDecidableEqProjectiveSpaceZMod (N n : ℕ) :
    DecidableEq (ProjectiveSpaceZMod N n) := by
  classical
  exact inferInstance

namespace ProjectiveSpaceZMod

/-- Canonical constructor of an element of $\mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ from a
unimodular vector. -/
@[nolint defsWithUnderscore]
def mk {N n : ℕ} (u : Fin n → ZMod N) (hu : IsUnimodular N n u) : ProjectiveSpaceZMod N n :=
  Quotient.mk (unitMulSetoid N n) ⟨u, hu⟩

/-- Equality of projective classes in terms of unit scalar multiples. -/
theorem mk_eq_mk_iff {N n : ℕ} {u v : Fin n → ZMod N}
    (hu : IsUnimodular N n u) (hv : IsUnimodular N n v) :
    mk u hu = mk v hv ↔ ∃ c : (ZMod N)ˣ, c • u = v :=
  Quotient.eq

/-- Chosen representative vector in $(\mathbb{Z}/N\mathbb{Z})^n$ for a projective direction. -/
@[nolint defsWithUnderscore]
noncomputable def rep {N n : ℕ} (d : ProjectiveSpaceZMod N n) : Fin n → ZMod N :=
  d.out.1

/-- The chosen representative vector is unimodular. -/
theorem rep_isUnimodular {N n : ℕ} (d : ProjectiveSpaceZMod N n) :
    IsUnimodular N n d.rep :=
  d.out.2

/-- Forming the projective class of `d.rep` recovers `d`. -/
@[simp]
theorem mk_rep {N n : ℕ} (d : ProjectiveSpaceZMod N n) :
    mk d.rep d.rep_isUnimodular = d := by
  exact Quotient.out_eq d

/-- Scalar multiplication by a unit does not change the projective class. -/
theorem mk_units_smul {N n : ℕ} (c : (ZMod N)ˣ) (u : Fin n → ZMod N) (hu : IsUnimodular N n u) :
    mk (c • u) ((isUnimodular_units_smul c).mpr hu) = mk u hu :=
  Quotient.sound ⟨c⁻¹, inv_smul_smul c u⟩

/-- Any unimodular representative of `d` differs from `d.rep` by a unit scalar multiple. -/
theorem exists_units_smul_rep {N n : ℕ} {u : Fin n → ZMod N} (hu : IsUnimodular N n u)
    {d : ProjectiveSpaceZMod N n} (hd : mk u hu = d) :
    ∃ c : (ZMod N)ˣ, c • d.rep = u := by
  rw [← mk_rep d, mk_eq_mk_iff] at hd
  obtain ⟨c, hc⟩ := hd
  exact ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩

/-- $\mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ is nonempty whenever $1 \le N$ and $1 \le n$. -/
theorem nonempty_of_pos {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Nonempty (ProjectiveSpaceZMod N n) :=
  ⟨mk (Pi.single ⟨0, hn⟩ 1) (isUnimodular_single hN ⟨0, hn⟩)⟩

/-- For $n = 1$ and $1 \le N$, $\mathbb{P}(\mathbb{Z}/N\mathbb{Z})^0$ has cardinality $1$. -/
theorem card_dim_one {N : ℕ} [NeZero N] :
    Fintype.card (ProjectiveSpaceZMod N 1) = 1 := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  let d₀ : ProjectiveSpaceZMod N 1 := mk (Pi.single 0 1) (isUnimodular_single hN 0)
  have hall : ∀ d : ProjectiveSpaceZMod N 1, d = d₀ := by
    intro d
    refine Quotient.inductionOn d fun ⟨u, hu⟩ ↦ ?_
    have hspan := (isUnimodular_iff_ideal_span_eq_top hN u).mp hu
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hspan
    obtain ⟨c, hc⟩ := hspan
    rw [Fin.sum_univ_one] at hc
    let cu : (ZMod N)ˣ := ⟨u 0, c 0, by rw [mul_comm, hc], hc⟩
    refine (mk_eq_mk_iff hu (isUnimodular_single hN 0)).mpr ⟨cu⁻¹, ?_⟩
    ext i
    rw [Fin.eq_zero i]
    change (cu⁻¹ : (ZMod N)ˣ) * (cu : ZMod N) = 1
    exact Units.inv_mul cu
  let uInst : Unique (ProjectiveSpaceZMod N 1) :=
    { default := d₀
      uniq := hall }
  exact @Fintype.card_unique _ uInst _

/-- Modular reduction map $\mathbb{P}(\mathbb{Z}/M\mathbb{Z})^{n-1} \to
\mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ for $N \mid M$ ($1 \le N, 1 \le M$). -/
@[nolint defsWithUnderscore]
def cast {M N n : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hdiv : N ∣ M) :
    ProjectiveSpaceZMod M n → ProjectiveSpaceZMod N n :=
  Quotient.lift
    (fun u : UnimodularVec M n ↦
      mk (fun i ↦ ZMod.castHom hdiv (ZMod N) (u.1 i)) (u.2.cast hM hN hdiv))
    (fun u v ⟨c, hc⟩ ↦ Quotient.sound
      ⟨Units.map (ZMod.castHom hdiv (ZMod N)).toMonoidHom c, by
        ext i
        have hi := congrFun hc i
        change (ZMod.castHom hdiv (ZMod N) (c : ZMod M)) *
          ZMod.castHom hdiv (ZMod N) (u.1 i) = ZMod.castHom hdiv (ZMod N) (v.1 i)
        rw [← map_mul, ← hi]
        rfl⟩)

@[simp]
theorem cast_mk {M N n : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hdiv : N ∣ M)
    (u : Fin n → ZMod M) (hu : IsUnimodular M n u) :
    cast hM hN hdiv (mk u hu) =
      mk (fun i ↦ ZMod.castHom hdiv (ZMod N) (u i)) (hu.cast hM hN hdiv) := by
  rfl

/-- Left action of $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ on
$\mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$. -/
@[nolint defsWithUnderscore]
def glAct {N n : ℕ} (W : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) :
    ProjectiveSpaceZMod N n → ProjectiveSpaceZMod N n :=
  Quotient.lift
    (fun u : UnimodularVec N n ↦
      mk (W.val.mulVec u.1) ((isUnimodular_mulVec_gl W).mpr u.2))
    (fun u v ⟨c, hc⟩ ↦ Quotient.sound ⟨c, by
      dsimp only
      rw [← hc, Matrix.mulVec_smul]⟩)

@[simp]
theorem glAct_mk {N n : ℕ} (W : Matrix.GeneralLinearGroup (Fin n) (ZMod N))
    (u : Fin n → ZMod N) (hu : IsUnimodular N n u) :
    glAct W (mk u hu) = mk (W.val.mulVec u) ((isUnimodular_mulVec_gl W).mpr hu) := by
  rfl

@[simp]
theorem glAct_one {N n : ℕ} (d : ProjectiveSpaceZMod N n) :
    glAct (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) d = d := by
  refine Quotient.inductionOn d fun ⟨u, hu⟩ ↦ ?_
  change glAct 1 (mk u hu) = mk u hu
  rw [glAct_mk]
  simp

@[simp]
theorem glAct_mul {N n : ℕ} (W₁ W₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod N))
    (d : ProjectiveSpaceZMod N n) :
    glAct (W₁ * W₂) d = glAct W₁ (glAct W₂ d) := by
  refine Quotient.inductionOn d fun ⟨u, hu⟩ ↦ ?_
  change glAct (W₁ * W₂) (mk u hu) = glAct W₁ (glAct W₂ (mk u hu))
  simp [Matrix.mulVec_mulVec]

/-- Over a prime power $p^k$ ($1 \le k$), $\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$ acts
transitively on $\mathbb{P}(\mathbb{Z}/p^k\mathbb{Z})^{n-1}$. -/
theorem glAct_primePow_transitive {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (d₁ d₂ : ProjectiveSpaceZMod (p ^ k) n) :
    ∃ W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)), glAct W d₁ = d₂ := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  obtain ⟨u₁, hu₁⟩ := Quotient.exists_rep d₁
  obtain ⟨i₁, _⟩ := (isUnimodular_primePow_iff hp hk u₁.1).mp u₁.2
  have hn : 0 < n := Fin.pos i₁
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : ProjectiveSpaceZMod (p ^ k) n := mk (Pi.single i0 1) (isUnimodular_single hpos i0)
  have hbase : ∀ d : ProjectiveSpaceZMod (p ^ k) n,
      ∃ W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)), glAct W e0 = d := by
    intro d
    refine Quotient.inductionOn d fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := (isUnimodular_primePow_iff hp hk u).mp hu
    obtain ⟨c, hc⟩ := hi₀
    let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i₀
    let P : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) :=
      Matrix.of fun i j ↦ if σ i = j then 1 else 0
    have hPP : P * P = 1 := by
      ext i j
      simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · have hself : σ (σ i) = i := Equiv.swap_apply_self i0 i₀ i
        by_cases hij : i = j
        · subst hij
          simp [hself]
        · have hne : σ (σ i) ≠ j := by rwa [hself]
          simp [hne, hij]
      · intro m _ hm
        simp [Ne.symm hm]
      · intro hi
        exact absurd (Finset.mem_univ (σ i)) hi
    let Nmat : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) :=
      Matrix.of fun i j ↦
        if i ≠ i0 ∧ j = i0 then (c⁻¹ : (ZMod (p ^ k))ˣ) * u (σ i) else 0
    have hNsq : Nmat * Nmat = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Nmat, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = i0 <;> simp [hm]
    let T : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) := 1 + Nmat
    let Tinv : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) := 1 - Nmat
    have hTTinv : T * Tinv = 1 := by
      calc
        (1 + Nmat) * (1 - Nmat) = 1 - Nmat * Nmat := by noncomm_ring
        _ = 1 := by rw [hNsq, sub_zero]
    have hTinvT : Tinv * T = 1 := by
      calc
        (1 - Nmat) * (1 + Nmat) = 1 - Nmat * Nmat := by noncomm_ring
        _ = 1 := by rw [hNsq, sub_zero]
    let W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)) :=
      { val := P * T
        inv := Tinv * P
        val_inv := by
          calc
            (P * T) * (Tinv * P) = P * (T * Tinv) * P := by simp [Matrix.mul_assoc]
            _ = P * P := by rw [hTTinv, Matrix.mul_one]
            _ = 1 := hPP
        inv_val := by
          calc
            (Tinv * P) * (P * T) = Tinv * (P * P) * T := by simp [Matrix.mul_assoc]
            _ = Tinv * T := by rw [hPP, Matrix.mul_one]
            _ = 1 := hTinvT }
    refine ⟨W, ?_⟩
    change glAct W (mk (Pi.single i0 1) _) = mk u hu
    rw [glAct_mk]
    have hTmul : T.mulVec (Pi.single i0 1) =
        fun r ↦ (c⁻¹ : (ZMod (p ^ k))ˣ) * u (σ r) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, T, Nmat, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
      · by_cases hri0 : r = i0
        · subst hri0
          have hσi0 : σ i0 = i₀ := Equiv.swap_apply_left i0 i₀
          simp [hσi0, ← hc]
        · simp [hri0]
      · intro j _ hji0
        simp [Pi.single_eq_of_ne hji0]
    have hvec : W.val.mulVec (Pi.single i0 1) = (c⁻¹ : (ZMod (p ^ k))ˣ) • u := by
      change (P * T).mulVec (Pi.single i0 1) = _
      rw [← Matrix.mulVec_mulVec, hTmul]
      ext m
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Pi.smul_apply, Units.smul_def,
        smul_eq_mul]
      rw [Finset.sum_eq_single_of_mem (σ m) (Finset.mem_univ (σ m))]
      · have hself : σ (σ m) = m := Equiv.swap_apply_self i0 i₀ m
        simp [hself]
      · intro j _ hjm
        simp [Ne.symm hjm]
    refine Quotient.sound ⟨c, ?_⟩
    dsimp only
    rw [hvec, smul_inv_smul]
  obtain ⟨W₁, hW₁⟩ := hbase d₁
  obtain ⟨W₂, hW₂⟩ := hbase d₂
  refine ⟨W₂ * W₁⁻¹, ?_⟩
  rw [← hW₁, ← glAct_mul, mul_assoc, inv_mul_cancel, mul_one, hW₂]

end ProjectiveSpaceZMod

/-- The affine line $\{a + \lambda u \mid \lambda \in \mathbb{Z}/N\mathbb{Z}\}$ in
$(\mathbb{Z}/N\mathbb{Z})^n$. -/
@[nolint defsWithUnderscore]
noncomputable def affineLine {N n : ℕ} [NeZero N] (a u : Fin n → ZMod N) :
    Finset (Fin n → ZMod N) :=
  Finset.univ.image fun lam : ZMod N ↦ a + lam • u

theorem affineLine_def {N n : ℕ} [NeZero N] (a u : Fin n → ZMod N) :
    affineLine a u = Finset.univ.image fun lam : ZMod N ↦ a + lam • u := by
  rfl

@[simp]
theorem mem_affineLine_iff {N n : ℕ} [NeZero N] {a u x : Fin n → ZMod N} :
    x ∈ affineLine a u ↔ ∃ lam : ZMod N, a + lam • u = x := by
  simp [affineLine]

/-- Scalar multiplication by a unit preserves `affineLine`. -/
theorem affineLine_units_smul {N n : ℕ} [NeZero N] (a : Fin n → ZMod N) (c : (ZMod N)ˣ)
    (u : Fin n → ZMod N) :
    affineLine a (c • u) = affineLine a u := by
  ext x
  simp only [mem_affineLine_iff]
  constructor
  · rintro ⟨lam, rfl⟩
    exact ⟨lam * (c : ZMod N), by rw [mul_smul, Units.smul_def]⟩
  · rintro ⟨lam, rfl⟩
    refine ⟨lam * (c⁻¹ : (ZMod N)ˣ), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [mul_assoc, Units.inv_mul_cancel_left]

/-- The line in $(\mathbb{Z}/N\mathbb{Z})^n$ through $a$ in projective direction
$d \in \mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def projectiveLine {N n : ℕ} [NeZero N] (a : Fin n → ZMod N)
    (d : ProjectiveSpaceZMod N n) : Finset (Fin n → ZMod N) :=
  affineLine a d.rep

theorem projectiveLine_def {N n : ℕ} [NeZero N] (a : Fin n → ZMod N)
    (d : ProjectiveSpaceZMod N n) :
    projectiveLine a d = affineLine a d.rep := by
  rfl

/-- `projectiveLine` depends only on the projective class `mk u hu`. -/
@[simp]
theorem projectiveLine_mk {N n : ℕ} [NeZero N] (a u : Fin n → ZMod N) (hu : IsUnimodular N n u) :
    projectiveLine a (ProjectiveSpaceZMod.mk u hu) = affineLine a u := by
  obtain ⟨c, hc⟩ := ProjectiveSpaceZMod.exists_units_smul_rep hu rfl
  rw [projectiveLine_def, ← affineLine_units_smul a c, hc]

/-- Image of a projective line under $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$. -/
theorem projectiveLine_glAct {N n : ℕ} [NeZero N]
    (W : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (a : Fin n → ZMod N)
    (d : ProjectiveSpaceZMod N n) :
    projectiveLine (W.val.mulVec a) (ProjectiveSpaceZMod.glAct W d) =
      (projectiveLine a d).image W.val.mulVec := by
  refine Quotient.inductionOn d fun ⟨u, hu⟩ ↦ ?_
  change projectiveLine (W.val.mulVec a)
    (ProjectiveSpaceZMod.glAct W (ProjectiveSpaceZMod.mk u hu)) =
    (projectiveLine a (ProjectiveSpaceZMod.mk u hu)).image W.val.mulVec
  rw [ProjectiveSpaceZMod.glAct_mk, projectiveLine_mk, projectiveLine_mk]
  ext x
  simp only [mem_image, mem_affineLine_iff]
  constructor
  · rintro ⟨lam, rfl⟩
    refine ⟨a + lam • u, ⟨lam, rfl⟩, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  · rintro ⟨y, ⟨lam, rfl⟩, rfl⟩
    exact ⟨lam, by rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩

/-- Every projective line in $(\mathbb{Z}/N\mathbb{Z})^n$ ($1 \le N$) has cardinality $N$. -/
theorem card_projectiveLine {N n : ℕ} [NeZero N] (a : Fin n → ZMod N)
    (d : ProjectiveSpaceZMod N n) :
    (projectiveLine a d).card = N := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  rw [projectiveLine_def, affineLine_def, card_image_of_injective]
  · exact ZMod.card N
  · intro lam₁ lam₂ h
    have hdiff : ∀ i : Fin n, (lam₁ - lam₂) * d.rep i = 0 := by
      intro i
      have hi := add_left_cancel (congrFun h i)
      change lam₁ * d.rep i = lam₂ * d.rep i at hi
      rw [sub_mul, hi, sub_self]
    have htop := (isUnimodular_iff_ideal_span_eq_top hN d.rep).mp d.rep_isUnimodular
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at htop
    obtain ⟨c, hc⟩ := htop
    have hmul : (lam₁ - lam₂) = 0 := by
      calc
        lam₁ - lam₂ = (lam₁ - lam₂) * 1 := (mul_one _).symm
        _ = (lam₁ - lam₂) * ∑ i : Fin n, c i * d.rep i := by rw [hc]
        _ = ∑ i : Fin n, c i * ((lam₁ - lam₂) * d.rep i) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by simp [hdiff]
    exact sub_eq_zero.mp hmul

/-- A subset $L \subseteq (\mathbb{Z}/N\mathbb{Z})^n$ is $m$-rich with respect to $S$ if
$|S \cap L| \ge m$ (Definition 1.2). -/
@[nolint defsWithUnderscore]
def IsRichLine (N n m : ℕ) (S L : Finset (Fin n → ZMod N)) : Prop :=
  m ≤ (S ∩ L).card

@[simp]
theorem isRichLine_iff {N n m : ℕ} {S L : Finset (Fin n → ZMod N)} :
    IsRichLine N n m S L ↔ m ≤ (S ∩ L).card := by
  rfl

/-- The set of directions $d \in \mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ possessing an $m$-rich
line with respect to $S$. -/
@[nolint defsWithUnderscore]
noncomputable def richDirections (N n m : ℕ) [NeZero N] (S : Finset (Fin n → ZMod N)) :
    Finset (ProjectiveSpaceZMod N n) := by
  classical
  exact Finset.univ.filter fun d ↦ ∃ a : Fin n → ZMod N, IsRichLine N n m S (projectiveLine a d)

@[simp]
theorem mem_richDirections_iff {N n m : ℕ} [NeZero N] {S : Finset (Fin n → ZMod N)}
    {d : ProjectiveSpaceZMod N n} :
    d ∈ richDirections N n m S ↔ ∃ a : Fin n → ZMod N, IsRichLine N n m S (projectiveLine a d) := by
  classical
  simp [richDirections]

/-- Action of $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ on `richDirections`. -/
theorem richDirections_image_gl {N n m : ℕ} [NeZero N]
    (W : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (S : Finset (Fin n → ZMod N)) :
    richDirections N n m (S.image W.val.mulVec) =
      (richDirections N n m S).image (ProjectiveSpaceZMod.glAct W) := by
  have hinj : Function.Injective W.val.mulVec := by
    intro x y h
    calc
      x = (W⁻¹.val * W.val).mulVec x := by simp
      _ = W⁻¹.val.mulVec (W.val.mulVec x) := (Matrix.mulVec_mulVec x _ _).symm
      _ = W⁻¹.val.mulVec (W.val.mulVec y) := by rw [h]
      _ = (W⁻¹.val * W.val).mulVec y := Matrix.mulVec_mulVec y _ _
      _ = y := by simp
  ext d'
  simp only [mem_richDirections_iff, mem_image]
  constructor
  · rintro ⟨a', ha'⟩
    refine ⟨ProjectiveSpaceZMod.glAct W⁻¹ d', ⟨W⁻¹.val.mulVec a', ?_⟩, ?_⟩
    · rw [isRichLine_iff] at ha' ⊢
      have hmulW : (W.val * W⁻¹.val).mulVec a' = a' := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
      have himg : (S ∩ projectiveLine (W⁻¹.val.mulVec a')
          (ProjectiveSpaceZMod.glAct W⁻¹ d')).image W.val.mulVec =
          S.image W.val.mulVec ∩ projectiveLine a' d' := by
        rw [Finset.image_inter _ _ hinj, ← projectiveLine_glAct,
          ← ProjectiveSpaceZMod.glAct_mul, mul_inv_cancel, ProjectiveSpaceZMod.glAct_one,
          Matrix.mulVec_mulVec, hmulW]
      rw [← Finset.card_image_of_injective _ hinj, himg]
      exact ha'
    · rw [← ProjectiveSpaceZMod.glAct_mul, mul_inv_cancel, ProjectiveSpaceZMod.glAct_one]
  · rintro ⟨d, ⟨a, ha⟩, rfl⟩
    refine ⟨W.val.mulVec a, ?_⟩
    rw [isRichLine_iff] at ha ⊢
    rw [projectiveLine_glAct, ← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj]
    exact ha

/-- A set $S \subseteq (\mathbb{Z}/N\mathbb{Z})^n$ is $(m, \varepsilon)$-Kakeya if at least an
$\varepsilon$-fraction of directions in $\mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ admit an
$m$-rich line with respect to $S$ (Definition 1.3). -/
@[nolint defsWithUnderscore]
def IsMEpsKakeya (N n m : ℕ) [NeZero N] (ε : ℝ) (S : Finset (Fin n → ZMod N)) : Prop :=
  ε * (Fintype.card (ProjectiveSpaceZMod N n) : ℝ) ≤ ((richDirections N n m S).card : ℝ)

@[simp]
theorem isMEpsKakeya_iff {N n m : ℕ} [NeZero N] {ε : ℝ} {S : Finset (Fin n → ZMod N)} :
    IsMEpsKakeya N n m ε S ↔
      ε * (Fintype.card (ProjectiveSpaceZMod N n) : ℝ) ≤ ((richDirections N n m S).card : ℝ) := by
  rfl

/-- A set $S \subseteq (\mathbb{Z}/N\mathbb{Z})^n$ is a Kakeya set if it contains a full line in
every projective direction $d \in \mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ (Definition 1.3). -/
@[nolint defsWithUnderscore]
def IsKakeya (N n : ℕ) [NeZero N] (S : Finset (Fin n → ZMod N)) : Prop :=
  ∀ d : ProjectiveSpaceZMod N n, ∃ a : Fin n → ZMod N, projectiveLine a d ⊆ S

@[simp]
theorem isKakeya_iff {N n : ℕ} [NeZero N] {S : Finset (Fin n → ZMod N)} :
    IsKakeya N n S ↔
      ∀ d : ProjectiveSpaceZMod N n, ∃ a : Fin n → ZMod N, projectiveLine a d ⊆ S := by
  rfl

/-- For $1 \le N$, a Kakeya set in $(\mathbb{Z}/N\mathbb{Z})^n$ is equivalently an
$(N, 1)$-Kakeya set. -/
theorem isKakeya_iff_isMEpsKakeya {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N)) :
    IsKakeya N n S ↔ IsMEpsKakeya N n N 1 S := by
  rw [isKakeya_iff, isMEpsKakeya_iff, one_mul, Nat.cast_le]
  have hall_iff : Fintype.card (ProjectiveSpaceZMod N n) ≤ (richDirections N n N S).card ↔
      richDirections N n N S = Finset.univ := by
    constructor
    · intro hge
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa [Finset.card_univ] using hge)
    · intro heq
      simp [heq]
  rw [hall_iff, Finset.eq_univ_iff_forall]
  refine forall_congr' fun d ↦ ?_
  rw [mem_richDirections_iff]
  refine exists_congr fun a ↦ ?_
  have hcard : (projectiveLine a d).card = N := card_projectiveLine a d
  rw [isRichLine_iff]
  constructor
  · intro hsub
    rw [Finset.inter_eq_right.mpr hsub, hcard]
  · intro hge
    have heq : S ∩ projectiveLine a d = projectiveLine a d :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact Finset.inter_eq_right.mp heq

/-- Hickman--Wright Kakeya set conjecture over $\mathbb{Z}/N\mathbb{Z}$ (Conjecture 1.4):
for every $\varepsilon > 0$ and $n \ge 1$ there exists $C_{n,\varepsilon} > 0$ such
that every Kakeya set $S \subseteq (\mathbb{Z}/N\mathbb{Z})^n$ ($1 \le N$) satisfies
$|S| \ge C_{n,\varepsilon} N^{n - \varepsilon}$. -/
@[nolint defsWithUnderscore]
def KakeyaConjectureZMod : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ), 1 ≤ n → ∃ C > (0 : ℝ),
    ∀ (N : ℕ) [NeZero N] (S : Finset (Fin n → ZMod N)),
      IsKakeya N n S → C * (N : ℝ) ^ ((n : ℝ) - ε) ≤ (S.card : ℝ)

@[simp]
theorem kakeyaConjectureZMod_iff :
    KakeyaConjectureZMod ↔ ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ), 1 ≤ n → ∃ C > (0 : ℝ),
      ∀ (N : ℕ) [NeZero N] (S : Finset (Fin n → ZMod N)),
        IsKakeya N n S → C * (N : ℝ) ^ ((n : ℝ) - ε) ≤ (S.card : ℝ) := by
  rfl

section NonVacuityWitnesses

/-- The vector `(2, 3) ∈ (ℤ/6ℤ)²` is unimodular over the composite modulus `6` even though neither
coordinate is a unit in `ℤ/6ℤ`. -/
theorem isUnimodular_composite_witness :
    IsUnimodular 6 2 ![2, 3] ∧ ¬ IsUnit (2 : ZMod 6) ∧ ¬ IsUnit (3 : ZMod 6) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isUnimodular_iff_ideal_span_eq_top (by decide) ![2, 3], Ideal.eq_top_iff_one,
      Ideal.mem_span_range_iff_exists_fun]
    exact ⟨![-1, 1], by decide⟩
  · change ¬ IsUnit ((2 : ℕ) : ZMod 6)
    rw [ZMod.isUnit_iff_coprime]
    decide
  · change ¬ IsUnit ((3 : ℕ) : ZMod 6)
    rw [ZMod.isUnit_iff_coprime]
    decide

/-- The projective space `ℙ(ℤ/6ℤ)¹` has at least two distinct points. -/
theorem projectiveSpaceZMod_nontrivial_witness : 2 ≤ Fintype.card (ProjectiveSpaceZMod 6 2) := by
  let d₀ : ProjectiveSpaceZMod 6 2 :=
    ProjectiveSpaceZMod.mk (Pi.single 0 1) (isUnimodular_single (by decide) 0)
  let d₁ : ProjectiveSpaceZMod 6 2 :=
    ProjectiveSpaceZMod.mk (Pi.single 1 1) (isUnimodular_single (by decide) 1)
  have hne : d₀ ≠ d₁ := by
    intro h
    obtain ⟨c, hc⟩ := (ProjectiveSpaceZMod.mk_eq_mk_iff
      (isUnimodular_single (by decide) 0) (isUnimodular_single (by decide) 1)).mp h
    have h1 : (0 : ZMod 6) = 1 := by
      simpa using congrFun hc 1
    exact absurd h1 (by decide)
  have hlt : 1 < Fintype.card (ProjectiveSpaceZMod 6 2) :=
    Fintype.one_lt_card_iff.mpr ⟨d₀, d₁, hne⟩
  omega

/-- For `2 ≤ N` and `2 ≤ n`, removing the origin from `(ℤ/Nℤ)^n` yields a proper nonempty
Kakeya set. -/
theorem isKakeya_univ_erase_zero {N n : ℕ} [NeZero N] (hN : 2 ≤ N) (hn : 2 ≤ n) :
    let S : Finset (Fin n → ZMod N) := Finset.univ.erase 0
    IsKakeya N n S ∧ S ≠ Finset.univ ∧ S.Nonempty := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · rw [isKakeya_iff]
    intro d
    have hcard_line : (projectiveLine (0 : Fin n → ZMod N) d).card = N :=
      card_projectiveLine 0 d
    have hcard_univ : (Finset.univ : Finset (Fin n → ZMod N)).card = N ^ n := by
      simp [ZMod.card]
    have hlt_pow : N < N ^ n := by
      have h1 : N < N ^ 2 := by nlinarith
      have h2 : N ^ 2 ≤ N ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    have hlt : (projectiveLine (0 : Fin n → ZMod N) d).card <
        (Finset.univ : Finset (Fin n → ZMod N)).card := by
      omega
    have hex : ∃ a : Fin n → ZMod N, a ∉ projectiveLine (0 : Fin n → ZMod N) d := by
      by_contra! hall
      have hsub : Finset.univ ⊆ projectiveLine (0 : Fin n → ZMod N) d :=
        fun x _ ↦ hall x
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, Finset.subset_erase.mpr ⟨Finset.subset_univ _, ?_⟩⟩
    intro h0
    rw [projectiveLine_def, mem_affineLine_iff] at h0
    obtain ⟨lam, hlam⟩ := h0
    have ha_mem : a ∈ projectiveLine (0 : Fin n → ZMod N) d := by
      rw [projectiveLine_def, mem_affineLine_iff]
      refine ⟨-lam, ?_⟩
      rw [zero_add, neg_smul]
      exact (eq_neg_of_add_eq_zero_left hlam).symm
    exact ha ha_mem
  · intro h
    have h0 : (0 : Fin n → ZMod N) ∈ S := h ▸ Finset.mem_univ 0
    exact Finset.notMem_erase 0 Finset.univ h0
  · have hcard_univ : (Finset.univ : Finset (Fin n → ZMod N)).card = N ^ n := by
      simp [ZMod.card]
    have hcard_S : S.card = N ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), hcard_univ]
    have hpow : 4 ≤ N ^ n := by
      have h1 : 4 ≤ N ^ 2 := by nlinarith
      have h2 : N ^ 2 ≤ N ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    exact Finset.card_pos.mp (by omega)

/-- There exists a proper nonempty `(5, 1/2)`-Kakeya set in `(ℤ/6ℤ)²`. -/
theorem isMEpsKakeya_nondegenerate_witness :
    ∃ S : Finset (Fin 2 → ZMod 6),
      IsMEpsKakeya 6 2 5 (1 / 2) S ∧ S ≠ Finset.univ ∧ S.Nonempty := by
  obtain ⟨hKak, hne, hnonempty⟩ :=
    isKakeya_univ_erase_zero (N := 6) (n := 2) (by decide) (by decide)
  refine ⟨Finset.univ.erase 0, ?_, hne, hnonempty⟩
  have h61 : IsMEpsKakeya 6 2 6 1 (Finset.univ.erase 0) :=
    (isKakeya_iff_isMEpsKakeya _).mp hKak
  rw [isMEpsKakeya_iff] at h61 ⊢
  have hsub : richDirections 6 2 6 (Finset.univ.erase 0) ⊆
      richDirections 6 2 5 (Finset.univ.erase 0) := by
    intro d hd
    rw [mem_richDirections_iff] at hd ⊢
    obtain ⟨a, ha⟩ := hd
    rw [isRichLine_iff] at ha
    refine ⟨a, ?_⟩
    rw [isRichLine_iff]
    omega
  have hcard : ((richDirections 6 2 6 (Finset.univ.erase 0)).card : ℝ) ≤
      ((richDirections 6 2 5 (Finset.univ.erase 0)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hhalf : (1 / 2 : ℝ) * (Fintype.card (ProjectiveSpaceZMod 6 2) : ℝ) ≤
      1 * (Fintype.card (ProjectiveSpaceZMod 6 2) : ℝ) := by
    gcongr
    norm_num
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2110_14889
