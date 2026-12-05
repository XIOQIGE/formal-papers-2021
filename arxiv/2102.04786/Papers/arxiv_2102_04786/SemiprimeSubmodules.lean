module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaka Cimprič, "Prime and semiprime
   submodules of $R^n$ and a related Nullstellensatz for $M_n(R)$", arXiv:2102.04786 (v1),
   https://arxiv.org/abs/2102.04786, DOI: https://doi.org/10.1142/s0219498822502176. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04786.FreeSubmodules
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Semiprime Submodules of $R^n$ and Nullstellensatz for $k[x_1, \ldots, x_d]^n$

Formalizes Section 3 of Jaka Cimprič, *Prime and semiprime submodules of $R^n$ and a related
Nullstellensatz for $M_n(R)$* (`arXiv:2102.04786v1`, published in *Journal of Algebra and Its
Applications*, DOI `10.1142/s0219498822502176`).

## Main declarations

- `Papers.arxiv_2102_04786.IsFreeSemiprime`,
  `Papers.arxiv_2102_04786.IsWeaklySemiprime`,
  `Papers.arxiv_2102_04786.submoduleRadical`,
  `Papers.arxiv_2102_04786.IsRadicalSubmodule`: semiprime submodules of $R^n$, weakly
  semiprime submodules of $M$, and the prime-intersection radical $\sqrt{N}$.
- `Papers.arxiv_2102_04786.IsPrime.isFreeSemiprime`: every prime submodule of $R^n$ is
  semiprime.
- `Papers.arxiv_2102_04786.IsFreeSemiprime.isWeaklySemiprime`,
  `Papers.arxiv_2102_04786.quadraticMonomialSubmodule`,
  `Papers.arxiv_2102_04786.exists_isWeaklySemiprime_not_isFreeSemiprime`: every semiprime
  submodule of $R^n$ is weakly semiprime, while $\langle (x^2, xy), (xy, y^2) \rangle \le k[x, y]^2$
  is weakly semiprime but not semiprime.
- `Papers.arxiv_2102_04786.submoduleRadical_eq_iInf_pPrimeSaturation`,
  `Papers.arxiv_2102_04786.IsFreeSemiprime.isRadicalSubmodule`,
  `Papers.arxiv_2102_04786.isLeast_isFreeSemiprime_submoduleRadical`: every semiprime submodule
  of $R^n$ is radical, and $\sqrt{N}$ is the least semiprime submodule containing $N$.
- `Papers.arxiv_2102_04786.mem_leastFreeSemiprime_mvPolynomial_iff`: Nullstellensatz for
  $k[x_1, \ldots, x_d]^n$ over an algebraically closed field $k$.

## Source correspondence

- `main.tex` (`arXiv:2102.04786v1`):
  - Section 3 (``):
    - Definition of semiprime submodule of $R^n$: `IsFreeSemiprime`.
    - Lemma 1 (``): `IsPrime.isFreeSemiprime`.
    - Definition of weakly semiprime submodule and Lemma 2 (``):
      `IsWeaklySemiprime`, `IsFreeSemiprime.isWeaklySemiprime`, `quadraticMonomialSubmodule`,
      `quadraticMonomialSubmodule_isWeaklySemiprime`,
      `quadraticMonomialSubmodule_not_isFreeSemiprime`,
      `exists_isWeaklySemiprime_not_isFreeSemiprime`.
    - Definition of $\sqrt{N}$ and radical submodules: `submoduleRadical`, `IsRadicalSubmodule`,
      `submoduleRadical_eq_iInf_pPrimeSaturation`.
    - Theorem 1 (``): `IsFreeSemiprime.isRadicalSubmodule`,
      `isLeast_isFreeSemiprime_submoduleRadical`.
    - Theorem 2 (``): `mem_leastFreeSemiprime_mvPolynomial_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_04786

section SemiprimeDefinitions

/-- A submodule $N$ of $R^n$ over a commutative semiring $R$ is *semiprime* (in the sense of
Cimprič) if for every $\mathbf{f} = (f_1, \ldots, f_n) \in R^n$ such that $f_i \mathbf{f} \in N$
for all $i$, we have $\mathbf{f} \in N$. -/
def IsFreeSemiprime {R : Type*} [CommSemiring R] {n : ℕ} (N : Submodule R (Fin n → R)) : Prop :=
  ∀ f : Fin n → R, (∀ i : Fin n, f i • f ∈ N) → f ∈ N

/-- Definitional unfolding of `IsFreeSemiprime`. -/
theorem isFreeSemiprime_def {R : Type*} [CommSemiring R] {n : ℕ}
    (N : Submodule R (Fin n → R)) :
    IsFreeSemiprime N = (∀ f : Fin n → R, (∀ i : Fin n, f i • f ∈ N) → f ∈ N) :=
  rfl

@[simp, grind =]
theorem isFreeSemiprime_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {N : Submodule R (Fin n → R)} :
    IsFreeSemiprime N ↔ ∀ f : Fin n → R, (∀ i : Fin n, f i • f ∈ N) → f ∈ N :=
  Iff.rfl

/-- The top submodule $R^n$ is trivially semiprime. -/
theorem isFreeSemiprime_top {R : Type*} [CommSemiring R] {n : ℕ} :
    IsFreeSemiprime (⊤ : Submodule R (Fin n → R)) :=
  fun _ _ ↦ Submodule.mem_top

/-- Any intersection of semiprime submodules of $R^n$ is semiprime. -/
theorem IsFreeSemiprime.sInf {R : Type*} [CommSemiring R] {n : ℕ}
    {S : Set (Submodule R (Fin n → R))} (hS : ∀ N ∈ S, IsFreeSemiprime N) :
    IsFreeSemiprime (sInf S) := by
  intro f hf
  rw [Submodule.mem_sInf]
  intro N hN
  exact hS N hN f fun i ↦ Submodule.mem_sInf.mp (hf i) N hN

/-- **Lemma 1** (``): every prime submodule of $R^n$ is semiprime. -/
theorem IsPrime.isFreeSemiprime {R : Type*} [CommSemiring R] {n : ℕ}
    {P : Submodule R (Fin n → R)} (hP : P.IsPrime) :
    IsFreeSemiprime P := by
  intro f hf
  by_contra hfP
  have hcol : ∀ i : Fin n, f i ∈ P.colon Set.univ := fun i ↦
    hP.mem_colon_univ_of_smul_mem (hf i) hfP
  have hsum : f = ∑ i : Fin n, f i • Pi.single i (1 : R) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  apply hfP
  rw [hsum]
  exact P.sum_mem fun i _ ↦ Submodule.mem_colon_univ_iff.mp (hcol i) (Pi.single i (1 : R))

/-- A submodule $N$ of an $R$-module $M$ is *weakly semiprime* (semiprime in the classical sense
of Dauns) if $r^2 \mathbf{m} \in N \implies r \mathbf{m} \in N$ for all $r \in R$ and
$\mathbf{m} \in M$. -/
def IsWeaklySemiprime {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∀ (r : R) (m : M), (r ^ 2) • m ∈ N → r • m ∈ N

/-- Definitional unfolding of `IsWeaklySemiprime`. -/
theorem isWeaklySemiprime_def {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) :
    IsWeaklySemiprime N = (∀ (r : R) (m : M), (r ^ 2) • m ∈ N → r • m ∈ N) :=
  rfl

@[simp, grind =]
theorem isWeaklySemiprime_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {N : Submodule R M} :
    IsWeaklySemiprime N ↔ ∀ (r : R) (m : M), (r ^ 2) • m ∈ N → r • m ∈ N :=
  Iff.rfl

/-- **Lemma 2, forward implication** (``): every semiprime submodule of $R^n$ is
weakly semiprime. -/
theorem IsFreeSemiprime.isWeaklySemiprime {R : Type*} [CommSemiring R] {n : ℕ}
    {N : Submodule R (Fin n → R)} (hN : IsFreeSemiprime N) :
    IsWeaklySemiprime N := by
  intro r m hrm
  apply hN (r • m)
  intro i
  have heq : (r • m) i • (r • m) = m i • ((r ^ 2) • m) := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, sq]
    ring
  rw [heq]
  exact N.smul_mem (m i) hrm

end SemiprimeDefinitions

section WeaklySemiprimeCounterexample

open MvPolynomial

/-- The counterexample submodule $N = \langle (x^2, xy), (xy, y^2) \rangle \le k[x, y]^2$ of
Lemma 2 (``). -/
noncomputable def quadraticMonomialSubmodule (k : Type*) [Field k] :
    Submodule (MvPolynomial (Fin 2) k) (Fin 2 → MvPolynomial (Fin 2) k) :=
  Submodule.span (MvPolynomial (Fin 2) k)
    {![X 0 ^ 2, X 0 * X 1], ![X 0 * X 1, X 1 ^ 2]}

private lemma mem_quadraticMonomialSubmodule_iff (k : Type*) [Field k]
    (v : Fin 2 → MvPolynomial (Fin 2) k) :
    v ∈ quadraticMonomialSubmodule k ↔
      ∃ t ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) k)),
        v = t • ![X 0, X 1] := by
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {x, y}
  let M₀ : Submodule (MvPolynomial (Fin 2) k) (Fin 2 → MvPolynomial (Fin 2) k) :=
    { carrier := {w | ∃ t ∈ I, w = t • ![x, y]}
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
        exact ⟨t₁ + t₂, I.add_mem ht₁ ht₂, (add_smul t₁ t₂ _).symm⟩
      smul_mem' := by
        rintro c _ ⟨t, ht, rfl⟩
        exact ⟨c * t, I.mul_mem_left c ht, (mul_smul c t _).symm⟩ }
  have hle₁ : quadraticMonomialSubmodule k ≤ M₀ := by
    rw [quadraticMonomialSubmodule, Submodule.span_le]
    rintro w (rfl | rfl)
    · refine ⟨x, Ideal.subset_span (Set.mem_insert x {y}), ?_⟩
      ext i; fin_cases i <;> simp [x, y, sq]
    · refine ⟨y, Ideal.subset_span (Set.mem_insert_of_mem x rfl), ?_⟩
      ext i; fin_cases i <;> simp [x, y, sq, mul_comm]
  have hle₂ : M₀ ≤ quadraticMonomialSubmodule k := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Ideal.mem_span_pair] at ht
    obtain ⟨a, b, rfl⟩ := ht
    have heq : (a * x + b * y) • ![x, y] =
        a • ![x ^ 2, x * y] + b • ![x * y, y ^ 2] := by
      funext i
      fin_cases i
      · change (a * x + b * y) * x = a * x ^ 2 + b * (x * y)
        rw [add_mul, mul_assoc a x x, ← sq, mul_right_comm b y x, mul_assoc b x y]
      · change (a * x + b * y) * y = a * (x * y) + b * y ^ 2
        rw [add_mul, mul_assoc a x y, mul_assoc b y y, ← sq]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  exact ⟨fun hv ↦ hle₁ hv, fun hv ↦ hle₂ hv⟩

/-- **Lemma 2, counterexample part 1** (``):
$N = \langle (x^2, xy), (xy, y^2) \rangle \le k[x, y]^2$ is not semiprime. -/
theorem quadraticMonomialSubmodule_not_isFreeSemiprime (k : Type*) [Field k] :
    ¬ IsFreeSemiprime (quadraticMonomialSubmodule k) := by
  intro hsp
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  have hmem_coord : ∀ i : Fin 2, (![x, y] : Fin 2 → MvPolynomial (Fin 2) k) i • ![x, y] ∈
      quadraticMonomialSubmodule k := by
    intro i
    fin_cases i
    · have h0 : x • ![x, y] = ![x ^ 2, x * y] := by
        ext j; fin_cases j <;> simp [x, y, sq]
      change x • ![x, y] ∈ quadraticMonomialSubmodule k
      rw [h0]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · have h1 : y • ![x, y] = ![x * y, y ^ 2] := by
        ext j; fin_cases j <;> simp [x, y, sq, mul_comm]
      change y • ![x, y] ∈ quadraticMonomialSubmodule k
      rw [h1]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hxy : (![x, y] : Fin 2 → MvPolynomial (Fin 2) k) ∈ quadraticMonomialSubmodule k :=
    hsp ![x, y] hmem_coord
  obtain ⟨t, ht, heq⟩ := (mem_quadraticMonomialSubmodule_iff k ![x, y]).mp hxy
  have hx0 : x = t * x := congr_fun heq 0
  have hx_ne : x ≠ 0 := MvPolynomial.X_ne_zero 0
  have ht1 : t = 1 := mul_right_cancel₀ hx_ne (by simpa using hx0.symm)
  rw [ht1, Ideal.mem_span_pair] at ht
  obtain ⟨a, b, hab⟩ := ht
  have heval := congr_arg (eval (0 : Fin 2 → k)) hab
  simp at heval

private lemma sq_dvd_of_sq_mul_eq_mul_X {k : Type*} [Field k] :
    ∀ {r s m₀ m₁ : MvPolynomial (Fin 2) k}, r ≠ 0 →
      r ^ 2 * m₀ = s * X 0 → r ^ 2 * m₁ = s * X 1 → r ^ 2 ∣ s := by
  intro r
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro _ _ _ hr; exact absurd rfl hr
  | h₂ u hu =>
    intro s _ _ _ _ _
    exact (hu.pow 2).dvd
  | h₃ r' p hr' hp ih =>
    intro s m₀ m₁ _ h0 h1
    have hx_irr : Irreducible (X 0 : MvPolynomial (Fin 2) k) :=
      (MvPolynomial.prime_X (R := k) (i := 0)).irreducible
    have hxy_not_dvd : ¬ ((X 0 : MvPolynomial (Fin 2) k) ∣ X 1) := by
      rintro ⟨q, hq⟩
      have hev := congr_arg (eval ![0, (1 : k)]) hq
      simp at hev
    have hsq_exp : (p * r') ^ 2 = p * (p * r' ^ 2) := by
      rw [mul_pow, sq, mul_assoc]
    have hp_dvd_s : p ∣ s := by
      have hp0 : p ∣ s * X 0 := ⟨p * r' ^ 2 * m₀, by rw [← h0, hsq_exp, mul_assoc, mul_assoc]⟩
      have hp1 : p ∣ s * X 1 := ⟨p * r' ^ 2 * m₁, by rw [← h1, hsq_exp, mul_assoc, mul_assoc]⟩
      rcases hp.dvd_or_dvd hp0 with hps | hpx
      · exact hps
      · rcases hp.dvd_or_dvd hp1 with hps | hpy
        · exact hps
        · exfalso
          have hassoc : Associated (X 0) p :=
            (hx_irr.dvd_iff.mp hpx).resolve_left hp.not_isUnit
          exact hxy_not_dvd (hassoc.dvd.trans hpy)
    obtain ⟨s₁, rfl⟩ := hp_dvd_s
    have h0' : p * (r' ^ 2 * m₀) = s₁ * X 0 :=
      mul_left_cancel₀ hp.ne_zero (by
        calc
          p * (p * (r' ^ 2 * m₀)) = (p * (p * r' ^ 2)) * m₀ := by rw [mul_assoc, mul_assoc]
          _ = (p * r') ^ 2 * m₀ := by rw [← hsq_exp]
          _ = p * s₁ * X 0 := h0
          _ = p * (s₁ * X 0) := by rw [mul_assoc])
    have h1' : p * (r' ^ 2 * m₁) = s₁ * X 1 :=
      mul_left_cancel₀ hp.ne_zero (by
        calc
          p * (p * (r' ^ 2 * m₁)) = (p * (p * r' ^ 2)) * m₁ := by rw [mul_assoc, mul_assoc]
          _ = (p * r') ^ 2 * m₁ := by rw [← hsq_exp]
          _ = p * s₁ * X 1 := h1
          _ = p * (s₁ * X 1) := by rw [mul_assoc])
    have hp_dvd_s₁ : p ∣ s₁ := by
      have hp0' : p ∣ s₁ * X 0 := ⟨r' ^ 2 * m₀, h0'.symm⟩
      have hp1' : p ∣ s₁ * X 1 := ⟨r' ^ 2 * m₁, h1'.symm⟩
      rcases hp.dvd_or_dvd hp0' with hps | hpx
      · exact hps
      · rcases hp.dvd_or_dvd hp1' with hps | hpy
        · exact hps
        · exfalso
          have hassoc : Associated (X 0) p :=
            (hx_irr.dvd_iff.mp hpx).resolve_left hp.not_isUnit
          exact hxy_not_dvd (hassoc.dvd.trans hpy)
    obtain ⟨s₂, rfl⟩ := hp_dvd_s₁
    have h0'' : r' ^ 2 * m₀ = s₂ * X 0 :=
      mul_left_cancel₀ hp.ne_zero (by rw [h0', mul_assoc])
    have h1'' : r' ^ 2 * m₁ = s₂ * X 1 :=
      mul_left_cancel₀ hp.ne_zero (by rw [h1', mul_assoc])
    obtain ⟨q, rfl⟩ := ih hr' h0'' h1''
    refine ⟨q, ?_⟩
    rw [hsq_exp, mul_assoc, mul_assoc]

/-- **Lemma 2, counterexample part 2** (``):
$N = \langle (x^2, xy), (xy, y^2) \rangle \le k[x, y]^2$ is weakly semiprime. -/
theorem quadraticMonomialSubmodule_isWeaklySemiprime (k : Type*) [Field k] :
    IsWeaklySemiprime (quadraticMonomialSubmodule k) := by
  intro r m hrm
  by_cases hr0 : r = 0
  · simp [hr0]
  obtain ⟨s, hs, heq⟩ := (mem_quadraticMonomialSubmodule_iff k ((r ^ 2) • m)).mp hrm
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  have h0 : r ^ 2 * m 0 = s * X 0 := congr_fun heq 0
  have h1 : r ^ 2 * m 1 = s * X 1 := congr_fun heq 1
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  obtain ⟨q, rfl⟩ := sq_dvd_of_sq_mul_eq_mul_X hr0 h0 h1
  have hm0 : m 0 = q * x := mul_left_cancel₀ hr2_ne (by
    change r ^ 2 * m 0 = (r ^ 2 * q) * x at h0
    rwa [mul_assoc] at h0)
  have hm1 : m 1 = q * y := mul_left_cancel₀ hr2_ne (by
    change r ^ 2 * m 1 = (r ^ 2 * q) * y at h1
    rwa [mul_assoc] at h1)
  have hmax : (Ideal.span ({x, y} : Set (MvPolynomial (Fin 2) k))).IsMaximal := by
    have hrange : Set.range (fun i : Fin 2 ↦ X i - C ((0 : Fin 2 → k) i)) = {x, y} := by
      ext p
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
        Set.mem_singleton_iff, x, y]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro (rfl | rfl)
        · left; simp
        · right; simp
    rw [← hrange]
    exact MvPolynomial.isMaximal_span_X_sub_C (0 : Fin 2 → k)
  have hqr_mem : q * r ∈ Ideal.span ({x, y} : Set (MvPolynomial (Fin 2) k)) := by
    have hprod : (q * r) * r ∈ Ideal.span ({x, y} : Set (MvPolynomial (Fin 2) k)) := by
      have heq_prod : (q * r) * r = r ^ 2 * q := by
        rw [mul_assoc, ← sq, mul_comm q (r ^ 2)]
      rw [heq_prod]
      exact hs
    rcases hmax.isPrime.mem_or_mem hprod with hqr | hr
    · exact hqr
    · exact Ideal.mul_mem_left _ q hr
  refine (mem_quadraticMonomialSubmodule_iff k (r • m)).mpr ⟨q * r, hqr_mem, ?_⟩
  funext i
  fin_cases i
  · change r * m 0 = (q * r) * x
    rw [hm0, mul_left_comm, mul_assoc]
  · change r * m 1 = (q * r) * y
    rw [hm1, mul_left_comm, mul_assoc]

/-- **Lemma 2, existential summary** (``): over $k[x, y]$ for any field $k$,
there exists a weakly semiprime submodule of $k[x, y]^2$ that is not semiprime. -/
theorem exists_isWeaklySemiprime_not_isFreeSemiprime (k : Type*) [Field k] :
    ∃ N : Submodule (MvPolynomial (Fin 2) k) (Fin 2 → MvPolynomial (Fin 2) k),
      IsWeaklySemiprime N ∧ ¬ IsFreeSemiprime N :=
  ⟨quadraticMonomialSubmodule k,
    quadraticMonomialSubmodule_isWeaklySemiprime k,
    quadraticMonomialSubmodule_not_isFreeSemiprime k⟩

end WeaklySemiprimeCounterexample

section RadicalAndTheorem1

/-- The *radical* $\sqrt{N}$ of a submodule $N \le M$ is the intersection of all prime
submodules of $M$ containing $N$. -/
def submoduleRadical {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) : Submodule R M :=
  sInf {P : Submodule R M | P.IsPrime ∧ N ≤ P}

/-- Definitional unfolding of `submoduleRadical`. -/
theorem submoduleRadical_def {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) :
    submoduleRadical N = sInf {P : Submodule R M | P.IsPrime ∧ N ≤ P} :=
  rfl

/-- A submodule $N \le M$ is *radical* if $\sqrt{N} = N$. -/
def IsRadicalSubmodule {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) : Prop :=
  submoduleRadical N = N

/-- Definitional unfolding of `IsRadicalSubmodule`. -/
theorem isRadicalSubmodule_def {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) :
    IsRadicalSubmodule N = (submoduleRadical N = N) :=
  rfl

@[simp, grind =]
theorem isRadicalSubmodule_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {N : Submodule R M} :
    IsRadicalSubmodule N ↔ submoduleRadical N = N :=
  Iff.rfl

/-- Every submodule is contained in its radical $\sqrt{N}$. -/
theorem le_submoduleRadical {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) :
    N ≤ submoduleRadical N :=
  le_sInf fun _ hP ↦ hP.2

/-- The radical $\sqrt{N}$ is monotone in $N$. -/
theorem submoduleRadical_mono {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    submoduleRadical N₁ ≤ submoduleRadical N₂ :=
  sInf_le_sInf fun _ hP ↦ ⟨hP.1, h.trans hP.2⟩

/-- Identity $\sqrt{N} = \bigcap_{\mathfrak{p} \in \mathrm{Spec}(R)} K(N, \mathfrak{p})$
(`main.tex` Section 3). -/
theorem submoduleRadical_eq_iInf_pPrimeSaturation {R : Type*} [CommRing R] {n : ℕ}
    (N : Submodule R (Fin n → R)) :
    submoduleRadical N = ⨅ (p : Ideal R) (hp : p.IsPrime), pPrimeSaturation N p hp := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    rw [pPrimeSaturation_eq_sInf N p hp]
    exact sInf_le_sInf fun P ⟨hP, hNP⟩ ↦ ⟨hP.1, hNP⟩
  · refine le_sInf fun P ⟨hP, hNP⟩ ↦ ?_
    have hp : (colonIdeal P).IsPrime := hP.isPrime_colon_univ
    refine iInf_le_of_le (colonIdeal P) (iInf_le_of_le hp ?_)
    rw [pPrimeSaturation_eq_sInf N (colonIdeal P) hp]
    exact sInf_le ⟨⟨hP, rfl⟩, hNP⟩

private lemma exists_two_pow_smul_notMem_of_isFreeSemiprime {R : Type*} [CommSemiring R] {n : ℕ}
    {N : Submodule R (Fin n → R)} (hN : IsFreeSemiprime N) {f : Fin n → R} (hfN : f ∉ N) :
    ∀ t : ℕ, ∃ i : Fin n, (f i ^ (2 ^ t)) • f ∉ N
  | 0 => by
    by_contra hall
    push Not at hall
    apply hfN
    refine hN f fun i ↦ ?_
    simpa only [pow_zero, pow_one] using hall i
  | t + 1 => by
    by_contra hall
    push Not at hall
    obtain ⟨i, hi⟩ := exists_two_pow_smul_notMem_of_isFreeSemiprime hN hfN t
    apply hi
    refine hN ((f i ^ (2 ^ t)) • f) fun j ↦ ?_
    have heq : ((f i ^ (2 ^ t)) • f) j • ((f i ^ (2 ^ t)) • f) =
        f j • ((f i ^ (2 ^ (t + 1))) • f) := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, pow_succ, pow_mul]
      ring
    rw [heq]
    exact N.smul_mem (f j) (hall i)

private lemma nat_le_two_pow_aux : ∀ k : ℕ, k ≤ 2 ^ k
  | 0 => Nat.zero_le _
  | k + 1 => by
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : k ≤ 2 ^ k := nat_le_two_pow_aux k
    omega

private def insertZeroLinearMap (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun x := Fin.insertNth i 0 x
  map_add' x y := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · obtain ⟨j, hj⟩ := k.exists_succAbove_eq hk
      rw [← hj]; simp
  map_smul' c x := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · obtain ⟨j, hj⟩ := k.exists_succAbove_eq hk
      rw [← hj]; simp

private lemma insertZeroLinearMap_apply_same (R : Type*) [CommSemiring R] {n : ℕ}
    (i : Fin (n + 1)) (x : Fin n → R) :
    insertZeroLinearMap R i x i = 0 := by
  simp [insertZeroLinearMap]

private lemma insertZeroLinearMap_apply_succAbove (R : Type*) [CommSemiring R] {n : ℕ}
    (i : Fin (n + 1)) (x : Fin n → R) (j : Fin n) :
    insertZeroLinearMap R i x (i.succAbove j) = x j := by
  simp [insertZeroLinearMap]

private lemma isFreeSemiprime_comap_insertZero {R : Type*} [CommRing R] {n : ℕ}
    {N : Submodule R (Fin (n + 1) → R)} (hN : IsFreeSemiprime N) (i : Fin (n + 1)) :
    IsFreeSemiprime (N.comap (insertZeroLinearMap R i)) := by
  intro x hx
  rw [Submodule.mem_comap]
  refine hN (insertZeroLinearMap R i x) fun k ↦ ?_
  by_cases hk : k = i
  · subst hk
    have h0 : insertZeroLinearMap R k x k = 0 := insertZeroLinearMap_apply_same R k x
    have hzero : (0 : R) • insertZeroLinearMap R k x = 0 := zero_smul R _
    rw [h0, hzero]
    exact N.zero_mem
  · obtain ⟨j, hj⟩ := k.exists_succAbove_eq hk
    rw [← hj, insertZeroLinearMap_apply_succAbove, ← map_smul]
    exact hx j

/-- **Theorem 1, first part** (``): every semiprime submodule of $R^n$ over a
commutative unital ring $R$ is a radical submodule ($\sqrt{N} = N$). -/
theorem IsFreeSemiprime.isRadicalSubmodule {R : Type*} [CommRing R] :
    ∀ {n : ℕ} {N : Submodule R (Fin n → R)}, IsFreeSemiprime N → IsRadicalSubmodule N
  | 0, N, _ => by
    have htop : N = ⊤ := Submodule.eq_top_iff'.mpr fun f ↦ by
      rw [Subsingleton.elim f 0]
      exact N.zero_mem
    subst htop
    rw [isRadicalSubmodule_iff, submoduleRadical_def]
    have hemp : {P : Submodule R (Fin 0 → R) | P.IsPrime ∧ ⊤ ≤ P} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro P ⟨hP, htop⟩
      exact hP.ne_top (top_unique htop)
    rw [hemp, sInf_empty]
  | n + 1, N, hN => by
    classical
    refine le_antisymm (fun f hf ↦ ?_) (le_submoduleRadical N)
    by_contra hfN
    let coordIdeal : Fin (n + 1) → Ideal R :=
      fun i ↦ Ideal.span {r : R | ∃ g ∈ N, g i = r}
    by_cases hcoord :
        ∃ (i : Fin (n + 1)) (p : Ideal R), p.IsPrime ∧ coordIdeal i ≤ p ∧ f i ∉ p
    · obtain ⟨i, p, hp, hle, hfi⟩ := hcoord
      let u : Fin (n + 1) → R := Pi.single i (1 : R)
      have hu : u ∉ Submodule.pi Set.univ (fun _ : Fin (n + 1) ↦ p) := by
        intro hmem
        have hi := Submodule.mem_pi.mp hmem i trivial
        simp only [u, Pi.single_eq_same] at hi
        exact hp.one_notMem hi
      let P : Submodule R (Fin (n + 1) → R) := hyperplaneSubmodule p u
      have hP : P.IsPrime := Submodule.isPrime_rowHyperplane hp hu
      have hNP : N ≤ P := by
        intro g hg
        rw [Submodule.mem_rowHyperplane]
        have hsum : ∑ j : Fin (n + 1), g j * u j = g i := by
          simp [u, Pi.single_apply]
        rw [hsum]
        exact hle (Ideal.subset_span ⟨g, hg, rfl⟩)
      have hfP : f ∈ P := Submodule.mem_sInf.mp hf P ⟨hP, hNP⟩
      rw [Submodule.mem_rowHyperplane] at hfP
      have hsum : ∑ j : Fin (n + 1), f j * u j = f i := by
        simp [u, Pi.single_apply]
      rw [hsum] at hfP
      exact hfi hfP
    · push Not at hcoord
      have hrad : ∀ i : Fin (n + 1), ∃ t : ℕ, f i ^ t ∈ coordIdeal i := by
        intro i
        have hmem_rad : f i ∈ (coordIdeal i).radical := by
          rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
          rintro p ⟨hle, hp⟩
          exact hcoord i p hp hle
        exact hmem_rad
      choose t ht using hrad
      have hstep2 : ∃ (g : Fin (n + 1) → R) (i : Fin (n + 1)), g ∈ N ∧ g i • f ∉ N := by
        by_contra hno
        push Not at hno
        let T : ℕ := ∑ i : Fin (n + 1), t i
        obtain ⟨i₀, hi₀⟩ := exists_two_pow_smul_notMem_of_isFreeSemiprime hN hfN T
        apply hi₀
        let annF : Ideal R :=
          N.comap (LinearMap.toSpanSingleton R (Fin (n + 1) → R) f)
        have hcoord_le : coordIdeal i₀ ≤ annF := by
          rw [Ideal.span_le]
          rintro _ ⟨g, hg, rfl⟩
          exact hno g i₀ hg
        have hpow_mem : f i₀ ^ t i₀ ∈ annF := hcoord_le (ht i₀)
        have hle_T : t i₀ ≤ 2 ^ T :=
          (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (t j)) (Finset.mem_univ i₀)).trans
            (nat_le_two_pow_aux T)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_T
        have hpow_T : f i₀ ^ (2 ^ T) ∈ annF := by
          rw [hd, add_comm, pow_add]
          exact annF.mul_mem_left (f i₀ ^ d) hpow_mem
        exact hpow_T
      obtain ⟨g, i, hgN, hgif⟩ := hstep2
      let κ : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) := insertZeroLinearMap R i
      let N' : Submodule R (Fin n → R) := N.comap κ
      have hN' : IsFreeSemiprime N' := isFreeSemiprime_comap_insertZero hN i
      let w : Fin (n + 1) → R := g i • f - f i • g
      let f' : Fin n → R := fun j ↦ w (i.succAbove j)
      have hw_zero : w i = 0 := by
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm (g i) (f i), sub_self]
      have hκf' : κ f' = w := by
        ext k
        by_cases hk : k = i
        · subst hk
          rw [insertZeroLinearMap_apply_same, hw_zero]
        · obtain ⟨j, hj⟩ := k.exists_succAbove_eq hk
          rw [← hj, insertZeroLinearMap_apply_succAbove]
      have hwN : w ∉ N := fun hw ↦ hgif <| by
        have heq : g i • f = w + f i • g := by simp [w]
        rw [heq]
        exact N.add_mem hw (N.smul_mem (f i) hgN)
      have hf'N' : f' ∉ N' := fun hf' ↦ hwN (hκf' ▸ hf')
      have hrad' : submoduleRadical N' = N' := IsFreeSemiprime.isRadicalSubmodule hN'
      have hf'_not_rad : f' ∉ submoduleRadical N' := hrad'.symm ▸ hf'N'
      rw [submoduleRadical_eq_iInf_pPrimeSaturation, Submodule.mem_iInf] at hf'_not_rad
      push Not at hf'_not_rad
      obtain ⟨p, hf'p⟩ := hf'_not_rad
      rw [Submodule.mem_iInf] at hf'p
      push Not at hf'p
      obtain ⟨hp, hf'sat⟩ := hf'p
      have hfsat : f ∈ pPrimeSaturation N p hp := by
        rw [submoduleRadical_eq_iInf_pPrimeSaturation] at hf
        rw [Submodule.mem_iInf] at hf
        have hfp := hf p
        rw [Submodule.mem_iInf] at hfp
        exact hfp hp
      apply hf'sat
      obtain ⟨c, hcp, hcmem⟩ := Submodule.mem_primeSaturation.mp hfsat
      obtain ⟨m, hmN, s, hsP, hcms⟩ := Submodule.mem_sup.mp hcmem
      refine Submodule.mem_primeSaturation.mpr ⟨c, hcp, ?_⟩
      let m' : Fin n → R := fun j ↦ (g i • m - m i • g) (i.succAbove j)
      let s' : Fin n → R := fun j ↦ (g i • s - s i • g) (i.succAbove j)
      have hm'N' : m' ∈ N' := by
        rw [Submodule.mem_comap]
        have hκm' : κ m' = g i • m - m i • g := by
          ext k
          by_cases hk : k = i
          · subst hk
            simp [κ, insertZeroLinearMap_apply_same, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              mul_comm (g k) (m k)]
          · obtain ⟨j, hj⟩ := k.exists_succAbove_eq hk
            rw [← hj, insertZeroLinearMap_apply_succAbove]
        rw [hκm']
        exact N.sub_mem (N.smul_mem (g i) hmN) (N.smul_mem (m i) hgN)
      have hs'P : s' ∈ Submodule.pi Set.univ (fun _ : Fin n ↦ p) := by
        rw [Submodule.mem_pi]
        intro j _
        simp only [s', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact p.sub_mem
          (p.mul_mem_left (g i) (Submodule.mem_pi.mp hsP (i.succAbove j) trivial))
          (p.mul_mem_right (g (i.succAbove j)) (Submodule.mem_pi.mp hsP i trivial))
      have hcf'_eq : c • f' = m' + s' := by
        ext j
        have hcf_coord : c * f (i.succAbove j) = m (i.succAbove j) + s (i.succAbove j) :=
          (congr_fun hcms (i.succAbove j)).symm
        have hcfi_coord : c * f i = m i + s i :=
          (congr_fun hcms i).symm
        simp only [f', m', s', w, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        calc
          c * (g i * f (i.succAbove j) - f i * g (i.succAbove j))
              = g i * (c * f (i.succAbove j)) - (c * f i) * g (i.succAbove j) := by ring
          _ = g i * (m (i.succAbove j) + s (i.succAbove j)) -
                (m i + s i) * g (i.succAbove j) := by rw [hcf_coord, hcfi_coord]
          _ = (g i * m (i.succAbove j) - m i * g (i.succAbove j)) +
                (g i * s (i.succAbove j) - s i * g (i.succAbove j)) := by ring
      rw [hcf'_eq]
      exact Submodule.add_mem_sup hm'N' hs'P

/-- **Theorem 1, second part** (``): for every submodule $N$ of $R^n$ over a
commutative unital ring $R$, its radical $\sqrt{N}$ is the smallest semiprime submodule of $R^n$
that contains $N$. -/
theorem isLeast_isFreeSemiprime_submoduleRadical {R : Type*} [CommRing R] {n : ℕ}
    (N : Submodule R (Fin n → R)) :
    IsLeast {S : Submodule R (Fin n → R) | IsFreeSemiprime S ∧ N ≤ S} (submoduleRadical N) := by
  refine ⟨⟨?_, le_submoduleRadical N⟩, fun S ⟨hS, hNS⟩ ↦ ?_⟩
  · rw [submoduleRadical_def]
    exact IsFreeSemiprime.sInf fun P ⟨hP, _⟩ ↦ Papers.arxiv_2102_04786.IsPrime.isFreeSemiprime hP
  · rw [← hS.isRadicalSubmodule]
    exact submoduleRadical_mono hNS

end RadicalAndTheorem1

section PolynomialNullstellensatz

/-- **Theorem 2** (``): let $R = k[x_1, \ldots, x_d]$ where $k$ is an algebraically
closed field. For every $\mathbf{g}_1, \ldots, \mathbf{g}_m, \mathbf{f} \in R^n$, $\mathbf{f}$
belongs to the smallest semiprime submodule of $R^n$ containing $\mathbf{g}_1, \ldots, \mathbf{g}_m$
if and only if for every $a \in k^d$ and $\mathbf{v} \in k^n$ such that
$\mathbf{g}_1(a)\mathbf{v} = \ldots = \mathbf{g}_m(a)\mathbf{v} = 0$, we have
$\mathbf{f}(a)\mathbf{v} = 0$. -/
theorem mem_leastFreeSemiprime_mvPolynomial_iff {k : Type*} [Field k] [IsAlgClosed k] {d n m : ℕ}
    (g : Fin m → Fin n → MvPolynomial (Fin d) k)
    (f : Fin n → MvPolynomial (Fin d) k) :
    f ∈ sInf {S : Submodule (MvPolynomial (Fin d) k) (Fin n → MvPolynomial (Fin d) k) |
        IsFreeSemiprime S ∧ Set.range g ⊆ (S : Set (Fin n → MvPolynomial (Fin d) k))} ↔
      ∀ (a : Fin d → k) (v : Fin n → k),
        (∀ j : Fin m, ∑ i : Fin n, MvPolynomial.eval a (g j i) * v i = 0) →
          ∑ i : Fin n, MvPolynomial.eval a (f i) * v i = 0 := by
  let R := MvPolynomial (Fin d) k
  let N : Submodule R (Fin n → R) := Submodule.span R (Set.range g)
  have hleast := isLeast_isFreeSemiprime_submoduleRadical N
  have hsInf_eq :
      sInf {S : Submodule R (Fin n → R) |
        IsFreeSemiprime S ∧ Set.range g ⊆ (S : Set (Fin n → R))} = submoduleRadical N := by
    have hset :
        {S : Submodule R (Fin n → R) |
          IsFreeSemiprime S ∧ Set.range g ⊆ (S : Set (Fin n → R))} =
        {S : Submodule R (Fin n → R) | IsFreeSemiprime S ∧ N ≤ S} := by
      ext S
      simp [N, Submodule.span_le]
    rw [hset]
    exact le_antisymm (sInf_le hleast.1) (le_sInf fun S hS ↦ hleast.2 hS)
  rw [hsInf_eq, submoduleRadical_def, Submodule.mem_sInf]
  constructor
  · intro hprime a v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    have hcoatom : IsCoatom (evalHyperplaneSubmodule a v) :=
      maximal_mvPolynomial_submodule_iff_eq_evalHyperplane.mpr ⟨a, v, hv0, rfl⟩
    have hP_prime : (evalHyperplaneSubmodule a v).IsPrime :=
      Submodule.IsPrime.of_isCoatom hcoatom
    have hN_le : N ≤ evalHyperplaneSubmodule a v := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact MvPolynomial.mem_rowEvaluationSubmodule.mpr (hv j)
    exact MvPolynomial.mem_rowEvaluationSubmodule.mp (hprime _ ⟨hP_prime, hN_le⟩)
  · intro heval P ⟨hP, hNP⟩
    rw [isPrime_mvPolynomial_eq_sInf_maximal hP, Submodule.mem_sInf]
    rintro M ⟨hM_coatom, hPM⟩
    obtain ⟨a, v, _, rfl⟩ :=
      maximal_mvPolynomial_submodule_iff_eq_evalHyperplane.mp hM_coatom
    refine MvPolynomial.mem_rowEvaluationSubmodule.mpr (heval a v fun j ↦ ?_)
    have hj_mem : g j ∈ evalHyperplaneSubmodule a v :=
      hPM (hNP (Submodule.subset_span ⟨j, rfl⟩))
    exact MvPolynomial.mem_rowEvaluationSubmodule.mp hj_mem

end PolynomialNullstellensatz

end Papers.arxiv_2102_04786
