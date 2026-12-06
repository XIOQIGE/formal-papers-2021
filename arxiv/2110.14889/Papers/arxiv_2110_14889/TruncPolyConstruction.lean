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

public import Papers.arxiv_2110_14889.Construction
public import Papers.arxiv_2110_14889.CrankKronecker

import Mathlib.Data.Fintype.Pi

/-!
# Small Kakeya Sets over Truncated Polynomial Rings $\mathbb{F}_q[x]/\langle x^k \rangle$

Formalizes Comment 6.3 (`body.tex:679-683`) of Manik Dhar, *"The Kakeya Set Conjecture for
$\mathbb{Z}/N\mathbb{Z}$ for general $N$"* (`arXiv:2110.14889v3`), under standard Lean axioms:

- Quotient ring $\mathbb{F}_q[x]/\langle x^k \rangle$ (`TruncPolyRing`), its constant-term
  homomorphism (`truncPolyConstCoeff`), unit criterion (`isUnit_truncPolyRing_iff`), and finite
  type structure (`instFintypeTruncPolyRing`).
- Unimodular vectors (`IsUnimodularTruncPoly`, `isUnimodularTruncPoly_iff_ideal_span_eq_top`),
  projective space $\mathbb{P}(\mathbb{F}_q[x]/\langle x^k \rangle)^{n-1}$
  (`ProjectiveSpaceTruncPoly`), affine and projective lines (`affineLineTruncPoly`,
  `projectiveLineTruncPoly`, `projectiveLineTruncPoly_mk`), and Kakeya sets (`IsKakeyaTruncPoly`).
- Small Kakeya set construction over $(\mathbb{F}_q[x]/\langle x^k \rangle)^n$ for any finite
  field $\mathbb{F}_q$, scale $s \in \mathbb{N}$, dimension $1 \le n$, and
  $k = (q^{s+1} - 1)/(q - 1)$ (`exists_small_kakeya_truncPoly`,
  `exists_small_kakeya_truncPoly_chain`), together with non-degenerate witnesses
  (`isKakeyaTruncPoly_univ_erase_zero`, `isKakeyaTruncPoly_nondegenerate_witness`,
  `small_kakeya_truncPoly_nondegenerate_witness`), and a counterexample to the intermediate sum
  in `body.tex:662` (`exists_small_kakeya_truncPoly_chain_counterexample`).

## Main declarations

- `TruncPolyRing`, `truncPolyConstCoeff`, `isUnit_truncPolyRing_iff`, `instFintypeTruncPolyRing`
- `IsUnimodularTruncPoly`, `isUnimodularTruncPoly_iff`,
  `isUnimodularTruncPoly_iff_ideal_span_eq_top`, `truncPolyUnitSetoid`, `ProjectiveSpaceTruncPoly`
- `affineLineTruncPoly`, `mem_affineLineTruncPoly_iff`, `projectiveLineTruncPoly`,
  `projectiveLineTruncPoly_mk`, `IsKakeyaTruncPoly`, `isKakeyaTruncPoly_iff`
- `exists_small_kakeya_truncPoly`, `exists_small_kakeya_truncPoly_chain`
- `isKakeyaTruncPoly_univ_erase_zero`, `isKakeyaTruncPoly_nondegenerate_witness`,
  `small_kakeya_truncPoly_nondegenerate_witness`,
  `exists_small_kakeya_truncPoly_chain_counterexample`

## Source correspondence

- Comment 6.3 (`body.tex:679-683`): `TruncPolyRing`, `IsUnimodularTruncPoly`,
  `ProjectiveSpaceTruncPoly`, `affineLineTruncPoly`, `projectiveLineTruncPoly`,
  `IsKakeyaTruncPoly`, `exists_small_kakeya_truncPoly`, `exists_small_kakeya_truncPoly_chain`,
  `isKakeyaTruncPoly_univ_erase_zero`, `isKakeyaTruncPoly_nondegenerate_witness`,
  `small_kakeya_truncPoly_nondegenerate_witness`,
  `exists_small_kakeya_truncPoly_chain_counterexample`

## Formalization Notes

In Comment 6.3 (`body.tex:680`), the displayed expression prints $q^s - 1/(q - 1)$ for
$(q^{s+1} - 1)/(q - 1)$. Moreover, as in `body.tex:645`,
non-unit coordinates contribute factors of $q^{k - s - 1}$ rather than $1$, so the intermediate
bound $|S| \le \sum_{i=1}^{n} \frac{q^{ki}}{(k(1 - 1/q))^{i-1}}$ (`body.tex:681`) fails at $Fq =
\mathbb{F}_2$,
$s = 2$, $n = 2$ ($k = 7$), where every Kakeya set in $(\mathbb{F}_2[x]/\langle x^7 \rangle)^2$
has cardinality at least $4916 > 33664/7$ (`exists_small_kakeya_truncPoly_chain_counterexample`).
The repaired two-step chain (`exists_small_kakeya_truncPoly_chain`) and the final bound
$|S| \le \frac{q^{kn}}{k^{n-1}}(1 - 1/q)^{-n}$ (`exists_small_kakeya_truncPoly`) hold for all
finite fields $\mathbb{F}_q$, scales $s \in \mathbb{N}$, and dimensions $1 \le n$.
-/

public section

namespace Papers.arxiv_2110_14889

open Finset Polynomial

/-- The truncated polynomial ring $\mathbb{F}_q[x]/\langle x^k \rangle$. -/
@[nolint defsWithUnderscore]
abbrev TruncPolyRing (Fq : Type*) [Field Fq] (k : ℕ) :=
  PolyQuot Fq ((Polynomial.X : Fq[X]) ^ k)

/-- Constant-term evaluation homomorphism $\mathbb{F}_q[x]/\langle x^k \rangle \to \mathbb{F}_q$
for $1 \le k$. -/
@[nolint defsWithUnderscore]
noncomputable def truncPolyConstCoeff {Fq : Type*} [Field Fq] {k : ℕ} (hk : 1 ≤ k) :
    TruncPolyRing Fq k →+* Fq :=
  Ideal.Quotient.lift (Ideal.span ({(Polynomial.X : Fq[X]) ^ k} : Set Fq[X]))
    (Polynomial.evalRingHom 0) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨c, rfl⟩ := hp
      simp [zero_pow (by omega : k ≠ 0)])

private noncomputable def truncCoeff {Fq : Type*} [Field Fq] {k : ℕ}
    (z : TruncPolyRing Fq k) (j : ℕ) : Fq :=
  if hj : j < ((Polynomial.X : Fq[X]) ^ k).natDegree then
    polyRem ((Polynomial.X : Fq[X]) ^ k) z ⟨j, hj⟩
  else 0

private lemma mk_sum_truncCoeff {Fq : Type*} [Field Fq] {k : ℕ} (hk : 1 ≤ k)
    (z : TruncPolyRing Fq k) :
    Ideal.Quotient.mk _ (∑ j ∈ Finset.range k, Polynomial.monomial j (truncCoeff z j)) = z := by
  let fX : Fq[X] := (Polynomial.X : Fq[X]) ^ k
  have hdeg : fX.natDegree = k := natDegree_X_pow k
  have hd : 0 < fX.natDegree := by omega
  conv_rhs => rw [← polyOfVec_polyRem hd z, polyOfVec_apply]
  congr 1
  have hrk : Finset.range k = Finset.range fX.natDegree := congrArg Finset.range hdeg.symm
  rw [hrk, ← Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.monomial j (truncCoeff z j))
    fX.natDegree]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 < ((Polynomial.X : Fq[X]) ^ k).natDegree := j.2
  simp only [truncCoeff, hj, ↓reduceDIte]; rfl

private lemma truncPolyConstCoeff_eq_truncCoeff {Fq : Type*} [Field Fq] {k : ℕ} (hk : 1 ≤ k)
    (z : TruncPolyRing Fq k) :
    truncPolyConstCoeff hk z = truncCoeff z 0 := by
  have hd : 0 < ((Polynomial.X : Fq[X]) ^ k).natDegree := by simp; omega
  simp only [truncCoeff, hd, ↓reduceDIte]
  refine Submodule.Quotient.induction_on _ z fun p ↦ ?_
  change p.eval 0 = polyRem ((Polynomial.X : Fq[X]) ^ k) (Ideal.Quotient.mk _ p) ⟨0, hd⟩
  rw [polyRem_mk_of_monic (monic_X_pow k)]
  have heval := congrArg (Polynomial.eval 0)
    (Polynomial.modByMonic_add_div p ((Polynomial.X : Fq[X]) ^ k))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega : k ≠ 0), zero_mul, add_zero] at heval
  rw [← heval, Polynomial.coeff_zero_eq_eval_zero]

/-- An element of $\mathbb{F}_q[x]/\langle x^k \rangle$ ($1 \le k$) is a unit if and only if its
constant term is nonzero. -/
theorem isUnit_truncPolyRing_iff {Fq : Type*} [Field Fq] {k : ℕ} (hk : 1 ≤ k)
    (z : TruncPolyRing Fq k) :
    IsUnit z ↔ truncPolyConstCoeff hk z ≠ 0 := by
  constructor
  · exact fun hz ↦ (hz.map (truncPolyConstCoeff hk)).ne_zero
  · intro hc
    let c := truncPolyConstCoeff hk z
    let c_inv : TruncPolyRing Fq k := Ideal.Quotient.mk _ (Polynomial.C c⁻¹)
    let n : TruncPolyRing Fq k := c_inv * z - 1
    have hn0 : truncPolyConstCoeff hk n = 0 := by
      dsimp only [n, c_inv, c]; rw [map_sub, map_mul, map_one]
      change (Polynomial.C c⁻¹).eval 0 * c - 1 = 0
      rw [Polynomial.eval_C, inv_mul_cancel₀ hc, sub_self]
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective n
    obtain ⟨g, hg⟩ : Polynomial.X ∣ p := by
      have hdvd0 := Polynomial.dvd_iff_isRoot.mpr (by rw [← hp] at hn0; exact hn0)
      rwa [Polynomial.C_0, sub_zero] at hdvd0
    have hnk : n ^ k = 0 := by
      rw [← hp, hg, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨g ^ k, by ring⟩)
    have hgeom_all : ∀ m : ℕ, (1 + n) * (∑ j ∈ Finset.range m, (-n) ^ j) = 1 - (-n) ^ m :=
      fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hgeom := hgeom_all k
    rw [neg_pow, hnk, mul_zero, sub_zero] at hgeom
    have hu1 : IsUnit (1 + n) := IsUnit.of_mul_eq_one _ hgeom
    have huc : IsUnit (Ideal.Quotient.mk _ (Polynomial.C c) : TruncPolyRing Fq k) :=
      IsUnit.of_mul_eq_one c_inv (by
        change Ideal.Quotient.mk _ (Polynomial.C c * Polynomial.C c⁻¹) = 1
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, map_one])
    have hz_eq : z = Ideal.Quotient.mk _ (Polynomial.C c) * (1 + n) := by
      dsimp only [n, c_inv]
      calc
        z = Ideal.Quotient.mk _ (Polynomial.C c * Polynomial.C c⁻¹) * z := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, map_one, one_mul]
        _ = Ideal.Quotient.mk _ (Polynomial.C c) *
              (1 + (Ideal.Quotient.mk _ (Polynomial.C c⁻¹) * z - 1)) := by rw [map_mul]; ring
    rw [hz_eq]; exact huc.mul hu1

/-- Unimodular direction vectors in $(\mathbb{F}_q[x]/\langle x^k \rangle)^n$ ($1 \le k$): vectors
having at least one unit coordinate. -/
@[nolint defsWithUnderscore]
def IsUnimodularTruncPoly (Fq : Type*) [Field Fq] (k n : ℕ)
    (u : Fin n → TruncPolyRing Fq k) : Prop :=
  ∃ i : Fin n, IsUnit (u i)

theorem isUnimodularTruncPoly_iff {Fq : Type*} [Field Fq] {k n : ℕ}
    {u : Fin n → TruncPolyRing Fq k} :
    IsUnimodularTruncPoly Fq k n u ↔ ∃ i : Fin n, IsUnit (u i) := by
  rfl

/-- Unimodularity over $\mathbb{F}_q[x]/\langle x^k \rangle$ ($1 \le k$) is equivalent to the
coordinates generating the unit ideal. -/
theorem isUnimodularTruncPoly_iff_ideal_span_eq_top {Fq : Type*} [Field Fq] {k n : ℕ}
    (hk : 1 ≤ k) (u : Fin n → TruncPolyRing Fq k) :
    IsUnimodularTruncPoly Fq k n u ↔ Ideal.span (Set.range u) = ⊤ := by
  rw [isUnimodularTruncPoly_iff, Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨i, cu, hcu⟩
    refine ⟨Pi.single i (cu⁻¹ : (TruncPolyRing Fq k)ˣ), ?_⟩
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, ← hcu, Units.inv_mul]
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rintro ⟨c, hc⟩
    by_contra! hall
    have h0 := congrArg (truncPolyConstCoeff hk) hc
    have hzero : ∀ i : Fin n, truncPolyConstCoeff hk (u i) = 0 := fun i ↦ by
      by_contra hne; exact hall i ((isUnit_truncPolyRing_iff hk (u i)).mpr hne)
    simp only [map_sum, map_mul, map_one, hzero, mul_zero, Finset.sum_const_zero] at h0
    exact zero_ne_one h0

/-- Setoid on unimodular vectors in $(\mathbb{F}_q[x]/\langle x^k \rangle)^n$ modulo unit scalar
multiples. -/
@[nolint defsWithUnderscore]
def truncPolyUnitSetoid (Fq : Type*) [Field Fq] (k n : ℕ) :
    Setoid {u : Fin n → TruncPolyRing Fq k // IsUnimodularTruncPoly Fq k n u} where
  r u v := ∃ c : (TruncPolyRing Fq k)ˣ, c • u.1 = v.1
  iseqv :=
    { refl := fun u ↦ ⟨1, one_smul _ _⟩
      symm := fun ⟨c, hc⟩ ↦ ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₂ * c₁, by rw [mul_smul, h₁, h₂]⟩ }

/-- Projective space $\mathbb{P}(\mathbb{F}_q[x]/\langle x^k \rangle)^{n-1}$ of unimodular vectors
modulo $(\mathbb{F}_q[x]/\langle x^k \rangle)^\times$. -/
@[nolint defsWithUnderscore]
abbrev ProjectiveSpaceTruncPoly (Fq : Type*) [Field Fq] (k n : ℕ) :=
  Quotient (truncPolyUnitSetoid Fq k n)

/-- Finite type instance on $\mathbb{F}_q[x]/\langle x^k \rangle$ for $k \neq 0$ via
`polyEquivVec`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instFintypeTruncPolyRing
    (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) [NeZero k] :
    Fintype (TruncPolyRing Fq k) :=
  Fintype.ofEquiv (Fin ((Polynomial.X : Fq[X]) ^ k).natDegree → Fq)
    (polyEquivVec ((Polynomial.X : Fq[X]) ^ k)
      (by simpa using Nat.pos_of_ne_zero (NeZero.ne k))).symm.toEquiv

/-- Classical decidable equality on $\mathbb{F}_q[x]/\langle x^k \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instDecidableEqTruncPolyRing
    (Fq : Type*) [Field Fq] (k : ℕ) : DecidableEq (TruncPolyRing Fq k) := by
  classical
  exact inferInstance

private lemma card_truncPolyRing (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) [NeZero k] :
    Fintype.card (TruncPolyRing Fq k) = Fintype.card Fq ^ k := by
  rw [Fintype.card_congr (polyEquivVec ((Polynomial.X : Fq[X]) ^ k)
    (by simpa using Nat.pos_of_ne_zero (NeZero.ne k))).toEquiv]
  simp

private noncomputable def univTruncPoly (Fq : Type*) [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : 1 ≤ k) : Finset (TruncPolyRing Fq k) :=
  let hd : 0 < ((Polynomial.X : Fq[X]) ^ k).natDegree := by simp; omega
  Finset.univ.map (polyEquivVec ((Polynomial.X : Fq[X]) ^ k) hd).symm.toEquiv.toEmbedding

private lemma mem_univTruncPoly {Fq : Type*} [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : 1 ≤ k) (z : TruncPolyRing Fq k) :
    z ∈ univTruncPoly Fq hk := by
  unfold univTruncPoly; simp

/-- Affine line $\{a + \lambda u \mid \lambda \in \mathbb{F}_q[x]/\langle x^k \rangle\}$ in
$(\mathbb{F}_q[x]/\langle x^k \rangle)^n$ ($1 \le k$). -/
@[nolint defsWithUnderscore]
noncomputable def affineLineTruncPoly {Fq : Type*} [Field Fq] [Fintype Fq] {k n : ℕ}
    (hk : 1 ≤ k) (a u : Fin n → TruncPolyRing Fq k) :
    Finset (Fin n → TruncPolyRing Fq k) := by
  classical
  exact (univTruncPoly Fq hk).image fun lam ↦ a + lam • u

@[simp]
theorem mem_affineLineTruncPoly_iff {Fq : Type*} [Field Fq] [Fintype Fq] {k n : ℕ}
    (hk : 1 ≤ k) {a u x : Fin n → TruncPolyRing Fq k} :
    x ∈ affineLineTruncPoly hk a u ↔ ∃ lam : TruncPolyRing Fq k, a + lam • u = x := by
  classical
  simp [affineLineTruncPoly, mem_univTruncPoly hk]

private lemma affineLineTruncPoly_units_smul {Fq : Type*} [Field Fq] [Fintype Fq] {k n : ℕ}
    (hk : 1 ≤ k) (a : Fin n → TruncPolyRing Fq k) (c : (TruncPolyRing Fq k)ˣ)
    (u : Fin n → TruncPolyRing Fq k) :
    affineLineTruncPoly hk a (c • u) = affineLineTruncPoly hk a u := by
  ext x
  simp only [mem_affineLineTruncPoly_iff hk]
  constructor
  · rintro ⟨lam, rfl⟩
    exact ⟨lam * (c : TruncPolyRing Fq k), by rw [mul_smul, Units.smul_def]⟩
  · rintro ⟨lam, rfl⟩
    refine ⟨lam * (c⁻¹ : (TruncPolyRing Fq k)ˣ), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [mul_assoc, Units.inv_mul_cancel_left]

/-- Projective line through $a$ in direction $d \in
\mathbb{P}(\mathbb{F}_q[x]/\langle x^k \rangle)^{n-1}$ ($1 \le k$). -/
@[nolint defsWithUnderscore]
noncomputable def projectiveLineTruncPoly {Fq : Type*} [Field Fq] [Fintype Fq] {k n : ℕ}
    (hk : 1 ≤ k) (a : Fin n → TruncPolyRing Fq k)
    (d : ProjectiveSpaceTruncPoly Fq k n) :
    Finset (Fin n → TruncPolyRing Fq k) :=
  affineLineTruncPoly hk a d.out.1

/-- `projectiveLineTruncPoly` depends only on the projective equivalence class `⟦⟨u, hu⟩⟧`. -/
@[simp]
theorem projectiveLineTruncPoly_mk {Fq : Type*} [Field Fq] [Fintype Fq] {k n : ℕ}
    (hk : 1 ≤ k) (a u : Fin n → TruncPolyRing Fq k)
    (hu : IsUnimodularTruncPoly Fq k n u) :
    projectiveLineTruncPoly hk a (Quotient.mk (truncPolyUnitSetoid Fq k n) ⟨u, hu⟩) =
      affineLineTruncPoly hk a u := by
  let d : ProjectiveSpaceTruncPoly Fq k n := Quotient.mk (truncPolyUnitSetoid Fq k n) ⟨u, hu⟩
  have hrel : truncPolyUnitSetoid Fq k n ⟨u, hu⟩ d.out :=
    Quotient.eq.mp (Quotient.out_eq d).symm
  obtain ⟨c, hc⟩ := hrel
  change affineLineTruncPoly hk a d.out.1 = affineLineTruncPoly hk a u
  rw [← hc, affineLineTruncPoly_units_smul]

/-- Kakeya set predicate over $\mathbb{F}_q[x]/\langle x^k \rangle$ ($1 \le k$): $S$ contains a
full line in every projective direction. -/
@[nolint defsWithUnderscore]
def IsKakeyaTruncPoly (Fq : Type*) [Field Fq] [Fintype Fq] {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (S : Finset (Fin n → TruncPolyRing Fq k)) : Prop :=
  ∀ d : ProjectiveSpaceTruncPoly Fq k n,
    ∃ a : Fin n → TruncPolyRing Fq k, projectiveLineTruncPoly hk a d ⊆ S

theorem isKakeyaTruncPoly_iff {Fq : Type*} [Field Fq] [Fintype Fq] {k : ℕ} (hk : 1 ≤ k)
    {n : ℕ} {S : Finset (Fin n → TruncPolyRing Fq k)} :
    IsKakeyaTruncPoly Fq hk n S ↔
      ∀ d : ProjectiveSpaceTruncPoly Fq k n,
        ∃ a : Fin n → TruncPolyRing Fq k, projectiveLineTruncPoly hk a d ⊆ S := by
  rfl

private lemma truncCoeff_mk_eq_zero_of_X_pow_dvd {Fq : Type*} [Field Fq] {k u : ℕ}
    (hu : u ≤ k) {D : Fq[X]} (hdvd : Polynomial.X ^ u ∣ D) {l : ℕ} (hl : l < u) :
    truncCoeff (Ideal.Quotient.mk _ D : TruncPolyRing Fq k) l = 0 := by
  have hd : l < ((Polynomial.X : Fq[X]) ^ k).natDegree := by simp; omega
  simp only [truncCoeff, hd, ↓reduceDIte, polyRem_mk_of_monic (monic_X_pow k)]
  obtain ⟨Q, hQ⟩ := hdvd
  have hdiv := Polynomial.modByMonic_add_div D ((Polynomial.X : Fq[X]) ^ k)
  have hpow : (Polynomial.X : Fq[X]) ^ u * Polynomial.X ^ (k - u) = Polynomial.X ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hu]
  have hR : D %ₘ (Polynomial.X : Fq[X]) ^ k =
      Polynomial.X ^ u * (Q - Polynomial.X ^ (k - u) * (D /ₘ (Polynomial.X : Fq[X]) ^ k)) := by
    calc
      D %ₘ (Polynomial.X : Fq[X]) ^ k
        = D - (Polynomial.X : Fq[X]) ^ k * (D /ₘ (Polynomial.X : Fq[X]) ^ k) := by
            linear_combination hdiv
      _ = Polynomial.X ^ u *
            (Q - Polynomial.X ^ (k - u) * (D /ₘ (Polynomial.X : Fq[X]) ^ k)) := by
            rw [hQ, ← hpow]; ring
  change (D %ₘ (Polynomial.X : Fq[X]) ^ k).coeff l = 0
  rw [hR, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma card_truncPoly_image_of_X_pow_dvd {Fq : Type*} [Field Fq] [Fintype Fq]
    {k : ℕ} [DecidableEq (TruncPolyRing Fq k)] {m β u : ℕ} (hk : 1 ≤ k) (hu : u ≤ k)
    (F : (ℕ → Fq) → Fq[X])
    (hdvd : ∀ w : ℕ → Fq, Polynomial.X ^ u ∣
      (F w - F (fun j ↦ if j < β then w j else 0))) :
    (Finset.univ.image fun w : Fin m → Fq ↦
      (Ideal.Quotient.mk _ (F fun j ↦ if hj : j < m then w ⟨j, hj⟩ else 0) :
        TruncPolyRing Fq k)).card ≤
      Fintype.card Fq ^ β * Fintype.card Fq ^ (k - u) := by
  classical
  let fX : Fq[X] := (Polynomial.X : Fq[X]) ^ k
  have hdeg : fX.natDegree = k := natDegree_X_pow k
  have hd : 0 < fX.natDegree := by omega
  let extendPre : (Fin β → Fq) → (ℕ → Fq) := fun pre j ↦
    if hj : j < β then if j < m then pre ⟨j, hj⟩ else 0 else 0
  let recon : (Fin β → Fq) × (Fin (k - u) → Fq) → TruncPolyRing Fq k := fun ps ↦
    polyOfVec fX fun l : Fin fX.natDegree ↦
      if hl : l.1 < u then
        truncCoeff (Ideal.Quotient.mk _ (F (extendPre ps.1)) : TruncPolyRing Fq k) l.1
      else
        ps.2 ⟨l.1 - u, by have : l.1 < k := hdeg ▸ l.2; omega⟩
  have hsub : (Finset.univ.image fun w : Fin m → Fq ↦
      (Ideal.Quotient.mk _ (F fun j ↦ if hj : j < m then w ⟨j, hj⟩ else 0) :
        TruncPolyRing Fq k)) ⊆ Finset.univ.image recon := by
    intro z hz
    rw [Finset.mem_image] at hz ⊢
    obtain ⟨w, _, rfl⟩ := hz
    let wN : ℕ → Fq := fun j ↦ if hj : j < m then w ⟨j, hj⟩ else 0
    let pre : Fin β → Fq := fun i ↦ wN i.1
    let z_mk : TruncPolyRing Fq k := Ideal.Quotient.mk _ (F wN)
    let suf : Fin (k - u) → Fq := fun r ↦ truncCoeff z_mk (u + r.1)
    have hpre_eq : extendPre pre = fun j ↦ if j < β then wN j else 0 := by
      ext j; dsimp only [extendPre, pre, wN]; split_ifs <;> rfl
    refine ⟨(pre, suf), Finset.mem_univ _, ?_⟩
    change recon (pre, suf) = z_mk
    dsimp only [recon]
    conv_rhs => rw [← polyOfVec_polyRem hd z_mk]
    congr 1
    ext l
    have hl_lt : l.1 < ((Polynomial.X : Fq[X]) ^ k).natDegree := l.2
    have hrem_eq : ∀ y : TruncPolyRing Fq k, truncCoeff y l.1 = polyRem fX y l := fun y ↦ by
      simp only [truncCoeff, hl_lt, ↓reduceDIte]; rfl
    split_ifs with hl
    · rw [hpre_eq]
      have hzero := truncCoeff_mk_eq_zero_of_X_pow_dvd hu (hdvd wN) hl
      rw [hrem_eq] at hzero ⊢
      have hlin : polyRem fX (Ideal.Quotient.mk _
          (F wN - F (fun j ↦ if j < β then wN j else 0))) l =
          polyRem fX z_mk l -
            polyRem fX (Ideal.Quotient.mk _ (F fun j ↦ if j < β then wN j else 0)) l := by
        change polyRem fX (Ideal.Quotient.mk _ (F wN) - Ideal.Quotient.mk _ _) l = _
        rw [map_sub, Pi.sub_apply]
      rw [hlin] at hzero
      exact (sub_eq_zero.mp hzero).symm
    · dsimp only [suf]
      rw [show u + (l.1 - u) = l.1 by omega, hrem_eq]
  calc
    _ ≤ (Finset.univ.image recon).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin β → Fq) × (Fin (k - u) → Fq))).card := Finset.card_image_le
    _ = Fintype.card Fq ^ β * Fintype.card Fq ^ (k - u) := by simp [Fintype.card_prod]

private noncomputable def codePoly {Fq : Type*} [Fintype Fq] [Semiring Fq]
    (eFq : Fin (Fintype.card Fq) ≃ Fq) (hq : 2 ≤ Fintype.card Fq) (s m : ℕ) : Fq[X] :=
  let q := Fintype.card Fq
  ∑ l ∈ Finset.range s,
    Polynomial.monomial l (eFq ⟨(m / q ^ l) % q, Nat.mod_lt _ (by omega)⟩)

private lemma X_pow_dvd_codePoly_sub {Fq : Type*} [Field Fq] [Fintype Fq]
    (eFq : Fin (Fintype.card Fq) ≃ Fq) (hq : 2 ≤ Fintype.card Fq)
    {s u m₁ m₂ : ℕ} (hu : u ≤ s)
    (hmod : m₁ ≡ m₂ [MOD Fintype.card Fq ^ u]) :
    Polynomial.X ^ u ∣ (codePoly eFq hq s m₁ - codePoly eFq hq s m₂) := by
  let q := Fintype.card Fq
  unfold codePoly; dsimp only
  conv => arg 2; rw [show s = u + (s - u) by omega, Finset.sum_range_add, Finset.sum_range_add]
  have hlow_eq : (∑ l ∈ Finset.range u,
      Polynomial.monomial l (eFq ⟨(m₁ / q ^ l) % q, Nat.mod_lt _ (by omega)⟩)) =
      ∑ l ∈ Finset.range u,
        Polynomial.monomial l (eFq ⟨(m₂ / q ^ l) % q, Nat.mod_lt _ (by omega)⟩) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_lt : l < u := Finset.mem_range.mp hl
    have hdig : ∀ m : ℕ, (m / q ^ l) % q = ((m % q ^ u) / q ^ l) % q := fun m ↦ by
      have hpow : q ^ u = q * q ^ (u - 1 - l) * q ^ l := by
        rw [← pow_succ', ← pow_add, show u - 1 - l + 1 + l = u by omega]
      have hm_eq : m = m % q ^ u + (q * (q ^ (u - 1 - l) * (m / q ^ u))) * q ^ l := by
        calc
          m = q ^ u * (m / q ^ u) + m % q ^ u := (Nat.div_add_mod m (q ^ u)).symm
          _ = m % q ^ u + (q * (q ^ (u - 1 - l) * (m / q ^ u))) * q ^ l := by rw [hpow]; ring
      conv_lhs => rw [hm_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
        Nat.add_mul_mod_self_left]
    congr 1; congr 1; ext; dsimp only
    change m₁ % q ^ u = m₂ % q ^ u at hmod
    rw [hdig m₁, hdig m₂, hmod]
  rw [hlow_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun r _ ↦ ?_
  rw [← map_sub, ← Polynomial.C_mul_X_pow_eq_monomial, pow_add Polynomial.X u r]
  exact ⟨Polynomial.C _ * Polynomial.X ^ r, by ring⟩

private lemma polyLinear_diff_dvd_X_pow {Fq : Type*} [Field Fq] [Fintype Fq]
    (s m : ℕ) {k : ℕ} (hk_eq : k = (Fintype.card Fq ^ (s + 1) - 1) / (Fintype.card Fq - 1))
    (t : TruncPolyRing Fq k) :
    let q := Fintype.card Fq
    have hq : 2 ≤ q := Fintype.one_lt_card
    let eFq : Fin q ≃ Fq := (Fintype.equivFin Fq).symm
    let t_poly : Fq[X] := ∑ l ∈ Finset.range k, Polynomial.monomial l (truncCoeff t l)
    let P : (ℕ → Fq) → Fq[X] := fun w ↦
      t_poly * (∑ j ∈ Finset.range m, Polynomial.monomial j (w j)) -
        ∑ j ∈ Finset.range m, Polynomial.C (w j) *
          codePoly eFq hq s (kakeyaCoeffSeq q s j) * Polynomial.X ^ j
    ∃ β : ℕ, β + s < k ∧ ∀ w : ℕ → Fq,
      Polynomial.X ^ (β + s) ∣ (P w - P (fun j ↦ if j < β then w j else 0)) := by
  intro q hq eFq t_poly P
  have hk_ge : s + 1 ≤ k := by rw [hk_eq]; exact le_geom_len hq s
  let d_t : ℕ → ℕ := fun l ↦ (eFq.symm (truncCoeff t l)).1
  have hd_t : ∀ l < s, d_t l < q := fun l _ ↦ (eFq.symm _).2
  let t' : ℕ := ∑ l ∈ Finset.range s, d_t l * q ^ l
  obtain ⟨β, hβ_lt_raw, _, _, hβ_mod⟩ :=
    exists_kakeyaCoeffSeq_modEq hq s (sum_digits_lt (by omega) s d_t hd_t)
  have hβ_lt : β + s < k := by rwa [hk_eq]
  have ht_code_eq : codePoly eFq hq s t' =
      ∑ l ∈ Finset.range s, Polynomial.monomial l (truncCoeff t l) := by
    unfold codePoly
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hdig := digit_of_sum_digits (by omega) d_t hd_t (Finset.mem_range.mp hl)
    congr 1
    have hfin : (⟨(t' / q ^ l) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) =
        eFq.symm (truncCoeff t l) := Fin.ext hdig
    rw [hfin, eFq.apply_symm_apply]
  have ht_sub_dvd : Polynomial.X ^ s ∣ (t_poly - codePoly eFq hq s t') := by
    have hrk : Finset.range k = Finset.range (s + (k - s)) := congrArg Finset.range (by omega)
    have ht_split : t_poly =
        (∑ l ∈ Finset.range s, Polynomial.monomial l (truncCoeff t l)) +
          ∑ r ∈ Finset.range (k - s), Polynomial.monomial (s + r) (truncCoeff t (s + r)) := by
      dsimp only [t_poly]; rw [hrk, Finset.sum_range_add]
    rw [ht_code_eq, ht_split, add_sub_cancel_left]
    refine Finset.dvd_sum fun r _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_add Polynomial.X s r]
    exact ⟨Polynomial.C _ * Polynomial.X ^ r, by ring⟩
  refine ⟨β, hβ_lt, fun w ↦ ?_⟩
  let w₀ : ℕ → Fq := fun j ↦ if j < β then w j else 0
  have hexpP : ∀ v : ℕ → Fq, P v = ∑ j ∈ Finset.range m,
      Polynomial.C (v j) * (t_poly - codePoly eFq hq s (kakeyaCoeffSeq q s j)) *
        Polynomial.X ^ j := fun v ↦ by
    dsimp only [P]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
  rw [hexpP w, hexpP w₀, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have hterm :
      Polynomial.C (w j) * (t_poly - codePoly eFq hq s (kakeyaCoeffSeq q s j)) *
          Polynomial.X ^ j -
        Polynomial.C (w₀ j) * (t_poly - codePoly eFq hq s (kakeyaCoeffSeq q s j)) *
          Polynomial.X ^ j =
      Polynomial.C (w j - w₀ j) * (t_poly - codePoly eFq hq s (kakeyaCoeffSeq q s j)) *
        Polynomial.X ^ j := by rw [map_sub]; ring
  rw [hterm]
  by_cases hjβ : j < β
  · simp [w₀, hjβ]
  · by_cases hjs : j < β + s
    · let i := j - β
      have hdvd1 : Polynomial.X ^ (s - i) ∣ (t_poly - codePoly eFq hq s t') :=
        (pow_dvd_pow Polynomial.X (by omega)).trans ht_sub_dvd
      have hdvd2 : Polynomial.X ^ (s - i) ∣
          (codePoly eFq hq s t' - codePoly eFq hq s (kakeyaCoeffSeq q s j)) := by
        rw [show j = β + i by omega]
        exact X_pow_dvd_codePoly_sub eFq hq (by omega) (hβ_mod i (by omega)).symm
      obtain ⟨Q, hQ⟩ : Polynomial.X ^ (s - i) ∣
          (t_poly - codePoly eFq hq s (kakeyaCoeffSeq q s j)) := by
        simpa [sub_add_sub_cancel] using dvd_add hdvd1 hdvd2
      refine ⟨Polynomial.C (w j - w₀ j) * Q, ?_⟩
      rw [hQ, show (Polynomial.X : Fq[X]) ^ (β + s) =
        Polynomial.X ^ (s - i) * Polynomial.X ^ j by
        rw [← pow_add, show s - i + j = β + s by omega]]
      ring
    · obtain ⟨Q, hQ⟩ : (Polynomial.X : Fq[X]) ^ (β + s) ∣ Polynomial.X ^ j :=
        pow_dvd_pow _ (by omega)
      exact ⟨Polynomial.C (w j - w₀ j) *
        (t_poly - codePoly eFq hq s (kakeyaCoeffSeq q s j)) * Q, by rw [hQ]; ring⟩

/-- For any finite field $\mathbb{F}_q$ of cardinality $q$ and scale $s \in \mathbb{N}$,
$(q^{s+1} - 1)/(q - 1) \ge 1$. -/
theorem truncPolyGeomLen_pos (Fq : Type*) [Field Fq] [Fintype Fq] (s : ℕ) :
    1 ≤ (Fintype.card Fq ^ (s + 1) - 1) / (Fintype.card Fq - 1) :=
  Nat.div_pos
    (Nat.sub_le_sub_right (Nat.le_self_pow (Nat.succ_ne_zero s) (Fintype.card Fq)) 1)
    (Nat.sub_pos_of_lt Fintype.one_lt_card)

private lemma exists_small_kakeya_truncPoly_nat (Fq : Type*) [Field Fq] [Fintype Fq]
    (s n : ℕ) :
    let q := Fintype.card Fq
    let k := (q ^ (s + 1) - 1) / (q - 1)
    ∃ S : Finset (Fin n → TruncPolyRing Fq k),
      IsKakeyaTruncPoly Fq (truncPolyGeomLen_pos Fq s) n S ∧
        S.card ≤ ∑ i ∈ Finset.range n,
          q ^ k * (q ^ (k - s - 1)) ^ i * (q ^ (k - s)) ^ (n - 1 - i) := by
  classical
  intro q k
  have hk : 1 ≤ k := truncPolyGeomLen_pos Fq s
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_def : q = Fintype.card Fq := rfl
  have hk_def : k = (q ^ (s + 1) - 1) / (q - 1) := rfl
  have hk_ge : s + 1 ≤ k := le_geom_len hq s
  let eFq : Fin q ≃ Fq := (Fintype.equivFin Fq).symm
  let gPoly : TruncPolyRing Fq k → TruncPolyRing Fq k := fun u ↦
    Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      Polynomial.C (truncCoeff u j) * codePoly eFq hq s (kakeyaCoeffSeq q s j) * Polynomial.X ^ j)
  let gShiftPoly : (Fin (k - 1) → Fq) → TruncPolyRing Fq k := fun w ↦
    Ideal.Quotient.mk _ (Polynomial.X * ∑ j ∈ Finset.range (k - 1),
      Polynomial.C (if hj : j < k - 1 then w ⟨j, hj⟩ else 0) *
        codePoly eFq hq s (kakeyaCoeffSeq q s j) * Polynomial.X ^ j)
  let embedShift : (Fin (k - 1) → Fq) → TruncPolyRing Fq k := fun w ↦
    Ideal.Quotient.mk _ (Polynomial.X * ∑ j ∈ Finset.range (k - 1),
      Polynomial.monomial j (if hj : j < k - 1 then w ⟨j, hj⟩ else 0))
  let fullFib : TruncPolyRing Fq k → Finset (TruncPolyRing Fq k) := fun t ↦
    (univTruncPoly Fq hk).image fun u ↦ t * u - gPoly u
  let shiftFib : TruncPolyRing Fq k → Finset (TruncPolyRing Fq k) := fun t ↦
    Finset.univ.image fun w : Fin (k - 1) → Fq ↦ t * embedShift w - gShiftPoly w
  let piece : Fin n → Finset (Fin n → TruncPolyRing Fq k) := fun r ↦
    (univTruncPoly Fq hk).biUnion fun t ↦
      Fintype.piFinset fun j : Fin n ↦
        if j < r then shiftFib t else if j = r then {t} else fullFib t
  let S : Finset (Fin n → TruncPolyRing Fq k) := Finset.univ.biUnion piece
  refine ⟨S, ?_, ?_⟩
  · rw [isKakeyaTruncPoly_iff]
    intro d
    have hex_unit : ∃ idx : ℕ, ∃ hidx : idx < n, IsUnit (d.out.1 ⟨idx, hidx⟩) := by
      obtain ⟨i, hi⟩ := d.out.2; exact ⟨i.1, i.2, hi⟩
    obtain ⟨hr_lt, cu, hcu⟩ := Nat.find_spec hex_unit
    let r : Fin n := ⟨Nat.find hex_unit, hr_lt⟩
    let v : Fin n → TruncPolyRing Fq k := cu⁻¹ • d.out.1
    have hv_r : v r = 1 := by
      change (cu⁻¹ : (TruncPolyRing Fq k)ˣ) * d.out.1 r = 1; rw [← hcu, Units.inv_mul]
    let a : Fin n → TruncPolyRing Fq k := fun j ↦
      if j < r then -gShiftPoly (fun l ↦ truncCoeff (v j) (l.1 + 1))
      else if j = r then 0
      else -gPoly (v j)
    have hline_eq : projectiveLineTruncPoly hk a d = affineLineTruncPoly hk a v := by
      unfold projectiveLineTruncPoly; ext x; simp only [mem_affineLineTruncPoly_iff hk]
      exact ⟨fun ⟨lam, h⟩ ↦ ⟨lam * (cu : TruncPolyRing Fq k), by
        rw [mul_smul, ← Units.smul_def, smul_inv_smul]; exact h⟩,
        fun ⟨lam, h⟩ ↦ ⟨lam * (cu⁻¹ : (TruncPolyRing Fq k)ˣ), by rw [mul_smul]; exact h⟩⟩
    have hv_shift : ∀ j : Fin n, j < r →
        embedShift (fun l ↦ truncCoeff (v j) (l.1 + 1)) = v j := by
      intro j hj
      have hnot_v : ¬ IsUnit (v j) := fun hjv ↦ Nat.find_min hex_unit hj ⟨j.2, by
        have heq : d.out.1 j = (cu : TruncPolyRing Fq k) * v j := by
          change d.out.1 j =
            (cu : TruncPolyRing Fq k) * ((cu⁻¹ : (TruncPolyRing Fq k)ˣ) * d.out.1 j)
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        rw [heq]; exact cu.isUnit.mul hjv⟩
      have hc0 : truncCoeff (v j) 0 = 0 := by
        rw [← truncPolyConstCoeff_eq_truncCoeff hk]
        by_contra hne; exact hnot_v ((isUnit_truncPolyRing_iff hk (v j)).mpr hne)
      conv_rhs => rw [← mk_sum_truncCoeff hk (v j)]
      dsimp only [embedShift]; congr 1
      have hrk : Finset.range k = Finset.range ((k - 1) + 1) := congrArg Finset.range (by omega)
      conv_rhs => rw [hrk, Finset.sum_range_succ', hc0, map_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [Finset.mem_range.mp hl, ↓reduceDIte, ← Polynomial.C_mul_X_pow_eq_monomial,
        pow_succ']
      ring
    refine ⟨a, ?_⟩
    rw [hline_eq]
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_affineLineTruncPoly_iff hk).mp hx
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
      Finset.mem_biUnion.mpr ⟨t, mem_univTruncPoly hk t, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩⟩
    by_cases hjr : j < r
    · simp only [a, hjr, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.mem_image.mpr
        ⟨fun l ↦ truncCoeff (v j) (l.1 + 1), Finset.mem_univ _, by rw [hv_shift j hjr]; ring⟩
    · by_cases hjeq : j = r
      · subst hjeq; simp [a, hv_r]
      · simp only [a, hjr, hjeq, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.mem_image.mpr ⟨v j, mem_univTruncPoly hk (v j), by ring⟩
  · have hfull_le : ∀ t : TruncPolyRing Fq k, (fullFib t).card ≤ q ^ (k - s) := fun t ↦ by
      obtain ⟨β, hβ_lt, hdvd⟩ := polyLinear_diff_dvd_X_pow s k hk_def t
      let t_poly : Fq[X] := ∑ l ∈ Finset.range k, Polynomial.monomial l (truncCoeff t l)
      let P : (ℕ → Fq) → Fq[X] := fun w ↦
        t_poly * (∑ j ∈ Finset.range k, Polynomial.monomial j (w j)) -
          ∑ j ∈ Finset.range k, Polynomial.C (w j) *
            codePoly eFq hq s (kakeyaCoeffSeq q s j) * Polynomial.X ^ j
      have hsub : fullFib t ⊆ Finset.univ.image (fun w : Fin k → Fq ↦
          (Ideal.Quotient.mk _ (P fun j ↦ if hj : j < k then w ⟨j, hj⟩ else 0) :
            TruncPolyRing Fq k)) := by
        intro z hz; rw [Finset.mem_image] at hz ⊢; obtain ⟨u, _, rfl⟩ := hz
        refine ⟨fun j ↦ truncCoeff u j.1, Finset.mem_univ _, ?_⟩
        have hs1 : (∑ j ∈ Finset.range k,
            Polynomial.monomial j (if hj : j < k then truncCoeff u j else 0)) =
            ∑ j ∈ Finset.range k, Polynomial.monomial j (truncCoeff u j) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
        have hs2 : (∑ j ∈ Finset.range k,
            Polynomial.C (if hj : j < k then truncCoeff u j else 0) *
              codePoly eFq hq s (kakeyaCoeffSeq q s j) * Polynomial.X ^ j) =
            ∑ j ∈ Finset.range k, Polynomial.C (truncCoeff u j) *
              codePoly eFq hq s (kakeyaCoeffSeq q s j) * Polynomial.X ^ j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
        dsimp only [P, gPoly]
        rw [hs1, hs2, map_sub, map_mul, mk_sum_truncCoeff hk t, mk_sum_truncCoeff hk u]
      refine (Finset.card_le_card hsub).trans ?_
      rw [show q ^ (k - s) = q ^ β * q ^ (k - (β + s)) by
        rw [← pow_add, show β + (k - (β + s)) = k - s by omega], hq_def]
      exact card_truncPoly_image_of_X_pow_dvd hk (by omega) P hdvd
    have hshift_le : ∀ t : TruncPolyRing Fq k, (shiftFib t).card ≤ q ^ (k - s - 1) := fun t ↦ by
      obtain ⟨β, hβ_lt, hdvd⟩ := polyLinear_diff_dvd_X_pow s (k - 1) hk_def t
      let t_poly : Fq[X] := ∑ l ∈ Finset.range k, Polynomial.monomial l (truncCoeff t l)
      let P : (ℕ → Fq) → Fq[X] := fun w ↦
        t_poly * (∑ j ∈ Finset.range (k - 1), Polynomial.monomial j (w j)) -
          ∑ j ∈ Finset.range (k - 1), Polynomial.C (w j) *
            codePoly eFq hq s (kakeyaCoeffSeq q s j) * Polynomial.X ^ j
      let F : (ℕ → Fq) → Fq[X] := fun w ↦ Polynomial.X * P w
      have hdvdF : ∀ w : ℕ → Fq, Polynomial.X ^ (1 + β + s) ∣
          (F w - F (fun j ↦ if j < β then w j else 0)) := fun w ↦ by
        obtain ⟨Q, hQ⟩ := hdvd w
        exact ⟨Q, by
          dsimp only [F]
          rw [← mul_sub, hQ, show 1 + β + s = (β + s) + 1 by omega, pow_succ]; ring⟩
      have himg : shiftFib t = Finset.univ.image (fun w : Fin (k - 1) → Fq ↦
          (Ideal.Quotient.mk _ (F fun j ↦ if hj : j < k - 1 then w ⟨j, hj⟩ else 0) :
            TruncPolyRing Fq k)) :=
        Finset.image_congr fun w _ ↦ by
          dsimp only [F, P, embedShift, gShiftPoly, t_poly]
          simp only [mul_sub, map_sub, map_mul]
          rw [mk_sum_truncCoeff hk t]; ring
      rw [himg, show q ^ (k - s - 1) = q ^ β * q ^ (k - (1 + β + s)) by
        rw [← pow_add, show β + (k - (1 + β + s)) = k - s - 1 by omega], hq_def]
      exact card_truncPoly_image_of_X_pow_dvd hk (by omega) F hdvdF
    have huniv_card : (univTruncPoly Fq hk).card = q ^ k := by unfold univTruncPoly; simp [q]
    simpa [S, piece, huniv_card] using card_biUnion_piFinset_bound (n := n)
      (univTruncPoly Fq hk) shiftFib fullFib (q ^ (k - s - 1)) (q ^ (k - s))
      (fun t _ ↦ hshift_le t) (fun t _ ↦ hfull_le t)

private lemma exists_small_kakeya_truncPoly_both (Fq : Type*) [Field Fq] [Fintype Fq]
    (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let q := Fintype.card Fq
    let k := (q ^ (s + 1) - 1) / (q - 1)
    ∃ S : Finset (Fin n → TruncPolyRing Fq k),
      IsKakeyaTruncPoly Fq (truncPolyGeomLen_pos Fq s) n S ∧
        (S.card : ℝ) ≤
          (∑ i ∈ Finset.range n,
            ((q ^ (k * n) : ℕ) : ℝ) /
              (((k : ℝ) * (1 - 1 / (q : ℝ))) ^ (n - 1) * (q : ℝ) ^ i)) ∧
        (∑ i ∈ Finset.range n,
            ((q ^ (k * n) : ℕ) : ℝ) /
              (((k : ℝ) * (1 - 1 / (q : ℝ))) ^ (n - 1) * (q : ℝ) ^ i)) ≤
          ((q ^ (k * n) : ℕ) : ℝ) / (k : ℝ) ^ (n - 1) *
            (1 - 1 / (q : ℝ)) ^ (-(n : ℝ)) := by
  intro q k
  obtain ⟨S, hS_kak, hS_nat⟩ := exists_small_kakeya_truncPoly_nat Fq s n
  exact ⟨S, hS_kak, geom_kakeya_chain_real Fintype.one_lt_card s hn hS_nat⟩

/-- For any finite field $\mathbb{F}_q$ of cardinality $q$, scale $s \in \mathbb{N}$, dimension
$1 \le n$, and $k = (q^{s+1} - 1)/(q - 1)$, there exists a Kakeya set
$S \subseteq (\mathbb{F}_q[x]/\langle x^k \rangle)^n$ satisfying
$|S| \le \frac{q^{kn}}{k^{n-1}}(1 - 1/q)^{-n}$. -/
theorem exists_small_kakeya_truncPoly (Fq : Type*) [Field Fq] [Fintype Fq]
    (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let q := Fintype.card Fq
    let k := (q ^ (s + 1) - 1) / (q - 1)
    have hk : 1 ≤ k := truncPolyGeomLen_pos Fq s
    ∃ S : Finset (Fin n → TruncPolyRing Fq k),
      IsKakeyaTruncPoly Fq hk n S ∧
        (S.card : ℝ) ≤ ((q ^ (k * n) : ℕ) : ℝ) / (k : ℝ) ^ (n - 1) *
          (1 - 1 / (q : ℝ)) ^ (-(n : ℝ)) :=
  let ⟨S, hS_kak, h1, h2⟩ := exists_small_kakeya_truncPoly_both Fq s hn
  ⟨S, hS_kak, h1.trans h2⟩

/-- Repaired two-step inequality for Comment 6.3 (`body.tex:662`): for any finite field
$\mathbb{F}_q$ of cardinality $q$, scale $s \in \mathbb{N}$, dimension $1 \le n$, and
$k = (q^{s+1} - 1)/(q - 1)$, there exists a Kakeya set
$S \subseteq (\mathbb{F}_q[x]/\langle x^k \rangle)^n$ satisfying
$|S| \le \sum_{i=0}^{n-1} \frac{q^{kn}}{(k(1 - 1/q))^{n-1} q^i} \le \frac{q^{kn}}{k^{n-1}}(1 -
  1/q)^{-n}$. -/
theorem exists_small_kakeya_truncPoly_chain (Fq : Type*) [Field Fq] [Fintype Fq]
    (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let q := Fintype.card Fq
    let k := (q ^ (s + 1) - 1) / (q - 1)
    have hk : 1 ≤ k := truncPolyGeomLen_pos Fq s
    ∃ S : Finset (Fin n → TruncPolyRing Fq k),
      IsKakeyaTruncPoly Fq hk n S ∧
        (S.card : ℝ) ≤
          (∑ i ∈ Finset.range n,
            ((q ^ (k * n) : ℕ) : ℝ) /
              (((k : ℝ) * (1 - 1 / (q : ℝ))) ^ (n - 1) * (q : ℝ) ^ i)) ∧
        (∑ i ∈ Finset.range n,
            ((q ^ (k * n) : ℕ) : ℝ) /
              (((k : ℝ) * (1 - 1 / (q : ℝ))) ^ (n - 1) * (q : ℝ) ^ i)) ≤
          ((q ^ (k * n) : ℕ) : ℝ) / (k : ℝ) ^ (n - 1) *
            (1 - 1 / (q : ℝ)) ^ (-(n : ℝ)) :=
  exists_small_kakeya_truncPoly_both Fq s hn

private lemma smul_unimodular_injective {Fq : Type*} [Field Fq] {k n : ℕ}
    (hk : 1 ≤ k) (a : Fin n → TruncPolyRing Fq k) {u : Fin n → TruncPolyRing Fq k}
    (hu : IsUnimodularTruncPoly Fq k n u) :
    Function.Injective (fun lam : TruncPolyRing Fq k ↦ a + lam • u) := by
  intro lam₁ lam₂ h
  have htop := (isUnimodularTruncPoly_iff_ideal_span_eq_top hk u).mp hu
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at htop
  obtain ⟨c, hc⟩ := htop
  have hdiff : ∀ i : Fin n, (lam₁ - lam₂) * u i = 0 := fun i ↦ by
    have hi := add_left_cancel (congrFun h i)
    change lam₁ * u i = lam₂ * u i at hi
    rw [sub_mul, hi, sub_self]
  have hmul : lam₁ - lam₂ = 0 := by
    calc
      lam₁ - lam₂ = (lam₁ - lam₂) * 1 := (mul_one _).symm
      _ = (lam₁ - lam₂) * ∑ i : Fin n, c i * u i := by rw [hc]
      _ = ∑ i : Fin n, c i * ((lam₁ - lam₂) * u i) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by simp [hdiff]
  exact sub_eq_zero.mp hmul

private lemma card_projectiveLineTruncPoly {Fq : Type*} [Field Fq] [Fintype Fq] {k n : ℕ}
    (hk : 1 ≤ k) (a : Fin n → TruncPolyRing Fq k) (d : ProjectiveSpaceTruncPoly Fq k n) :
    (projectiveLineTruncPoly hk a d).card = Fintype.card Fq ^ k := by
  rw [projectiveLineTruncPoly, affineLineTruncPoly,
    Finset.card_image_of_injective _ (smul_unimodular_injective hk a d.out.2)]
  unfold univTruncPoly
  simp

/-- Deleting the origin from $(\mathbb{F}_q[x]/\langle x^k \rangle)^n$ ($1 \le k, 2 \le n$) yields
a nonempty proper Kakeya subset. -/
theorem isKakeyaTruncPoly_univ_erase_zero (Fq : Type*) [Field Fq] [Fintype Fq]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    have : NeZero k := ⟨by omega⟩
    let S : Finset (Fin n → TruncPolyRing Fq k) := Finset.univ.erase 0
    IsKakeyaTruncPoly Fq hk n S ∧ S ≠ Finset.univ ∧ S.Nonempty := by
  intro _ S
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hqk_gt1 : 1 < Fintype.card Fq ^ k := one_lt_pow₀ hq (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [isKakeyaTruncPoly_iff]
    intro d
    let L₀ := projectiveLineTruncPoly hk 0 d
    have hL₀_lt : L₀.card < (Finset.univ : Finset (Fin n → TruncPolyRing Fq k)).card := by
      rw [card_projectiveLineTruncPoly hk 0 d, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, card_truncPolyRing]
      calc
        Fintype.card Fq ^ k = (Fintype.card Fq ^ k) ^ 1 := (pow_one _).symm
        _ < (Fintype.card Fq ^ k) ^ n := Nat.pow_lt_pow_right hqk_gt1 (by omega)
    have hL₀_ne : L₀ ≠ Finset.univ := fun heq ↦ by
      rw [heq] at hL₀_lt
      exact lt_irrefl _ hL₀_lt
    have hex_a : ∃ a : Fin n → TruncPolyRing Fq k, a ∉ L₀ := by
      by_contra! hall
      exact hL₀_ne (Finset.eq_univ_of_forall hall)
    obtain ⟨a, ha⟩ := hex_a
    refine ⟨a, fun x hx ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩⟩
    rintro rfl
    unfold projectiveLineTruncPoly at hx ha
    obtain ⟨lam, hlam⟩ := (mem_affineLineTruncPoly_iff hk).mp hx
    refine ha ((mem_affineLineTruncPoly_iff hk).mpr ⟨-lam, ?_⟩)
    calc
      0 + (-lam) • d.out.1 = -(lam • d.out.1) := by simp
      _ = a := neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hlam)
  · intro huniv
    have h0 : (0 : Fin n → TruncPolyRing Fq k) ∈ S := by
      rw [huniv]
      exact Finset.mem_univ 0
    exact (Finset.mem_erase.mp h0).1 rfl
  · let e₀ : Fin n → TruncPolyRing Fq k := Pi.single ⟨0, by omega⟩ 1
    refine ⟨e₀, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ e₀⟩⟩
    intro he0
    have h1 : (1 : TruncPolyRing Fq k) = 0 := by
      simpa [e₀] using congrFun he0 ⟨0, by omega⟩
    have hc1 := congrArg (truncPolyConstCoeff hk) h1
    simp only [map_one, map_zero] at hc1
    exact one_ne_zero hc1

private lemma isKakeyaTruncPoly_congr_k {Fq : Type*} [Field Fq] [Fintype Fq]
    {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (heq : k₁ = k₂)
    {S : Finset (Fin n → TruncPolyRing Fq k₁)} (hS : IsKakeyaTruncPoly Fq hk₁ n S) :
    ∃ T : Finset (Fin n → TruncPolyRing Fq k₂),
      IsKakeyaTruncPoly Fq hk₂ n T ∧ T.card = S.card := by
  subst heq
  exact ⟨S, hS, rfl⟩

/-- Concrete non-degenerate witness for Comment 6.3 over
$(\mathbb{F}_2[x]/\langle x^2 \rangle)^2$. -/
theorem isKakeyaTruncPoly_nondegenerate_witness :
    let S : Finset (Fin 2 → TruncPolyRing (ZMod 2) 2) := Finset.univ.erase 0
    IsKakeyaTruncPoly (ZMod 2) (by decide : 1 ≤ 2) 2 S ∧ S ≠ Finset.univ ∧ S.Nonempty :=
  isKakeyaTruncPoly_univ_erase_zero (ZMod 2) (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)

/-- Non-degenerate witness for the small Kakeya construction in Comment 6.3 over
$(\mathbb{F}_3[x]/\langle x^4 \rangle)^2$ ($q = 3$, $s = 1$, $n = 2$, $k = 4$). -/
theorem small_kakeya_truncPoly_nondegenerate_witness :
    ∃ S : Finset (Fin 2 → TruncPolyRing (ZMod 3) 4),
      IsKakeyaTruncPoly (ZMod 3) (by decide : 1 ≤ 4) 2 S ∧
        (S.card : ℝ) ≤ ((3 ^ (4 * 2) : ℕ) : ℝ) / (4 : ℝ) ^ (2 - 1) *
          (1 - 1 / (3 : ℝ)) ^ (-(2 : ℝ)) ∧ S ≠ Finset.univ ∧ S.Nonempty := by
  obtain ⟨S₀, hS₀_kak, hS₀_card⟩ :=
    exists_small_kakeya_truncPoly (ZMod 3) 1 (by omega : 1 ≤ 2)
  have hk4 : (Fintype.card (ZMod 3) ^ (1 + 1) - 1) / (Fintype.card (ZMod 3) - 1) = 4 := by decide
  obtain ⟨S, hS_kak, hS_eq⟩ :=
    isKakeyaTruncPoly_congr_k (truncPolyGeomLen_pos (ZMod 3) 1) (by decide : 1 ≤ 4) hk4 hS₀_kak
  have hS_card : (S.card : ℝ) ≤ ((3 ^ (4 * 2) : ℕ) : ℝ) / (4 : ℝ) ^ (2 - 1) *
      (1 - 1 / (3 : ℝ)) ^ (-(2 : ℝ)) := by
    rw [hS_eq]
    exact hS₀_card.trans_eq (by simp only [ZMod.card]; push_cast; rfl)
  refine ⟨S, hS_kak, hS_card, ?_, ?_⟩
  · intro huniv
    have hcard : (S.card : ℝ) = 6561 := by
      rw [huniv, Finset.card_univ, Fintype.card_fun, card_truncPolyRing]
      simp only [ZMod.card, Fintype.card_fin]
      norm_num
    have h23 : (1 - 1 / (3 : ℝ)) ^ (-(2 : ℝ)) = 9 / 4 := by
      rw [show (1 - 1 / (3 : ℝ)) = (2 / 3 : ℝ) by norm_num,
        show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hcard, h23] at hS_card; norm_num at hS_card
  · let d₀ : ProjectiveSpaceTruncPoly (ZMod 3) 4 2 :=
      Quotient.mk (truncPolyUnitSetoid (ZMod 3) 4 2)
        ⟨fun _ ↦ 1, isUnimodularTruncPoly_iff.mpr ⟨0, isUnit_one⟩⟩
    obtain ⟨a, ha⟩ := (isKakeyaTruncPoly_iff (by decide : 1 ≤ 4)).mp hS_kak d₀
    exact ⟨a, ha (by
      dsimp only [d₀]
      rw [projectiveLineTruncPoly_mk (by decide : 1 ≤ 4),
        mem_affineLineTruncPoly_iff (by decide : 1 ≤ 4)]
      exact ⟨0, by simp⟩)⟩

/-- Counterexample showing that Dhar's claimed intermediate bound
$|S| \le \sum_{i=0}^{n-1} \frac{q^{k(i+1)}}{(k(1 - 1/q))^i}$ (`body.tex:662`) fails for every
Kakeya set $S \subseteq (\mathbb{F}_2[x]/\langle x^7 \rangle)^2$ ($Fq = \mathbb{F}_2, s = 2, n = 2$,
$k = 7$), since every such $S$ has cardinality at least $4916 > 33664/7$. -/
theorem exists_small_kakeya_truncPoly_chain_counterexample :
    let Fq := ZMod 2
    let s : ℕ := 2
    let n : ℕ := 2
    let k : ℕ := (Fintype.card Fq ^ (s + 1) - 1) / (Fintype.card Fq - 1)
    have hk : 1 ≤ k := by decide
    ∀ S : Finset (Fin n → TruncPolyRing Fq k), IsKakeyaTruncPoly Fq hk n S →
      (∑ i ∈ Finset.range n,
        ((Fintype.card Fq ^ (k * (i + 1)) : ℕ) : ℝ) /
          ((k : ℝ) * (1 - 1 / (Fintype.card Fq : ℝ))) ^ i) < (S.card : ℝ) := by
  intro Fq s n k hk S hS
  have hk7 : k = 7 := by decide
  obtain ⟨S', hS', hScard⟩ :=
    isKakeyaTruncPoly_congr_k (Fq := ZMod 2) hk (by decide : 1 ≤ 7) hk7 hS
  rw [← hScard]
  let polyNat : ℕ → (ZMod 2)[X] := fun m ↦
    ∑ j ∈ Finset.range 7, Polynomial.monomial j (((m / 2 ^ j) % 2 : ℕ) : ZMod 2)
  let barNat : ℕ → TruncPolyRing (ZMod 2) 7 := fun m ↦ Ideal.Quotient.mk _ (polyNat m)
  have hker_gcd : ∀ k₀ < 128,
      (Finset.univ.filter fun δ : TruncPolyRing (ZMod 2) 7 ↦ δ * barNat k₀ = 0).card ≤
        Nat.gcd k₀ 128 := by
    intro k₀ hk₀
    rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀_pos
    · exact (Finset.card_filter_le _ _).trans_eq
        (by rw [Finset.card_univ, card_truncPolyRing]; norm_num)
    have h128_eq : (128 : ℕ) = 2 ^ 7 := by norm_num
    obtain ⟨v, hv7, hgcd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (h128_eq ▸ Nat.gcd_dvd_right k₀ 128)
    have h2v_dvd : 2 ^ v ∣ k₀ := hgcd ▸ Nat.gcd_dvd_left k₀ 128
    have hv_le6 : v ≤ 6 := by
      by_contra! hge7
      have h128 : 128 ∣ k₀ := (pow_dvd_pow 2 hge7).trans h2v_dvd
      have := Nat.le_of_dvd hk₀_pos h128; omega
    have hnot_succ : ¬ 2 ^ (v + 1) ∣ k₀ := fun hdvd ↦ by
      have hdvd_g : 2 ^ (v + 1) ∣ Nat.gcd k₀ 128 :=
        Nat.dvd_gcd hdvd (h128_eq ▸ pow_dvd_pow 2 (by omega : v + 1 ≤ 7))
      rw [h128_eq, hgcd] at hdvd_g
      have := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdvd_g
      have : 2 ^ v < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hodd_bit : (k₀ / 2 ^ v) % 2 = 1 := by
      have hmod2 : (k₀ / 2 ^ v) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hne0 : (k₀ / 2 ^ v) % 2 ≠ 0 := fun h0 ↦ by
        obtain ⟨q, hq⟩ := h2v_dvd
        rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))] at h0
        obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h0
        exact hnot_succ ⟨r, by rw [hq, hr, pow_succ]; ring⟩
      omega
    let Q : (ZMod 2)[X] := ∑ r ∈ Finset.range (7 - v),
      Polynomial.monomial r (((k₀ / 2 ^ (v + r)) % 2 : ℕ) : ZMod 2)
    have hpoly_fac : polyNat k₀ = Polynomial.X ^ v * Q := by
      have hr7 : Finset.range 7 = Finset.range (v + (7 - v)) := congrArg Finset.range (by omega)
      dsimp only [polyNat, Q]
      rw [hr7, Finset.sum_range_add]
      have hlow0 : (∑ j ∈ Finset.range v,
          Polynomial.monomial j (((k₀ / 2 ^ j) % 2 : ℕ) : ZMod 2)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjv : j < v := Finset.mem_range.mp hj
        obtain ⟨q, hq⟩ := (pow_dvd_pow 2 (by omega : j + 1 ≤ v)).trans h2v_dvd
        have hmod0 : (k₀ / 2 ^ j) % 2 = 0 := by
          rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]; simp
        simp [hmod0]
      rw [hlow0, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_add]
      ring
    have hQ_unit : IsUnit (Ideal.Quotient.mk _ Q : TruncPolyRing (ZMod 2) 7) := by
      rw [isUnit_truncPolyRing_iff (by decide : 1 ≤ 7)]
      change (Polynomial.evalRingHom (0 : ZMod 2)) Q ≠ 0; dsimp only [Q]
      rw [map_sum, Finset.sum_eq_single 0]
      · simp [hodd_bit]
      · intro r _ hr0; simp [zero_pow hr0]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    let Xbar : TruncPolyRing (ZMod 2) 7 := Ideal.Quotient.mk _ Polynomial.X
    have hbar_eq : barNat k₀ = Xbar ^ v * Ideal.Quotient.mk _ Q := by
      change Ideal.Quotient.mk _ (polyNat k₀) = _; rw [hpoly_fac, map_mul, map_pow]
    let suffMap : (Fin v → ZMod 2) → TruncPolyRing (ZMod 2) 7 := fun tail ↦
      Ideal.Quotient.mk _ (∑ r ∈ Finset.range v,
        Polynomial.monomial (7 - v + r) (if hr : r < v then tail ⟨r, hr⟩ else 0))
    have hsub_s : (Finset.univ.filter fun δ : TruncPolyRing (ZMod 2) 7 ↦ δ * barNat k₀ = 0) ⊆
        Finset.univ.image suffMap := by
      intro δ hδ
      have hmul0 : δ * (Xbar ^ v * Ideal.Quotient.mk _ Q) = 0 := by
        rw [← hbar_eq]; exact (Finset.mem_filter.mp hδ).2
      obtain ⟨uQ, huQ⟩ := hQ_unit
      have hXv0 : δ * Xbar ^ v = 0 := by
        calc
          δ * Xbar ^ v = (δ * (Xbar ^ v * (uQ : TruncPolyRing (ZMod 2) 7))) * (uQ⁻¹ : _) := by
              rw [← mul_assoc, mul_assoc (δ * Xbar ^ v), ← Units.val_mul,
                mul_inv_cancel, Units.val_one, mul_one]
          _ = 0 := by rw [huQ, hmul0, zero_mul]
      have hlow_zero : ∀ j < 7 - v, truncCoeff δ j = 0 := by
        intro j hj
        have hmk_δ := mk_sum_truncCoeff (by decide : 1 ≤ 7) δ
        have hX7_dvd : Polynomial.X ^ 7 ∣
            (∑ l ∈ Finset.range 7, Polynomial.monomial l (truncCoeff δ l)) * Polynomial.X ^ v := by
          have h0 : (Ideal.Quotient.mk _ ((∑ l ∈ Finset.range 7,
              Polynomial.monomial l (truncCoeff δ l)) * Polynomial.X ^ v) :
              TruncPolyRing (ZMod 2) 7) = 0 := by
            rw [map_mul, map_pow, hmk_δ]; exact hXv0
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        have hcoeff0 : ((∑ l ∈ Finset.range 7, Polynomial.monomial l (truncCoeff δ l)) *
            Polynomial.X ^ v).coeff (j + v) = 0 := by
          obtain ⟨R, hR⟩ := hX7_dvd
          rw [hR, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        rw [Polynomial.coeff_mul_X_pow, ← Polynomial.lcoeff_apply, map_sum,
          Finset.sum_eq_single j] at hcoeff0
        · simpa using hcoeff0
        · intro l _ hlj
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
            ite_eq_right hlj]
        · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
      refine Finset.mem_image.mpr ⟨fun r ↦ truncCoeff δ (7 - v + r.1), Finset.mem_univ _, ?_⟩
      dsimp only [suffMap]; conv_rhs => rw [← mk_sum_truncCoeff (by decide : 1 ≤ 7) δ]
      congr 1
      have hr7 : Finset.range 7 = Finset.range ((7 - v) + v) := congrArg Finset.range (by omega)
      rw [hr7, Finset.sum_range_add]
      have hz0 : (∑ j ∈ Finset.range (7 - v), Polynomial.monomial j (truncCoeff δ j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hlow_zero j (Finset.mem_range.mp hj), map_zero]
      rw [hz0, zero_add]
      exact Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
    rw [h128_eq, hgcd]
    exact (Finset.card_le_card hsub_s).trans (Finset.card_image_le.trans_eq (by simp))
  let dirVec : Fin 192 → Fin 2 → TruncPolyRing (ZMod 2) 7 := fun m ↦
    if m.1 < 128 then ![1, barNat m.1]
    else ![Ideal.Quotient.mk _ Polynomial.X * barNat (m.1 - 128), 1]
  have huni : ∀ m : Fin 192, IsUnimodularTruncPoly (ZMod 2) 7 2 (dirVec m) := fun m ↦ by
    by_cases hm : m.1 < 128
    · exact isUnimodularTruncPoly_iff.mpr ⟨0, by simp [dirVec, hm]⟩
    · exact isUnimodularTruncPoly_iff.mpr ⟨1, by simp [dirVec, hm]⟩
  let dir : Fin 192 → ProjectiveSpaceTruncPoly (ZMod 2) 7 2 := fun m ↦
    Quotient.mk (truncPolyUnitSetoid (ZMod 2) 7 2) ⟨dirVec m, huni m⟩
  choose a ha using (isKakeyaTruncPoly_iff (by decide : 1 ≤ 7)).mp hS'
  let L : Fin 192 → Finset (Fin 2 → TruncPolyRing (ZMod 2) 7) := fun m ↦
    projectiveLineTruncPoly (by decide : 1 ≤ 7) (a (dir m)) (dir m)
  let detNat : Fin 192 → Fin 192 → ℕ := fun m₁ m₂ ↦
    if m₁.1 < 128 then (if m₂.1 < 128 then m₁.1 ^^^ m₂.1 else 1)
    else (if m₂.1 < 128 then 1 else 2 * ((m₁.1 - 128) ^^^ (m₂.1 - 128)))
  have hgcd_eq : ∀ m₁ m₂ : Fin 192, Nat.gcd (detNat m₁ m₂) 128 = detGcd128 m₁.1 m₂.1 :=
    fun m₁ m₂ ↦ (detGcd128_eq_xor m₁.1 m₂.1).symm
  have hinter_pair : ∀ m₁ m₂ : Fin 192, (L m₁ ∩ L m₂).card ≤ detGcd128 m₁.1 m₂.1 := by
    intro m₁ m₂
    rcases (L m₁ ∩ L m₂).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [hemp]
    obtain ⟨hx₀1, hx₀2⟩ := Finset.mem_inter.mp hx₀
    have hL_eq : ∀ m, L m = affineLineTruncPoly (by decide : 1 ≤ 7) (a (dir m)) (dirVec m) :=
      fun m ↦ projectiveLineTruncPoly_mk (by decide : 1 ≤ 7) _ _ _
    rw [hL_eq] at hx₀1 hx₀2
    obtain ⟨t₀, ht₀⟩ := (mem_affineLineTruncPoly_iff (by decide : 1 ≤ 7)).mp hx₀1
    obtain ⟨s₀, hs₀⟩ := (mem_affineLineTruncPoly_iff (by decide : 1 ≤ 7)).mp hx₀2
    let det : TruncPolyRing (ZMod 2) 7 :=
      dirVec m₁ 0 * dirVec m₂ 1 - dirVec m₁ 1 * dirVec m₂ 0
    let kerFin := Finset.univ.filter fun δ : TruncPolyRing (ZMod 2) 7 ↦ δ * det = 0
    have hmap_sub : (L m₁ ∩ L m₂) ⊆ kerFin.image fun δ ↦ a (dir m₁) + (t₀ + δ) • dirVec m₁ := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      rw [hL_eq] at hx1 hx2
      obtain ⟨t, rfl⟩ := (mem_affineLineTruncPoly_iff (by decide : 1 ≤ 7)).mp hx1
      obtain ⟨s, hs⟩ := (mem_affineLineTruncPoly_iff (by decide : 1 ≤ 7)).mp hx2
      refine Finset.mem_image.mpr ⟨t - t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hdiff : (t - t₀) • dirVec m₁ = (s - s₀) • dirVec m₂ := by
          ext i
          have hi1 := congrFun hs i; have hi0 := congrFun (ht₀.trans hs₀.symm) i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi0 ⊢
          calc
            (t - t₀) * dirVec m₁ i = (a (dir m₁) i + t * dirVec m₁ i) -
                (a (dir m₁) i + t₀ * dirVec m₁ i) := by ring
            _ = (a (dir m₂) i + s * dirVec m₂ i) - (a (dir m₂) i + s₀ * dirVec m₂ i) := by
                rw [← hi1, hi0]
            _ = (s - s₀) * dirVec m₂ i := by ring
        have h0 := congrFun hdiff 0; have h1 := congrFun hdiff 1
        simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
        dsimp only [det]; linear_combination dirVec m₂ 1 * h0 - dirVec m₂ 0 * h1
      · rw [add_sub_cancel]
    have hsub_xor : ∀ b₁ b₂ : ℕ, barNat b₁ - barNat b₂ = barNat (b₁ ^^^ b₂) := by
      intro b₁ b₂; dsimp only [barNat, polyNat]; rw [← map_sub]; congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hxor_bit : ((b₁ ^^^ b₂) / 2 ^ j) % 2 = (b₁ / 2 ^ j) % 2 ^^^ (b₂ / 2 ^ j) % 2 := by
        rw [Nat.xor_div_two_pow]
        simpa using Nat.xor_mod_two_pow (a := b₁ / 2 ^ j) (b := b₂ / 2 ^ j) (n := 1)
      rw [← map_sub, hxor_bit]
      have hb1 : (b₁ / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hb2 : (b₂ / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
      congr 1
      interval_cases (b₁ / 2 ^ j) % 2 <;> interval_cases (b₂ / 2 ^ j) % 2 <;> decide
    have hker_of_unit : IsUnit det → kerFin.card ≤ 1 := by
      rintro ⟨u, hu⟩
      have hker_sub1 : kerFin ⊆ {0} := fun δ hδ ↦ by
        rw [Finset.mem_singleton]
        calc
          δ = (δ * (u : TruncPolyRing (ZMod 2) 7)) * (u⁻¹ : _) := by
              rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ = 0 := by rw [hu, (Finset.mem_filter.mp hδ).2, zero_mul]
      exact (Finset.card_le_card hker_sub1).trans_eq (by simp)
    have hcX0 : truncPolyConstCoeff (by decide : 1 ≤ 7)
        (Ideal.Quotient.mk _ Polynomial.X : TruncPolyRing (ZMod 2) 7) = 0 := by
      change (Polynomial.X : (ZMod 2)[X]).eval 0 = 0; simp
    have hker_le : kerFin.card ≤ Nat.gcd (detNat m₁ m₂) 128 := by
      by_cases hm₁ : m₁.1 < 128 <;> by_cases hm₂ : m₂.1 < 128
      · have hdet_eq : det = barNat (m₁.1 ^^^ m₂.1) := by
          have hdet0 : det = barNat m₂.1 - barNat m₁.1 := by simp [det, dirVec, hm₁, hm₂]
          rw [hdet0, hsub_xor, Nat.xor_comm]
        simpa [kerFin, detNat, hm₁, hm₂, hdet_eq] using
          hker_gcd (m₁.1 ^^^ m₂.1) (Nat.xor_lt_two_pow (n := 7) hm₁ hm₂)
      · have hunit_det : IsUnit det := by
          rw [isUnit_truncPolyRing_iff (by decide : 1 ≤ 7)]
          simp [det, dirVec, hm₁, hm₂, hcX0]
        simpa [detNat, hm₁, hm₂] using hker_of_unit hunit_det
      · have hunit_det : IsUnit det := by
          rw [isUnit_truncPolyRing_iff (by decide : 1 ≤ 7)]
          simp [det, dirVec, hm₁, hm₂, hcX0]
        simpa [detNat, hm₁, hm₂] using hker_of_unit hunit_det
      · have hdet_eq : det = barNat (2 * ((m₁.1 - 128) ^^^ (m₂.1 - 128))) := by
          let a₁ := m₁.1 - 128; let a₂ := m₂.1 - 128
          have hmulX : (Ideal.Quotient.mk _ Polynomial.X : TruncPolyRing (ZMod 2) 7) *
              barNat (a₁ ^^^ a₂) = barNat (2 * (a₁ ^^^ a₂)) := by
            dsimp only [barNat, polyNat]
            rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
            refine ⟨Polynomial.C ((((a₁ ^^^ a₂) / 2 ^ 6) % 2 : ℕ) : ZMod 2), ?_⟩
            rw [Finset.sum_range_succ (n := 6), Finset.sum_range_succ' (n := 6)]
            simp only [pow_zero, Nat.div_one, Nat.mul_mod_right, Nat.cast_zero, map_zero, add_zero,
              pow_succ', ← Nat.div_div_eq_div_mul,
              Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
            rw [mul_add, Finset.mul_sum]
            have hshift : (∑ x ∈ Finset.range 6, Polynomial.X *
                Polynomial.monomial x ((((a₁ ^^^ a₂) / 2 ^ x) % 2 : ℕ) : ZMod 2)) =
                ∑ x ∈ Finset.range 6,
                  Polynomial.monomial (x + 1) ((((a₁ ^^^ a₂) / 2 ^ x) % 2 : ℕ) : ZMod 2) :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
                  pow_succ']; ring
            rw [hshift, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']; ring
          have hdet0 : det = (Ideal.Quotient.mk _ Polynomial.X : TruncPolyRing (ZMod 2) 7) *
              (barNat a₁ - barNat a₂) := by
            simp only [det, dirVec, hm₁, hm₂, ↓reduceIte, Matrix.cons_val_zero,
              Matrix.cons_val_one, mul_one, one_mul, a₁, a₂]; ring
          rw [hdet0, hsub_xor, hmulX]
        have hlt128 : 2 * ((m₁.1 - 128) ^^^ (m₂.1 - 128)) < 128 := by
          have := Nat.xor_lt_two_pow (n := 6) (by omega : m₁.1 - 128 < 64)
            (by omega : m₂.1 - 128 < 64)
          omega
        simpa [kerFin, detNat, hm₁, hm₂, hdet_eq] using hker_gcd _ hlt128
    rw [← hgcd_eq]
    exact (Finset.card_le_card hmap_sub).trans (Finset.card_image_le.trans hker_le)
  have hinter_sum :
      (∑ m₁ : Fin 192, ∑ m₂ ∈ Finset.univ.erase m₁, (L m₁ ∩ L m₂).card) ≤ 98304 :=
    (Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ hinter_pair m₁ m₂).trans
      detGcd128_sum_fin_le
  have hcs := card_ge_of_uniform_lines L (fun m ↦ ha (dir m))
    (fun m ↦ by simpa using card_projectiveLineTruncPoly (by decide : 1 ≤ 7) (a (dir m)) (dir m))
    hinter_sum
  have hmid : (∑ i ∈ Finset.range n,
      ((Fintype.card Fq ^ (k * (i + 1)) : ℕ) : ℝ) /
        ((k : ℝ) * (1 - 1 / (Fintype.card Fq : ℝ))) ^ i) = 33664 / 7 := by
    rw [hk7]; simp only [n, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fq,
      ZMod.card]
    norm_num
  norm_num [Fq, ZMod.card] at hcs
  rw [hmid]; linarith

end Papers.arxiv_2110_14889
