module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Habibul Islam, Edgar Martínez-Moro, and Om Prakash, "Cyclic codes over a non-chain ring
R_{e,q} and their application to LCD codes", arXiv:2106.07962 (v1),
https://arxiv.org/abs/2106.07962. Original paper copyright (c) 2021 Habibul Islam, Edgar
Martínez-Moro, and Om Prakash, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2106_07962.GrayMap

/-!
# Cyclic Codes over $R_{e,q}$

Structure theory of cyclic codes of length $n$ over
$R_{e,q} = \mathbb{F}_q[u]/\langle u^e - 1\rangle$, covering Definition 3.1, Theorem 3, Theorem 4
(Hill), Theorem 5, Theorem 6, Corollary 3.1, and Corollary 3.2 of Islam, Martínez-Moro, and
Prakash (`arXiv:2106.07962v1`, Section 3).

## Main declarations

- `Papers.arxiv_2106_07962.isCyclicCode_ringR_iff`,
  `Papers.arxiv_2106_07962.isCyclicCode_ringR_iff_coord`: Definition 3.1 characterizing cyclic
  codes over $R_{e,q}$ by right cyclic shift $\sigma(c) = (c_{n-1}, c_0, \dots, c_{n-2})$.
- `Papers.arxiv_2106_07962.isCyclicCode_ringR_iff_exists_ideal`: Theorem 3 identifying cyclic
  codes of length $n$ over $R_{e,q}$ with ideals of $R_{e,q}[x]/\langle x^n - 1\rangle$.
- `Papers.arxiv_2106_07962.theorem_4_cyclic_field_generator_and_dual`: Theorem 4 (Hill)
  giving the unique monic generator polynomial $g \mid x^n - 1$ of a cyclic code over a field
  and the reciprocal generator $h^*$ of its Euclidean dual where $x^n - 1 = g h$.
- `Papers.arxiv_2106_07962.isCyclicCode_iff_forall_component`,
  `Papers.arxiv_2106_07962.isCyclicCode_directSumRingCode_iff`,
  `Papers.arxiv_2106_07962.theorem_5_cyclic_decomposition`: Theorem 5 showing that
  $\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ is cyclic iff every component
  $\mathcal{C}_i$ is cyclic over $\mathbb{F}_q$.
- `Papers.arxiv_2106_07962.crtGenPoly`,
  `Papers.arxiv_2106_07962.cyclicCodeOfGenPoly_ringR_eq_directSumRingCode`,
  `Papers.arxiv_2106_07962.theorem_6_cyclic_generator_poly`: CRT generator polynomial
  $g(x) = \sum_{i=1}^e \mu_i g_i(x)$, component decomposition of `cyclicCodeOfGenPoly`, and
  Theorem 6 with CRT-monic and monic uniqueness.
- `Papers.arxiv_2106_07962.polyQuotRingRCrtEquiv`,
  `Papers.arxiv_2106_07962.cyclicCode_isPrincipal_ringR`,
  `Papers.arxiv_2106_07962.isPrincipalIdealRing_polyQuot_ringR`: Corollary 3.1 showing every
  cyclic code is principally generated and $R_{e,q}[x]/\langle x^n - 1\rangle$ is a principal
  ideal ring.
- `Papers.arxiv_2106_07962.corollary_3_2_cyclic_dual`: Corollary 3.2 giving cyclicity,
  CRT decomposition, reciprocal generator $\sum_{i=1}^e \mu_i h_i^*(x)$, and cardinality
  $|\mathcal{C}^\perp| = q^{\sum_{i=1}^e \deg g_i}$ of the Euclidean dual.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.07962v1`, Section 3):
- Definition 3.1 (`main.tex:289-292`): `isCyclicCode_ringR_iff`,
  `isCyclicCode_ringR_iff_coord`, `cyclicQuotLinearEquiv_ringR_apply_eq_sum`.
- Theorem 3 (`main.tex:295-297`): `isCyclicCode_ringR_iff_exists_ideal`.
- Theorem 4 (``, `main.tex:305-307`):
  `theorem_4_cyclic_field_generator_and_dual`.
- Theorem 5 (``, `main.tex:310-312`): `isCyclicCode_iff_forall_component`,
  `isCyclicCode_directSumRingCode_iff`, `theorem_5_cyclic_decomposition`.
- Theorem 6 (``, `main.tex:322-324`): `crtGenPoly`,
  `cyclicCodeOfGenPoly_ringR_eq_directSumRingCode`, `theorem_6_cyclic_generator_poly`.
- Corollary 3.1 (`main.tex:331-333`): `cyclicCode_isPrincipal_ringR`,
  `isPrincipalIdealRing_polyQuot_ringR`.
- Corollary 3.2 (`main.tex:335-341`): `card_cyclic_ringR_eq`,
  `card_euclideanDual_cyclic_ringR`, `corollary_3_2_cyclic_dual`.

## Formalization Notes

None for Section 3.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2106_07962

/-! ### Definition 3.1 and Theorem 3: cyclic codes as ideals of $R_{e,q}[x]/\langle x^n-1\rangle$
-/

section CyclicDefinition

variable {F : Type*} [Field F] {e : ℕ}

/-- Explicit coordinate formula for the right cyclic shift $\sigma(c) = (c_{n-1}, c_0, \dots,
c_{n-2})$ on $R_{e,q}^n$ (`main.tex:290`). -/
theorem cyclicShift_ringR_eq_ite {n : ℕ} [NeZero n] (c : Fin n → RingR F e) (i : Fin n) :
    TauCeti.cyclicShift (RingR F e) n c i =
      if (i : ℕ) = 0 then
        c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      else
        c ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  rw [TauCeti.cyclicShift_apply]
  have hpos : 0 < n := NeZero.pos n
  split_ifs with h
  · congr 1
    refine Fin.ext ?_
    rw [TauCeti.cyclicShiftPerm_symm_apply_val, h, zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos)]
  · congr 1
    refine Fin.ext ?_
    rw [TauCeti.cyclicShiftPerm_symm_apply_val]
    have hi : 0 < (i : ℕ) := Nat.pos_of_ne_zero h
    rw [show (i : ℕ) + (n - 1) = ((i : ℕ) - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- **Definition 3.1 (`main.tex:289-291`)**: a linear code $\mathcal{C} \subseteq R_{e,q}^n$ is
cyclic if and only if $\sigma(c) \in \mathcal{C}$ for every $c \in \mathcal{C}$. -/
theorem isCyclicCode_ringR_iff {n : ℕ} (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    TauCeti.IsCyclicCode C ↔ ∀ c ∈ C, TauCeti.cyclicShift (RingR F e) n c ∈ C :=
  TauCeti.isCyclicCode_iff

/-- Explicit coordinate-shift formulation of Definition 3.1 (`main.tex:289-291`): $\mathcal{C}$ is
cyclic iff $(c_{n-1}, c_0, \dots, c_{n-2}) \in \mathcal{C}$ whenever $c \in \mathcal{C}$. -/
theorem isCyclicCode_ringR_iff_coord {n : ℕ} [NeZero n]
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    TauCeti.IsCyclicCode C ↔
      ∀ c ∈ C, (fun i : Fin n ↦
        if (i : ℕ) = 0 then c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        else c ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) ∈ C := by
  rw [isCyclicCode_ringR_iff]
  refine forall₂_congr fun c _ ↦ ?_
  have heq : TauCeti.cyclicShift (RingR F e) n c = (fun i : Fin n ↦
      if (i : ℕ) = 0 then c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      else c ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :=
    funext (cyclicShift_ringR_eq_ite c)
  rw [heq]

/-- Explicit polynomial-sum form of the identification $c \mapsto \sum_{i=0}^{n-1} c_i x^i
\pmod{x^n - 1}$ (`main.tex:292`). -/
theorem cyclicQuotLinearEquiv_ringR_apply_eq_sum {n : ℕ} [NeZero n] (c : Fin n → RingR F e) :
    TauCeti.cyclicQuotLinearEquiv (RingR F e) n c =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (RingR F e)[X]))
        (∑ i : Fin n, C (c i) * X ^ (i : ℕ)) := by
  rw [TauCeti.cyclicQuotLinearEquiv_apply, TauCeti.codewordToPoly_def]
  change Ideal.Quotient.mk _ (∑ i : Fin n, Polynomial.monomial (i : ℕ) (c i)) = _
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (Polynomial.C_mul_X_pow_eq_monomial).symm

/-- **Theorem 3 (`main.tex:295-297`)**: a linear code $\mathcal{C}$ of length $n$ over $R_{e,q}$
is cyclic if and only if its image under the polynomial identification is an ideal of
$R_{e,q}[x]/\langle x^n - 1\rangle$. -/
theorem isCyclicCode_ringR_iff_exists_ideal {n : ℕ} [NeZero n]
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    TauCeti.IsCyclicCode C ↔
      ∃ I : Ideal ((RingR F e)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (RingR F e)[X])),
        C.map (TauCeti.cyclicQuotLinearEquiv (RingR F e) n).toLinearMap =
          I.restrictScalars (RingR F e) :=
  TauCeti.LinearCode.isCyclicCode_iff_exists_ideal C

end CyclicDefinition

/-! ### Theorem 4 (``): cyclic codes over a field $\mathbb{F}_q$ -/

section CyclicField

/-- **Theorem 4 (``, Hill, `main.tex:305-307`)**: over a field $F$
($n \neq 0$), every cyclic code $\mathcal{C}$ of length $n$ admits a unique monic generator
polynomial $g \in F[x]$ with $g \mid x^n - 1$ and $\mathcal{C} = \langle g(x)\rangle$, and for
any $h \in F[x]$ with $g(x) h(x) = x^n - 1$, the Euclidean dual satisfies
$\mathcal{C}^\perp = \langle h^*(x)\rangle$. -/
theorem theorem_4_cyclic_field_generator_and_dual {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    (∃! g : F[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ C = TauCeti.cyclicCodeOfGenPoly n g) ∧
      (∀ g h : F[X], C = TauCeti.cyclicCodeOfGenPoly n g → g * h = X ^ n - 1 →
        C.euclideanDual = TauCeti.cyclicCodeOfGenPoly n h.reverse) := by
  refine ⟨TauCeti.LinearCode.existsUnique_monic_dvd_cyclicCodeOfGenPoly C hC, ?_⟩
  intro g h hCg hgh
  rw [hCg]
  exact TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq (by rw [mul_comm]; exact hgh)

end CyclicField

/-! ### Theorem 5 (``): CRT decomposition of cyclicity -/

section CyclicDecomposition

variable {F : Type*} [Field F] {e : ℕ}

private lemma cyclicShift_algebraMap_mul_crtIdempotent (α : Fin e → F) (n : ℕ)
    (s : Fin n → F) (i : Fin e) :
    TauCeti.cyclicShift (RingR F e) n
        (fun j ↦ algebraMap F (RingR F e) (s j) * crtIdempotent α i) =
      fun j ↦ algebraMap F (RingR F e) (TauCeti.cyclicShift F n s j) * crtIdempotent α i := by
  ext j
  rw [TauCeti.cyclicShift_apply, TauCeti.cyclicShift_apply]

private lemma ringRCrtEquiv_cyclicShift [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} (v : Fin n → RingR F e) (i : Fin e) :
    (fun j ↦ ringRCrtEquiv α hα hroots (TauCeti.cyclicShift (RingR F e) n v j) i) =
      TauCeti.cyclicShift F n (fun j ↦ ringRCrtEquiv α hα hroots (v j) i) := by
  ext j
  rw [TauCeti.cyclicShift_apply, TauCeti.cyclicShift_apply]

/-- A linear code $\mathcal{C}$ of length $n$ over $R_{e,q}$ is cyclic if and only if each
component code $\mathcal{C}_i$ is cyclic over $\mathbb{F}_q$ (`main.tex:310-312`). -/
theorem isCyclicCode_iff_forall_component [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    TauCeti.IsCyclicCode C ↔ ∀ i : Fin e, TauCeti.IsCyclicCode (componentCode α C i) := by
  constructor
  · intro hC i s hs
    rw [mem_componentCode] at hs ⊢
    have hshift := hC _ hs
    rwa [cyclicShift_algebraMap_mul_crtIdempotent] at hshift
  · intro hcomp v hv
    have hv' : v ∈ directSumRingCode α hα hroots (componentCode α C) := by
      rwa [directSumRingCode_componentCode]
    rw [mem_directSumRingCode] at hv'
    have hshift_mem :
        TauCeti.cyclicShift (RingR F e) n v ∈
          directSumRingCode α hα hroots (componentCode α C) := by
      rw [mem_directSumRingCode]
      intro i
      rw [ringRCrtEquiv_cyclicShift]
      exact hcomp i _ (hv' i)
    rwa [directSumRingCode_componentCode] at hshift_mem

/-- Direct-sum form of Theorem 5: $\bigoplus_{i=1}^e \mu_i A_i$ is cyclic if and only if each
$A_i$ is cyclic over $\mathbb{F}_q$. -/
theorem isCyclicCode_directSumRingCode_iff [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) :
    TauCeti.IsCyclicCode (directSumRingCode α hα hroots comp) ↔
      ∀ i : Fin e, TauCeti.IsCyclicCode (comp i) := by
  rw [isCyclicCode_iff_forall_component α hα hroots]
  refine forall_congr' fun i ↦ ?_
  rw [componentCode_directSumRingCode]

/-- **Theorem 5 (``, `main.tex:310-312`)**: every linear code $\mathcal{C}$ of
length $n$ over $R_{e,q}$ decomposes as $\bigoplus_{i=1}^e \mu_i \mathcal{C}_i$, and
$\mathcal{C}$ is cyclic if and only if each component $\mathcal{C}_i$ is cyclic over
$\mathbb{F}_q$. -/
theorem theorem_5_cyclic_decomposition [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    C = directSumRingCode α hα hroots (componentCode α C) ∧
      (TauCeti.IsCyclicCode C ↔ ∀ i : Fin e, TauCeti.IsCyclicCode (componentCode α C i)) :=
  ⟨(directSumRingCode_componentCode α hα hroots C).symm,
    isCyclicCode_iff_forall_component α hα hroots C⟩

end CyclicDecomposition

/-! ### Theorem 6 (``): CRT generator polynomial over $R_{e,q}$ -/

section CyclicGeneratorPoly

variable {F : Type*} [Field F] {e : ℕ}

/-- The CRT generator polynomial $\sum_{i=0}^{e-1} \mu_i g_i(x) \in R_{e,q}[x]$ associated with
component polynomials $g_i \in \mathbb{F}_q[x]$. -/
noncomputable def crtGenPoly (α : Fin e → F) (g : Fin e → F[X]) : (RingR F e)[X] :=
  ∑ i : Fin e, Polynomial.C (crtIdempotent α i) * (g i).map (algebraMap F (RingR F e))

/-- Unapplied defining equation for `crtGenPoly`. -/
theorem crtGenPoly_def (α : Fin e → F) :
    crtGenPoly α = fun g : Fin e → F[X] ↦
      ∑ i : Fin e, Polynomial.C (crtIdempotent α i) * (g i).map (algebraMap F (RingR F e)) :=
  (rfl)

/-- Pointwise evaluation of `crtGenPoly`. -/
@[simp]
theorem crtGenPoly_apply (α : Fin e → F) (g : Fin e → F[X]) :
    crtGenPoly α g =
      ∑ i : Fin e, Polynomial.C (crtIdempotent α i) * (g i).map (algebraMap F (RingR F e)) :=
  (rfl)

/-- `crtGenPoly` coincides with `(polyRingRCrtEquiv α hα hroots).symm`. -/
theorem crtGenPoly_eq_polyRingRCrtEquiv_symm [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) (g : Fin e → F[X]) :
    crtGenPoly α g = (polyRingRCrtEquiv α hα hroots).symm g := by
  rw [crtGenPoly_apply, polyRingRCrtEquiv_symm_apply]

/-- Sum form of `polyRingRCrtEquiv_symm_apply` for CRT generator polynomials. -/
theorem sum_crtIdempotent_mul_poly [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (g : Fin e → F[X]) :
    (∑ i : Fin e, Polynomial.C (crtIdempotent α i) * (g i).map (algebraMap F (RingR F e))) =
      (polyRingRCrtEquiv α hα hroots).symm g :=
  (polyRingRCrtEquiv_symm_apply α hα hroots g).symm

/-- Applying `polyRingRCrtEquiv` to `crtGenPoly α g` recovers `g`. -/
theorem polyRingRCrtEquiv_crtGenPoly [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (g : Fin e → F[X]) (i : Fin e) :
    polyRingRCrtEquiv α hα hroots (crtGenPoly α g) i = g i := by
  rw [crtGenPoly_eq_polyRingRCrtEquiv_symm α hα hroots,
    (polyRingRCrtEquiv α hα hroots).apply_symm_apply]

/-- `polyRingRCrtEquiv` commutes with `codewordToPoly`. -/
theorem polyRingRCrtEquiv_codewordToPoly [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} (v : Fin n → RingR F e) (i : Fin e) :
    polyRingRCrtEquiv α hα hroots (TauCeti.codewordToPoly v) i =
      TauCeti.codewordToPoly (fun j : Fin n ↦ ringRCrtEquiv α hα hroots (v j) i) := by
  ext k
  rw [polyRingRCrtEquiv_apply_coeff]
  by_cases hk : k < n
  · have h1 : (TauCeti.codewordToPoly v).coeff k = v ⟨k, hk⟩ :=
      TauCeti.coeff_codewordToPoly v ⟨k, hk⟩
    have h2 : (TauCeti.codewordToPoly (fun j : Fin n ↦
        ringRCrtEquiv α hα hroots (v j) i)).coeff k =
        ringRCrtEquiv α hα hroots (v ⟨k, hk⟩) i :=
      TauCeti.coeff_codewordToPoly (fun j : Fin n ↦ ringRCrtEquiv α hα hroots (v j) i) ⟨k, hk⟩
    rw [h1, h2]
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    rw [TauCeti.coeff_codewordToPoly_of_ge v hge,
      TauCeti.coeff_codewordToPoly_of_ge _ hge, map_zero, Pi.zero_apply]

/-- Component decomposition of `TauCeti.cyclicCodeOfGenPoly n g` for arbitrary
$g \in R_{e,q}[x]$. -/
theorem cyclicCodeOfGenPoly_eq_directSumRingCode_polyRingRCrtEquiv [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) (n : ℕ)
    (g : (RingR F e)[X]) :
    TauCeti.cyclicCodeOfGenPoly n g =
      directSumRingCode α hα hroots
        (fun i ↦ TauCeti.cyclicCodeOfGenPoly n (polyRingRCrtEquiv α hα hroots g i)) := by
  ext v
  rw [TauCeti.mem_cyclicCodeOfGenPoly, mem_directSumRingCode,
    dvd_iff_polyRingRCrtEquiv α hα hroots]
  refine forall_congr' fun i ↦ ?_
  rw [polyRingRCrtEquiv_codewordToPoly, TauCeti.mem_cyclicCodeOfGenPoly]

/-- Generator-polynomial code over $R_{e,q}$ induced by $\sum_{i=0}^{e-1} \mu_i g_i(x)$ equals the
CRT direct sum $\bigoplus_{i=0}^{e-1} \mu_i \langle g_i(x)\rangle$. -/
theorem cyclicCodeOfGenPoly_ringR_eq_directSumRingCode [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) (n : ℕ)
    (g_i : Fin e → F[X]) :
    TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_i) =
      directSumRingCode α hα hroots (fun i ↦ TauCeti.cyclicCodeOfGenPoly n (g_i i)) := by
  rw [cyclicCodeOfGenPoly_eq_directSumRingCode_polyRingRCrtEquiv α hα hroots]
  congr 1
  ext1 i
  rw [(polyRingRCrtEquiv α hα hroots).apply_symm_apply]

/-- The $i$-th component code of `TauCeti.cyclicCodeOfGenPoly n g` is generated by the $i$-th CRT
component of $g$. -/
@[simp]
theorem componentCode_cyclicCodeOfGenPoly [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (n : ℕ) (g : (RingR F e)[X]) (i : Fin e) :
    componentCode α (TauCeti.cyclicCodeOfGenPoly n g) i =
      TauCeti.cyclicCodeOfGenPoly n (polyRingRCrtEquiv α hα hroots g i) := by
  rw [cyclicCodeOfGenPoly_eq_directSumRingCode_polyRingRCrtEquiv α hα hroots,
    componentCode_directSumRingCode]

private lemma polyRingRCrtEquiv_apply_eq_map [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (g : (RingR F e)[X]) (i : Fin e) :
    polyRingRCrtEquiv α hα hroots g i =
      g.map ((Pi.evalRingHom (fun _ : Fin e ↦ F) i).comp
        (ringRCrtEquiv α hα hroots).toRingHom) := by
  ext k
  rw [polyRingRCrtEquiv_apply_coeff, Polynomial.coeff_map]
  rfl

/-- Every CRT component of a monic polynomial over $R_{e,q}$ is monic over $\mathbb{F}_q$. -/
theorem monic_polyRingRCrtEquiv_of_monic [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {g : (RingR F e)[X]} (hg : g.Monic) (i : Fin e) :
    (polyRingRCrtEquiv α hα hroots g i).Monic := by
  rw [polyRingRCrtEquiv_apply_eq_map α hα hroots]
  exact hg.map _

/-- Uniqueness of CRT-monic generator polynomials for cyclic codes over $R_{e,q}$. -/
theorem eq_of_cyclicCodeOfGenPoly_eq_crtMonic [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode (RingR F e) (Fin n)} {g_i : Fin e → F[X]}
    (hg_mon : ∀ i : Fin e, (g_i i).Monic) (hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1)
    (hg_comp : ∀ i : Fin e, componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i))
    {g' : (RingR F e)[X]}
    (hg'_mon : ∀ i : Fin e, (polyRingRCrtEquiv α hα hroots g' i).Monic)
    (hg'_dvd : g' ∣ X ^ n - 1) (hg'_eq : C = TauCeti.cyclicCodeOfGenPoly n g') :
    g' = (polyRingRCrtEquiv α hα hroots).symm g_i := by
  apply (polyRingRCrtEquiv α hα hroots).injective
  rw [(polyRingRCrtEquiv α hα hroots).apply_symm_apply]
  ext1 i
  have hdvd' : polyRingRCrtEquiv α hα hroots g' i ∣ X ^ n - 1 := by
    have h := (dvd_iff_polyRingRCrtEquiv α hα hroots g' (X ^ n - 1)).mp hg'_dvd i
    simpa only [polyRingRCrtEquiv_X_pow_sub_one] using h
  have hcomp' : componentCode α C i =
      TauCeti.cyclicCodeOfGenPoly n (polyRingRCrtEquiv α hα hroots g' i) := by
    rw [hg'_eq, componentCode_cyclicCodeOfGenPoly]
  exact (InformationTheory.cyclicCodeOfGenPoly_eq_iff_of_monic (hg'_mon i) hdvd' (hg_mon i)
    (hg_dvd i)).mp (hcomp'.symm.trans (hg_comp i))

/-- Uniqueness of monic generator polynomials dividing $x^n - 1$ for cyclic codes over
$R_{e,q}$. -/
theorem eq_of_cyclicCodeOfGenPoly_eq_monic [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode (RingR F e) (Fin n)} {g_i : Fin e → F[X]}
    (hg_mon : ∀ i : Fin e, (g_i i).Monic) (hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1)
    (hg_comp : ∀ i : Fin e, componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i))
    {g' : (RingR F e)[X]} (hg'_mon : g'.Monic) (hg'_dvd : g' ∣ X ^ n - 1)
    (hg'_eq : C = TauCeti.cyclicCodeOfGenPoly n g') :
    g' = (polyRingRCrtEquiv α hα hroots).symm g_i :=
  eq_of_cyclicCodeOfGenPoly_eq_crtMonic α hα hroots hg_mon hg_dvd hg_comp
    (monic_polyRingRCrtEquiv_of_monic α hα hroots hg'_mon) hg'_dvd hg'_eq

/-- **Theorem 6 (``, `main.tex:322-324`)**: for any cyclic code
$\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ of length $n$ over $R_{e,q}$, there exist
unique monic $g_i \in \mathbb{F}_q[x]$ and cofactors $h_i \in \mathbb{F}_q[x]$ with
$g_i h_i = x^n - 1$ and $\mathcal{C}_i = \langle g_i(x)\rangle$; setting
$g = \sum_{i=1}^e \mu_i g_i(x)$ and $h = \sum_{i=1}^e \mu_i h_i(x)$ yields
$\mathcal{C} = \langle g(x)\rangle$ and $g h = x^n - 1$, and $g$ is the unique generator dividing
$x^n - 1$ with monic CRT components (in particular, the unique monic generator dividing
$x^n - 1$ when it exists). -/
theorem theorem_6_cyclic_generator_poly [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode (RingR F e) (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    ∃ g_i h_i : Fin e → F[X],
      (∀ i : Fin e, (g_i i).Monic ∧ g_i i * h_i i = X ^ n - 1 ∧
        componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i)) ∧
      (∀ g_i' h_i' : Fin e → F[X],
        (∀ i : Fin e, (g_i' i).Monic ∧ g_i' i * h_i' i = X ^ n - 1 ∧
          componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i' i)) →
        g_i' = g_i ∧ h_i' = h_i) ∧
      let g := (polyRingRCrtEquiv α hα hroots).symm g_i
      let h := (polyRingRCrtEquiv α hα hroots).symm h_i
      C = TauCeti.cyclicCodeOfGenPoly n g ∧ g * h = X ^ n - 1 ∧
      (∀ g' : (RingR F e)[X],
        (∀ i : Fin e, (polyRingRCrtEquiv α hα hroots g' i).Monic) →
        g' ∣ X ^ n - 1 → C = TauCeti.cyclicCodeOfGenPoly n g' → g' = g) ∧
      (∀ g' : (RingR F e)[X],
        g'.Monic → g' ∣ X ^ n - 1 → C = TauCeti.cyclicCodeOfGenPoly n g' → g' = g) := by
  have hcomp_cyc := (isCyclicCode_iff_forall_component α hα hroots C).mp hC
  have hex : ∀ i : Fin e,
      ∃! g : F[X], g.Monic ∧ g ∣ X ^ n - 1 ∧
        componentCode α C i = TauCeti.cyclicCodeOfGenPoly n g :=
    fun i ↦ TauCeti.LinearCode.existsUnique_monic_dvd_cyclicCodeOfGenPoly _ (hcomp_cyc i)
  choose g_i hg_prop using fun i ↦ (hex i).exists
  have hex_h : ∀ i : Fin e, ∃ h : F[X], g_i i * h = X ^ n - 1 :=
    fun i ↦ by obtain ⟨h, hh⟩ := (hg_prop i).2.1; exact ⟨h, hh.symm⟩
  choose h_i hh_eq using hex_h
  have hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1 := fun i ↦ (hg_prop i).2.1
  have hg_mon : ∀ i : Fin e, (g_i i).Monic := fun i ↦ (hg_prop i).1
  have hg_comp : ∀ i : Fin e, componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i) :=
    fun i ↦ (hg_prop i).2.2
  refine ⟨g_i, h_i, fun i ↦ ⟨hg_mon i, hh_eq i, hg_comp i⟩, fun g_i' h_i' h' ↦ ?_, ?_⟩
  · have hg'_eq : g_i' = g_i := funext fun i ↦
      (hex i).unique ⟨(h' i).1, ⟨h_i' i, ((h' i).2.1).symm⟩, (h' i).2.2⟩ (hg_prop i)
    have hh'_eq : h_i' = h_i := funext fun i ↦ by
      have hg0 : g_i i ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one (hg_dvd i)
      have hmul : g_i i * h_i' i = g_i i * h_i i :=
        calc g_i i * h_i' i
            = g_i' i * h_i' i := by rw [congrFun hg'_eq i]
          _ = X ^ n - 1 := (h' i).2.1
          _ = g_i i * h_i i := (hh_eq i).symm
      exact mul_left_cancel₀ hg0 hmul
    exact ⟨hg'_eq, hh'_eq⟩
  · dsimp only
    have hC_eq : C = TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_i) := by
      nth_rw 1 [← directSumRingCode_componentCode α hα hroots C]
      rw [cyclicCodeOfGenPoly_ringR_eq_directSumRingCode]
      congr 1
      exact funext hg_comp
    have hmul_eq : (polyRingRCrtEquiv α hα hroots).symm g_i *
        (polyRingRCrtEquiv α hα hroots).symm h_i = X ^ n - 1 := by
      apply (polyRingRCrtEquiv α hα hroots).injective
      rw [map_mul, (polyRingRCrtEquiv α hα hroots).apply_symm_apply,
        (polyRingRCrtEquiv α hα hroots).apply_symm_apply]
      ext1 i
      rw [Pi.mul_apply, polyRingRCrtEquiv_X_pow_sub_one, hh_eq i]
    refine ⟨hC_eq, hmul_eq,
      fun g' hg'_mon hg'_dvd hg'_eq ↦
        eq_of_cyclicCodeOfGenPoly_eq_crtMonic α hα hroots hg_mon hg_dvd hg_comp
          hg'_mon hg'_dvd hg'_eq,
      fun g' hg'_mon hg'_dvd hg'_eq ↦
        eq_of_cyclicCodeOfGenPoly_eq_monic α hα hroots hg_mon hg_dvd hg_comp
          hg'_mon hg'_dvd hg'_eq⟩

end CyclicGeneratorPoly

/-! ### Corollaries 3.1 and 3.2: principal ideal ring property and duals of cyclic codes -/

section CyclicCorollaries

variable {F : Type*} [Field F] {e : ℕ}

/-- CRT quotient ring isomorphism
$R_{e,q}[x]/\langle x^n - 1\rangle \simeq+* (\mathbb{F}_q[x]/\langle x^n - 1\rangle)^e$. -/
noncomputable def polyQuotRingRCrtEquiv [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (n : ℕ) :
    ((RingR F e)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (RingR F e)[X])) ≃+*
      (Fin e → F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) :=
  let φ : (RingR F e)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (RingR F e)[X]) →+*
      (Fin e → F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) :=
    Ideal.Quotient.lift (Ideal.span ({X ^ n - 1} : Set (RingR F e)[X]))
      (RingHom.pi fun i : Fin e ↦
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X]))).comp
          ((Pi.evalRingHom (fun _ : Fin e ↦ F[X]) i).comp
            (polyRingRCrtEquiv α hα hroots).toRingHom))
      fun f hf ↦ by
        rw [Ideal.mem_span_singleton, dvd_iff_polyRingRCrtEquiv α hα hroots] at hf
        ext i
        rw [RingHom.pi_apply, Pi.zero_apply]
        change Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X]))
          (polyRingRCrtEquiv α hα hroots f i) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        simpa only [polyRingRCrtEquiv_X_pow_sub_one] using hf i
  { toFun := φ
    invFun := fun q ↦ Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (RingR F e)[X]))
      ((polyRingRCrtEquiv α hα hroots).symm (fun i ↦ Quotient.out (q i)))
    left_inv := fun x ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (RingR F e)[X]))
          ((polyRingRCrtEquiv α hα hroots).symm
            (fun i ↦ Quotient.out (φ (Ideal.Quotient.mk _ f) i))) =
        Ideal.Quotient.mk _ f
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, dvd_iff_polyRingRCrtEquiv α hα hroots]
      intro i
      rw [polyRingRCrtEquiv_X_pow_sub_one, map_sub, Pi.sub_apply,
        (polyRingRCrtEquiv α hα hroots).apply_symm_apply, ← Ideal.mem_span_singleton,
        ← Ideal.Quotient.eq]
      exact Quotient.out_eq (φ (Ideal.Quotient.mk _ f) i)
    right_inv := fun q ↦ by
      ext i
      change Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X]))
          (polyRingRCrtEquiv α hα hroots
            ((polyRingRCrtEquiv α hα hroots).symm (fun j ↦ Quotient.out (q j))) i) = q i
      rw [(polyRingRCrtEquiv α hα hroots).apply_symm_apply]
      exact Quotient.out_eq (q i)
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

/-- Defining equation for `polyQuotRingRCrtEquiv` on quotient representatives. -/
theorem polyQuotRingRCrtEquiv_def [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (n : ℕ) (f : (RingR F e)[X]) :
    polyQuotRingRCrtEquiv α hα hroots n
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (RingR F e)[X])) f) =
      fun i ↦ Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X]))
        (polyRingRCrtEquiv α hα hroots f i) := by
  ext i
  rfl

/-- Evaluation of `polyQuotRingRCrtEquiv` on quotient representatives. -/
@[simp]
theorem polyQuotRingRCrtEquiv_mk [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (n : ℕ) (f : (RingR F e)[X]) (i : Fin e) :
    polyQuotRingRCrtEquiv α hα hroots n
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (RingR F e)[X])) f) i =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X]))
        (polyRingRCrtEquiv α hα hroots f i) :=
  (rfl)

/-- Evaluation of `(polyQuotRingRCrtEquiv α hα hroots n).symm` on quotient representatives. -/
@[simp]
theorem polyQuotRingRCrtEquiv_symm_mk [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (n : ℕ) (p : Fin e → F[X]) :
    (polyQuotRingRCrtEquiv α hα hroots n).symm
        (fun i ↦ Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (p i)) =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (RingR F e)[X]))
        ((polyRingRCrtEquiv α hα hroots).symm p) := by
  apply (polyQuotRingRCrtEquiv α hα hroots n).injective
  rw [(polyQuotRingRCrtEquiv α hα hroots n).apply_symm_apply]
  ext i
  rw [polyQuotRingRCrtEquiv_mk, (polyRingRCrtEquiv α hα hroots).apply_symm_apply]

/-- **Corollary 3.1, part 1 (`main.tex:331-333`)**: every cyclic code of length $n$ over $R_{e,q}$
is principally generated by a divisor $g \mid x^n - 1$. -/
theorem cyclicCode_isPrincipal_ringR [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode (RingR F e) (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    ∃ g : (RingR F e)[X], g ∣ X ^ n - 1 ∧ C = TauCeti.cyclicCodeOfGenPoly n g ∧
      C.map (TauCeti.cyclicQuotLinearEquiv (RingR F e) n).toLinearMap =
        (Ideal.span ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (RingR F e)[X])) g} :
          Set ((RingR F e)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (RingR F e)[X])))).restrictScalars
          (RingR F e) := by
  obtain ⟨g_i, h_i, _, _, hC_eq, hmul_eq, _, _⟩ :=
    theorem_6_cyclic_generator_poly α hα hroots hC
  set g := (polyRingRCrtEquiv α hα hroots).symm g_i
  have hdvd : g ∣ X ^ n - 1 := ⟨(polyRingRCrtEquiv α hα hroots).symm h_i, hmul_eq.symm⟩
  refine ⟨g, hdvd, hC_eq, ?_⟩
  rw [hC_eq]
  exact TauCeti.map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv hdvd

/-- **Corollary 3.1, part 2 (`main.tex:332-333`)**: $R_{e,q}[x]/\langle x^n - 1\rangle$ is a
principal ideal ring. -/
theorem isPrincipalIdealRing_polyQuot_ringR [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) (n : ℕ) :
    IsPrincipalIdealRing ((RingR F e)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (RingR F e)[X])) := by
  have hcomp : ∀ i : Fin e,
      IsPrincipalIdealRing (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) := fun _ ↦
    IsPrincipalIdealRing.of_surjective
      (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X]))) Ideal.Quotient.mk_surjective
  have hpi : IsPrincipalIdealRing (Fin e → F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) :=
    isPrincipalIdealRing_pi_iff.mpr hcomp
  exact IsPrincipalIdealRing.of_surjective
    (polyQuotRingRCrtEquiv α hα hroots n).symm.toRingHom
    (polyQuotRingRCrtEquiv α hα hroots n).symm.surjective

/-- Cardinality of a field cyclic code `TauCeti.cyclicCodeOfGenPoly n g` over a finite field. -/
theorem card_cyclicCodeOfGenPoly_eq [Fintype F] {n : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    Nat.card (TauCeti.cyclicCodeOfGenPoly n g) = Fintype.card F ^ (n - g.natDegree) := by
  let _ : Module.Finite F (TauCeti.cyclicCodeOfGenPoly n g) :=
    Module.Finite.of_injective (TauCeti.cyclicCodeOfGenPoly n g).subtype Subtype.val_injective
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    TauCeti.finrank_cyclicCodeOfGenPoly hg]

/-- Cardinality formula $|\mathcal{C}| = q^{\sum_{i=1}^e (n - \deg g_i)}$ for a cyclic code over
$R_{e,q}$. -/
theorem card_cyclic_ringR_eq [Fintype F] [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) {g_i : Fin e → F[X]}
    (hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1)
    (hg : ∀ i : Fin e, componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i)) :
    Nat.card C = Fintype.card F ^ ∑ i : Fin e, (n - (g_i i).natDegree) := by
  rw [card_eq_prod_card_componentCode α hα hroots C]
  have hprod : (∏ i : Fin e, Nat.card (componentCode α C i)) =
      ∏ i : Fin e, Fintype.card F ^ (n - (g_i i).natDegree) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hg i, card_cyclicCodeOfGenPoly_eq (hg_dvd i)]
  rw [hprod, Finset.prod_pow_eq_pow_sum]

/-- Cardinality formula $|\mathcal{C}^\perp| = q^{\sum_{i=1}^e \deg g_i}$ for the Euclidean dual
of a cyclic code over $R_{e,q}$ (`main.tex:339`). -/
theorem card_euclideanDual_cyclic_ringR [Fintype F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) {g_i h_i : Fin e → F[X]}
    (hg : ∀ i : Fin e, componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i))
    (hgh : ∀ i : Fin e, g_i i * h_i i = X ^ n - 1) :
    Nat.card C.euclideanDual = Fintype.card F ^ ∑ i : Fin e, (g_i i).natDegree := by
  rw [card_eq_prod_card_componentCode α hα hroots C.euclideanDual]
  have hprod : (∏ i : Fin e, Nat.card (componentCode α C.euclideanDual i)) =
      ∏ i : Fin e, Fintype.card F ^ (g_i i).natDegree := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmul : h_i i * g_i i = X ^ n - 1 := by rw [mul_comm, hgh i]
    have hgi_dvd : g_i i ∣ X ^ n - 1 := ⟨h_i i, (hgh i).symm⟩
    have hhi_dvd : h_i i ∣ X ^ n - 1 := ⟨g_i i, hmul.symm⟩
    have hrev_dvd : (h_i i).reverse ∣ X ^ n - 1 := TauCeti.reverse_dvd_X_pow_sub_one hmul
    have hdeg_sum : (g_i i).natDegree + (h_i i).natDegree = n := by
      have hg0 : g_i i ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hgi_dvd
      have hh0 : h_i i ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hhi_dvd
      rw [← natDegree_mul hg0 hh0, hgh i, ← C_1, natDegree_X_pow_sub_C]
    have hdeg_rev : (h_i i).reverse.natDegree = (h_i i).natDegree :=
      TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one hhi_dvd
    rw [componentCode_euclideanDual α hα hroots C i, hg i,
      TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmul,
      card_cyclicCodeOfGenPoly_eq hrev_dvd, hdeg_rev]
    congr 1
    omega
  rw [hprod, Finset.prod_pow_eq_pow_sum]

/-- **Corollary 3.2 (`main.tex:335-341`)**: for a cyclic code
$\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ of length $n$ over $R_{e,q}$ with
$\mathcal{C}_i = \langle g_i(x)\rangle$ and $g_i(x) h_i(x) = x^n - 1$,
1. $\mathcal{C}^\perp = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i^\perp$ is cyclic over $R_{e,q}$,
2. $\mathcal{C}^\perp = \langle \sum_{i=1}^e \mu_i h_i^*(x)\rangle$, and
3. $|\mathcal{C}^\perp| = q^{\sum_{i=1}^e \deg g_i}$ (and
   $|\mathcal{C}| = q^{\sum_{i=1}^e (n - \deg g_i)}$). -/
theorem corollary_3_2_cyclic_dual [Fintype F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) {g_i h_i : Fin e → F[X]}
    (hg : ∀ i : Fin e, componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i))
    (hgh : ∀ i : Fin e, g_i i * h_i i = X ^ n - 1) :
    (TauCeti.IsCyclicCode C.euclideanDual ∧
      C.euclideanDual =
        directSumRingCode α hα hroots (fun i ↦ (componentCode α C i).euclideanDual)) ∧
    (C.euclideanDual =
      TauCeti.cyclicCodeOfGenPoly n
        ((polyRingRCrtEquiv α hα hroots).symm (fun i ↦ (h_i i).reverse))) ∧
    (Nat.card C.euclideanDual = Fintype.card F ^ ∑ i : Fin e, (g_i i).natDegree ∧
      Nat.card C = Fintype.card F ^ ∑ i : Fin e, (n - (g_i i).natDegree)) := by
  have hgi_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1 := fun i ↦ ⟨h_i i, (hgh i).symm⟩
  have hC_cyc : TauCeti.IsCyclicCode C := by
    rw [isCyclicCode_iff_forall_component α hα hroots]
    intro i
    rw [hg i]
    exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (hgi_dvd i)
  have hdual_ds :
      C.euclideanDual =
        directSumRingCode α hα hroots (fun i ↦ (componentCode α C i).euclideanDual) :=
    euclideanDual_eq_directSumRingCode α hα hroots C
  have hdual_gen :
      C.euclideanDual =
        TauCeti.cyclicCodeOfGenPoly n
          ((polyRingRCrtEquiv α hα hroots).symm (fun i ↦ (h_i i).reverse)) := by
    rw [hdual_ds, cyclicCodeOfGenPoly_ringR_eq_directSumRingCode]
    congr 1
    ext1 i
    rw [hg i]
    exact TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq (by rw [mul_comm, hgh i])
  exact ⟨⟨hC_cyc.euclideanDual, hdual_ds⟩, hdual_gen,
    card_euclideanDual_cyclic_ringR α hα hroots C hg hgh,
    card_cyclic_ringR_eq α hα hroots C hgi_dvd hg⟩

end CyclicCorollaries

end Papers.arxiv_2106_07962
