module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.Irreducibles
public import Papers.arxiv_2110_12872.PrincipalIdeals

/-!
# Fixed Point-Vanishing and Modular Ideals in $\mathfrak{A}$

This module formalizes the fixed point-vanishing ideals $M_a$ ($a \in \mathbb{C} \setminus
\mathbb{Z}$) and $P_n$ ($n \in \mathbb{Z}$) as well as the fixed modular maximal ideals
$M_{n,p}$ ($n \in \mathbb{Z}$, $p$ prime) in $\mathfrak{A}$
(`Papers.arxiv_2110_12872.IntValuedEntire`), corresponding to the opening of Section 3
(`main.tex:150-153`) of Béchir Amri, *On the structure of the ring of integer-valued entire
functions* (`arXiv:2110.12872`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.evalRingHom`, `IntValuedEntire.evalRingHom_apply`
* `IntValuedEntire.fixedZeroIdeal`, `IntValuedEntire.fixedZeroIdeal_def`,
  `IntValuedEntire.mem_fixedZeroIdeal_iff`
* `IntValuedEntire.fixedModIdeal`, `IntValuedEntire.fixedModIdeal_def`,
  `IntValuedEntire.mem_fixedModIdeal_iff`
* `IntValuedEntire.isPrime_fixedZeroIdeal`, `IntValuedEntire.fixedZeroIdeal_ne_bot`,
  `IntValuedEntire.isMaximal_fixedZeroIdeal`, `IntValuedEntire.not_isMaximal_fixedZeroIdeal_int`,
  `IntValuedEntire.isMaximal_fixedModIdeal`

## Source correspondence

Corresponds to Section 3 (`main.tex:150-153`) of `arXiv:2110.12872`:
* Fixed point-vanishing ideals $M_a$ and $P_n$ (`main.tex:151-152`):
  `IntValuedEntire.fixedZeroIdeal`, `IntValuedEntire.isPrime_fixedZeroIdeal`,
  `IntValuedEntire.fixedZeroIdeal_ne_bot`, `IntValuedEntire.isMaximal_fixedZeroIdeal`,
  `IntValuedEntire.not_isMaximal_fixedZeroIdeal_int`.
* Fixed modular ideals $M_{n, p}$ (`main.tex:152-153`): `IntValuedEntire.fixedModIdeal`,
  `IntValuedEntire.isMaximal_fixedModIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section FixedIdeals

/-- Evaluation of $f \in \mathfrak{A}$ at $a \in \mathbb{C}$ as a ring homomorphism
`IntValuedEntire →+* ℂ`. -/
def evalRingHom (a : ℂ) : IntValuedEntire →+* ℂ where
  toFun f := f a
  map_one' := one_apply a
  map_mul' f g := mul_apply f g a
  map_zero' := zero_apply a
  map_add' f g := add_apply f g a

/-- Evaluation of `evalRingHom a` at `f` equals `f a`. -/
@[simp]
theorem evalRingHom_apply (a : ℂ) (f : IntValuedEntire) : evalRingHom a f = f a := by
  rfl

/-- The fixed ideal $\{f \in \mathfrak{A} \mid f(a) = 0\}$ at a complex point $a \in \mathbb{C}$
($M_a$ for $a \in \mathbb{C} \setminus \mathbb{Z}$ and $P_n$ for $a = n \in \mathbb{Z}$). -/
def fixedZeroIdeal (a : ℂ) : Ideal IntValuedEntire :=
  RingHom.ker (evalRingHom a)

/-- Definitional unfolding of `IntValuedEntire.fixedZeroIdeal`. -/
theorem fixedZeroIdeal_def (a : ℂ) : fixedZeroIdeal a = RingHom.ker (evalRingHom a) := by
  rfl

/-- Membership characterization of `IntValuedEntire.fixedZeroIdeal`. -/
@[simp, grind =]
theorem mem_fixedZeroIdeal_iff {a : ℂ} {f : IntValuedEntire} :
    f ∈ fixedZeroIdeal a ↔ f a = 0 := by
  rfl

/-- The fixed modular ideal $M_{n, p} = \{f \in \mathfrak{A} \mid p \mid f(n)\}$ at $n \in
\mathbb{Z}$ and $p \in \mathbb{Z}$. -/
noncomputable def fixedModIdeal (n p : ℤ) : Ideal IntValuedEntire :=
  Ideal.comap (intValRingHom n) (Ideal.span {p})

/-- Definitional unfolding of `IntValuedEntire.fixedModIdeal`. -/
theorem fixedModIdeal_def (n p : ℤ) :
    fixedModIdeal n p = Ideal.comap (intValRingHom n) (Ideal.span {p}) := by
  rfl

/-- Membership characterization of `IntValuedEntire.fixedModIdeal`. -/
@[simp, grind =]
theorem mem_fixedModIdeal_iff {n p : ℤ} {f : IntValuedEntire} :
    f ∈ fixedModIdeal n p ↔ p ∣ f.intVal n := by
  rw [fixedModIdeal_def, Ideal.mem_comap, intValRingHom_apply, Ideal.mem_span_singleton]

/-- Every point-vanishing ideal $M_a = \{f \in \mathfrak{A} \mid f(a) = 0\}$ is prime. -/
theorem isPrime_fixedZeroIdeal (a : ℂ) : (fixedZeroIdeal a).IsPrime :=
  RingHom.ker_isPrime (evalRingHom a)

/-- Every point-vanishing ideal $M_a$ is nonzero. -/
theorem fixedZeroIdeal_ne_bot (a : ℂ) : fixedZeroIdeal a ≠ ⊥ := by
  classical
  intro hbot
  by_cases ha : ∃ k : ℤ, a = k
  · obtain ⟨k, rfl⟩ := ha
    have hmem : sinePi ∈ fixedZeroIdeal (k : ℂ) :=
      mem_fixedZeroIdeal_iff.mpr (intVal_eq_zero_iff.mp (intVal_sinePi k))
    rw [hbot, Ideal.mem_bot] at hmem
    exact sinePi_ne_zero hmem
  · obtain ⟨δ, hδ_zero, _, _, hδ_irr⟩ := exists_irred_zero a (fun k hk ↦ ha ⟨k, hk⟩)
    have hmem : δ ∈ fixedZeroIdeal a :=
      mem_fixedZeroIdeal_iff.mpr (mem_zeroSet_iff.mp (hδ_zero ▸ mem_singleton a))
    rw [hbot, Ideal.mem_bot] at hmem
    exact hδ_irr.ne_zero hmem

/-- For $a \in \mathbb{C} \setminus \mathbb{Z}$, $M_a = \{f \in \mathfrak{A} \mid f(a) = 0\}$ is
a maximal ideal of $\mathfrak{A}$. -/
theorem isMaximal_fixedZeroIdeal {a : ℂ} (ha : ∀ k : ℤ, a ≠ k) :
    (fixedZeroIdeal a).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ one_ne_zero (mem_fixedZeroIdeal_iff.mp h1),
    fun J f hIJ hf_not hfJ ↦ ?_⟩
  obtain ⟨δ, hδ_zero, _, hδ_int, _⟩ := exists_irred_zero a ha
  have hδ_mem : δ ∈ J := hIJ (mem_fixedZeroIdeal_iff.mpr (mem_zeroSet_iff.mp
    (hδ_zero ▸ mem_singleton a)))
  have hdisj : Disjoint δ.zeroSet f.zeroSet := Set.disjoint_left.mpr fun z hzδ hzf ↦ by
    have hza : z = a := mem_singleton_iff.mp (hδ_zero ▸ hzδ)
    exact hf_not (mem_fixedZeroIdeal_iff.mpr (hza ▸ mem_zeroSet_iff.mp hzf))
  have hgcd : ∀ n : ℤ, Int.gcd (δ.intVal n) (f.intVal n) = 1 := fun n ↦ by
    rw [hδ_int n]; simp
  obtain ⟨u, v, huv⟩ := exists_mul_add_mul_eq_one_of_disjoint_zeroSet hdisj hgcd
  rw [← huv]
  exact Ideal.add_mem J (Ideal.mul_mem_left J u hδ_mem) (Ideal.mul_mem_left J v hfJ)

/-- For $n \in \mathbb{Z}$, $P_n = \{f \in \mathfrak{A} \mid f(n) = 0\}$ is not maximal. -/
theorem not_isMaximal_fixedZeroIdeal_int (n : ℤ) : ¬ (fixedZeroIdeal (n : ℂ)).IsMaximal := by
  intro hmax
  have hne : fixedZeroIdeal (n : ℂ) ≠ fixedModIdeal n 2 := by
    intro heq
    have h2 : ((2 : ℕ) : IntValuedEntire) ∈ fixedModIdeal n 2 := by
      rw [mem_fixedModIdeal_iff, intVal_natCast]; exact dvd_refl _
    rw [← heq, mem_fixedZeroIdeal_iff] at h2
    rw [natCast_apply] at h2
    norm_num at h2
  have hle : fixedZeroIdeal (n : ℂ) ≤ fixedModIdeal n 2 := fun f hf ↦ mem_fixedModIdeal_iff.mpr (by
    rw [intVal_eq_zero_iff.mpr (mem_fixedZeroIdeal_iff.mp hf)]; exact dvd_zero 2)
  have hne_top : fixedModIdeal n 2 ≠ ⊤ := by
    intro htop
    have h1 : (1 : IntValuedEntire) ∈ fixedModIdeal n 2 := htop ▸ Submodule.mem_top
    rw [mem_fixedModIdeal_iff, intVal_one] at h1
    omega
  exact hne (hmax.eq_of_le hne_top hle)

/-- For $n \in \mathbb{Z}$ and a prime integer $p$, $M_{n, p} = \{f \in \mathfrak{A} \mid
p \mid f(n)\}$ is a maximal ideal of $\mathfrak{A}$. -/
theorem isMaximal_fixedModIdeal (n : ℤ) {p : ℤ} (hp : Prime p) :
    (fixedModIdeal n p).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J f hIJ hf_not hfJ ↦ ?_⟩
  · rw [mem_fixedModIdeal_iff, intVal_one] at h1
    exact hp.not_isUnit (isUnit_of_dvd_one h1)
  · obtain ⟨δ, hδ_nz, hδ_n, hδ_rest, _⟩ := exists_irred_intPrime n hp
    have hδ_mem : δ ∈ J := hIJ (mem_fixedModIdeal_iff.mpr (hδ_n ▸ dvd_refl p))
    have hdisj : Disjoint δ.zeroSet f.zeroSet := Set.disjoint_left.mpr fun z hzδ _ ↦
      hδ_nz z (mem_zeroSet_iff.mp hzδ)
    have hgcd : ∀ k : ℤ, Int.gcd (δ.intVal k) (f.intVal k) = 1 := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn
        rw [hδ_n]
        have hndvd : ¬ p ∣ f.intVal k := fun hd ↦ hf_not (mem_fixedModIdeal_iff.mpr hd)
        exact Int.isCoprime_iff_gcd_eq_one.mp (hp.coprime_iff_not_dvd.mpr hndvd)
      · rw [hδ_rest k hkn]; simp
    obtain ⟨u, v, huv⟩ := exists_mul_add_mul_eq_one_of_disjoint_zeroSet hdisj hgcd
    rw [← huv]
    exact Ideal.add_mem J (Ideal.mul_mem_left J u hδ_mem) (Ideal.mul_mem_left J v hfJ)

end FixedIdeals

end IntValuedEntire

end Papers.arxiv_2110_12872
