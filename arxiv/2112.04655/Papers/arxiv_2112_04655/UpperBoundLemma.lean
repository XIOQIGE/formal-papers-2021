module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Farah, "Cutoff Phenomenon and
   Limiting Profile of a Random Walk on the Symmetric Group", arXiv:2112.04655 (v1),
   https://arxiv.org/abs/2112.04655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.RepresentationTheory.Character.GroupFourier
public import PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositions
public import Papers.arxiv_2112_04655.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# The Upper Bound Lemma, Fourier Inversion, and Teyssier's Modified Upper Bound Lemma

Formalization of Sections 1 (Eqs. (2)–(3)), 2 (Theorem 3 `\label{UBL}`, Lemma 4, Sections 2.2–2.3),
and 4 (Lemmas 7–8) of Ahmed Farah, *Cutoff Phenomenon and Limiting Profile
of a Random Walk on the Symmetric Group* (`arXiv:2112.04655v1`), stated directly on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- Section 1, Eqs. (2)–(3): `groupConv_eq_sum_inv_mul`, `tvDistVec_eq_max_subset`.
- Section 2.2, Lemma 4, Eq.: `fourierTransform_class_commute`,
  `fourierTransform_class_smul_id`, `fourierTransform_conv`, `fourierTransform_convPow_class`,
  `fourierTransform_trivial_prob`, `fourierTransform_uniform_cases`.
- Section 2.3, Eq., Theorem 3:
  `plancherel_hermitian_unitary`, `plancherel_real`, `plancherel_without_conj_counterexample`,
  `upper_bound_lemma`, `upper_bound_lemma_convPow`.
- Section 4, Lemmas 7–8: `fourier_inversion_general`,
  `fourier_inversion_unitary`, `modified_upper_bound_lemma`,
  `modified_upper_bound_lemma_without_sum_one_counterexample`,
  `modified_upper_bound_lemma_randomTranspositions`.

## Formalization notes

1. Section 2.3, Eq., omits complex conjugation on $h(s)$ for complex
   $f, h : G \to \mathbb{C}$; see `plancherel_hermitian_unitary`, `plancherel_real`, and
   `plancherel_without_conj_counterexample` (and `Papers/arxiv_2112_04655/README.md`
   `## Formalization Notes`).
2. Section 4, Lemma 7, omits the unit-mass condition $\sum_{g \in G} P(g)
   = 1$ and mixes step indices $k$ and $t$; see `modified_upper_bound_lemma` and
   `modified_upper_bound_lemma_without_sum_one_counterexample`.
-/

public section

open ProbabilityTheory TauCeti
open scoped BigOperators InnerProductSpace Nat

namespace Papers.arxiv_2112_04655

/-! ### 1. Convolution and Total Variation Distance (Section 1, Eqs. (2)–(3)) -/

/-- Change-of-variables identity matching Eq. (2):
$(f \star g)(s) = \sum_{t \in G} f(t^{-1})\,g(t s)$. -/
theorem groupConv_eq_sum_inv_mul {G R : Type*} [Group G] [Fintype G] [Semiring R]
    (f g : G → R) (s : G) :
    groupConv f g s = ∑ t : G, f t⁻¹ * g (t * s) := by
  rw [groupConv_apply]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ by simp

/-- Two-step convolution identity matching Eq.:
$f^{\star 2}(s) = (f \star f)(s) = \sum_{t \in G} f(t^{-1})\,f(t s)$. -/
theorem groupConvPow_two_eq_sum_inv_mul {G R : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Semiring R] (f : G → R) (s : G) :
    groupConvPow f 2 s = groupConv f f s ∧ groupConv f f s = ∑ t : G, f t⁻¹ * f (t * s) := by
  refine ⟨?_, groupConv_eq_sum_inv_mul f f s⟩
  rw [groupConvPow_succ, groupConvPow_one]

/-- Variational and $\ell^1$ characterizations of the total variation distance to the uniform
distribution (Eq. (3)):
$\|p - U\|_{\mathrm{TV}} = \max_{A \subseteq G} |p(A) - U(A)| =
\frac{1}{2} \sum_{s \in G} |p(s) - |G|^{-1}|$. -/
theorem tvDistVec_eq_max_subset {G : Type*} [Fintype G] [Nonempty G] {p : G → ℝ}
    (hp : IsProbDist p) :
    tvDistVec p (uniformProb G) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun A : Finset G ↦ |∑ s ∈ A, p s - ∑ s ∈ A, uniformProb G s|) ∧
      tvDistVec p (uniformProb G) =
        (1 / 2 : ℝ) * ∑ s : G, |p s - (Fintype.card G : ℝ)⁻¹| := by
  have heq : ∑ s : G, p s = ∑ s : G, uniformProb G s :=
    hp.sum_eq_one.trans (isProbDist_uniformProb (G := G)).sum_eq_one.symm
  refine ⟨?_, by rw [tvDistVec_apply]; simp_rw [uniformProb_apply]⟩
  rw [tvDistVec_eq_sup' heq]; congr 1; funext A; rw [Finset.sum_sub_distrib]

/-! ### 2. Fourier Transform, Class Functions, and Schur's Lemma (Section 2.2) -/

section FourierBasic
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

private lemma trace_fourierTransform (f : G → ℂ) (ρ : Representation ℂ G V) :
    LinearMap.trace ℂ V (fourierTransform f ρ) = ∑ s : G, f s * ρ.character s := by
  rw [fourierTransform_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]; rfl

/-- For a class function $f : G \to \mathbb{C}$, the Fourier transform $\widehat{f}(\rho)$
commutes with every operator $\rho(g)$ (Section 2.2). -/
theorem fourierTransform_class_commute {f : G → ℂ} (hf : ∀ s t : G, f (t * s * t⁻¹) = f s)
    (ρ : Representation ℂ G V) (g : G) :
    ρ g ∘ₗ fourierTransform f ρ = fourierTransform f ρ ∘ₗ ρ g := by
  ext v
  simp only [LinearMap.comp_apply, fourierTransform_apply, map_sum, map_smul]
  calc ∑ s : G, f s • ρ g (ρ s v)
      = ∑ s : G, f s • ρ (g * s) v :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_apply_eq_comp]
    _ = ∑ s : G, f s • ρ (g * s * g⁻¹) (ρ g v) := Finset.sum_congr rfl fun s _ ↦ by
        rw [← mul_apply_eq_comp, ← map_mul, show g * s * g⁻¹ * g = g * s by group]
    _ = ∑ s : G, f (g * s * g⁻¹) • ρ (g * s * g⁻¹) (ρ g v) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [hf s g]
    _ = ∑ t : G, f t • ρ t (ρ g v) :=
        Fintype.sum_equiv ((Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹)) _ _ fun _ ↦ rfl

/-- By Schur's lemma, the Fourier transform of a class function at an irreducible finite-dimensional
complex representation $\rho$ is $(\mathrm{Tr}(\widehat{f}(\rho)) / d_\rho) \cdot \mathrm{id}$
(Section 2.2). -/
theorem fourierTransform_class_smul_id [FiniteDimensional ℂ V]
    {f : G → ℂ} (hf : ∀ s t : G, f (t * s * t⁻¹) = f s)
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    fourierTransform f ρ =
      (LinearMap.trace ℂ V (fourierTransform f ρ) / (Module.finrank ℂ V : ℂ)) • LinearMap.id := by
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ)
    (fourierTransform f ρ) fun g v ↦
      (LinearMap.congr_fun (fourierTransform_class_commute hf ρ g) v).symm
  have hF : fourierTransform f ρ = c • LinearMap.id := LinearMap.ext hc
  have htr : LinearMap.trace ℂ V (fourierTransform f ρ) = c * (Module.finrank ℂ V : ℂ) := by
    rw [hF, map_smul, LinearMap.trace_id, smul_eq_mul]
  exact hF.trans (by rw [eq_div_of_mul_eq hρ.natCast_finrank_ne_zero htr.symm])

/-- **Lemma 4** (Fourier transform of convolution):
$\widehat{f \star h}(\rho) = \widehat{f}(\rho) \circ \widehat{h}(\rho)$. -/
theorem fourierTransform_conv (f h : G → ℂ) (ρ : Representation ℂ G V) :
    fourierTransform (groupConv f h) ρ = fourierTransform f ρ ∘ₗ fourierTransform h ρ :=
  fourierTransform_groupConv f h ρ

/-- Iterated convolution power of a class function on an irreducible representation (Section 2.2):
$\widehat{f^{\star k}}(\rho) = (\mathrm{Tr}(\widehat{f}(\rho)) / d_\rho)^k \cdot \mathrm{id}$. -/
theorem fourierTransform_convPow_class [DecidableEq G] [FiniteDimensional ℂ V]
    {f : G → ℂ} (hf : ∀ s t : G, f (t * s * t⁻¹) = f s)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (k : ℕ) :
    fourierTransform (groupConvPow f k) ρ =
      ((LinearMap.trace ℂ V (fourierTransform f ρ) / (Module.finrank ℂ V : ℂ)) ^ k) •
        LinearMap.id := by
  rw [fourierTransform_groupConvPow]
  conv_lhs => rw [fourierTransform_class_smul_id hf ρ]
  rw [smul_pow, ← Module.End.one_eq_id, one_pow]

private lemma fourierTransform_eq_sum_smul_id_of_equiv_trivial {ρ : Representation ℂ G V}
    (hρ : Nonempty (ρ.Equiv (Representation.trivial ℂ G ℂ))) (f : G → ℂ) :
    fourierTransform f ρ = (∑ s : G, f s) • LinearMap.id := by
  obtain ⟨e⟩ := hρ
  have htriv : ∀ s : G, ∀ v : V, ρ s v = v := fun s v ↦ e.toLinearEquiv.injective (by
    simpa using Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap s v)
  ext v
  rw [fourierTransform_apply, LinearMap.smul_apply, LinearMap.id_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [htriv s v]

end FourierBasic

/-- Evaluation at the trivial representation for any probability distribution $p$:
$\widehat{p}(\mathrm{triv}) = \mathrm{id}$ (Section 2.2). -/
theorem fourierTransform_trivial_prob {G : Type*} [Group G] [Fintype G]
    {p : G → ℝ} (hp : IsProbDist p) :
    fourierTransform (fun s ↦ (p s : ℂ)) (Representation.trivial ℂ G ℂ) = LinearMap.id := by
  rw [fourierTransform_trivial, ← Complex.ofReal_sum, hp.sum_eq_one, Complex.ofReal_one, one_smul]

/-- **Eq.**: on a family of pairwise inequivalent irreducible representations
$(\rho_i)_{i \in \iota}$ with trivial index $i_0$, the Fourier transform of the uniform
distribution equals $\mathrm{id}$ at $i = i_0$ and $0$ for $i \neq i_0$. -/
theorem fourierTransform_uniform_cases {G ι : Type*} [Group G] [Fintype G] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    {i₀ : ι} (hi₀ : Nonempty ((ρ i₀).Equiv (Representation.trivial ℂ G ℂ))) (i : ι) :
    fourierTransform (fun _ ↦ (Fintype.card G : ℂ)⁻¹) (ρ i) =
      if i = i₀ then LinearMap.id else 0 := by
  by_cases hi : i = i₀
  · subst hi
    rw [ite_eq_left rfl, fourierTransform_eq_sum_smul_id_of_equiv_trivial hi₀, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  · rw [ite_eq_right hi]
    exact fourierTransform_uniform_eq_zero_of_isEmpty_equiv_trivial (ρ i)
      ⟨fun e ↦ (hind hi).elim (e.trans hi₀.some.symm)⟩

/-! ### 3. Plancherel's Formula, Formalization note #1, and Theorem 3 (Section 2.3) -/

section UnitaryPlancherel
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)]
  (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))
  (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)

include hind hcard hunit

/-- **Hermitian Plancherel formula** for unitary irreducible representations (repaired form of
Eq.):
$\sum_{s \in G} f(s)\,\overline{h(s)} =
|G|^{-1} \sum_i d_i\,\mathrm{Tr}(\widehat{f}(\rho_i)\,\widehat{h}(\rho_i)^*)$. -/
theorem plancherel_hermitian_unitary (f h : G → ℂ) :
    ∑ s : G, f s * star (h s) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ i : ι, (Module.finrank ℂ (W i) : ℂ) *
          LinearMap.trace ℂ (W i)
            (fourierTransform f (ρ i) ∘ₗ (fourierTransform h (ρ i)).adjoint) := by
  have hbil := plancherel_bilinear ρ hind hcard f (fun s ↦ star (h s⁻¹))
  simp_rw [inv_inv, fourierTransform_star_inv_eq_adjoint (ρ _) (hunit _)] at hbil
  exact hbil

/-- **Real Plancherel formula** (Section 2.3, valid without complex conjugation on real functions):
$\sum_{s \in G} f(s)\,h(s) =
|G|^{-1} \sum_i d_i\,\mathrm{Re}\,\mathrm{Tr}(\widehat{f}(\rho_i)\,\widehat{h}(\rho_i)^*)$. -/
theorem plancherel_real (f h : G → ℝ) :
    ∑ s : G, f s * h s =
      (Fintype.card G : ℝ)⁻¹ *
        ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) *
          (LinearMap.trace ℂ (W i)
            (fourierTransform (fun s ↦ (f s : ℂ)) (ρ i) ∘ₗ
              (fourierTransform (fun s ↦ (h s : ℂ)) (ρ i)).adjoint)).re := by
  have hre := congrArg Complex.re
    (plancherel_hermitian_unitary ρ hind hcard hunit (fun s ↦ (f s : ℂ)) (fun s ↦ (h s : ℂ)))
  rw [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum] at hre
  calc ∑ s : G, f s * h s
      = ∑ s : G, ((f s : ℂ) * star (h s : ℂ)).re :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.star_def]
    _ = _ := by
        rw [hre]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]

/-- **Theorem 3** (`\label{UBL}`, Diaconis–Shahshahani Upper Bound Lemma):
$\|P - U\|_{\mathrm{TV}}^2 \le \frac{1}{4} \sum_{i \neq i_0} d_i\,
\mathrm{Re}\,\mathrm{Tr}(\widehat{P}(\rho_i)\,\widehat{P}(\rho_i)^*)$. -/
theorem upper_bound_lemma [DecidableEq ι]
    {i₀ : ι} (hi₀ : Nonempty ((ρ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {P : G → ℝ} (hP : IsProbDist P) :
    tvDistVec P (uniformProb G) ^ 2 ≤
      (1 / 4 : ℝ) *
        ∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (W i) : ℝ) *
          (LinearMap.trace ℂ (W i)
            (fourierTransform (fun s ↦ (P s : ℂ)) (ρ i) ∘ₗ
              (fourierTransform (fun s ↦ (P s : ℂ)) (ρ i)).adjoint)).re := by
  let f : G → ℝ := fun s ↦ P s - uniformProb G s
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_i₀ : fourierTransform (fun s ↦ (f s : ℂ)) (ρ i₀) = 0 := by
    rw [fourierTransform_eq_sum_smul_id_of_equiv_trivial hi₀, ← Complex.ofReal_sum]
    simp only [f, Finset.sum_sub_distrib, hP.sum_eq_one,
      (isProbDist_uniformProb (G := G)).sum_eq_one, sub_self, Complex.ofReal_zero, zero_smul]
  have hf_ne : ∀ i : ι, i ≠ i₀ →
      fourierTransform (fun s ↦ (f s : ℂ)) (ρ i) =
        fourierTransform (fun s ↦ (P s : ℂ)) (ρ i) := fun i hi ↦ by
    rw [show (fun s ↦ (f s : ℂ)) = (fun s ↦ (P s : ℂ)) - (fun _ ↦ (Fintype.card G : ℂ)⁻¹) from
        funext fun s ↦ by simp [f, uniformProb_apply],
      fourierTransform_sub, fourierTransform_uniform_cases ρ hind hi₀ i, ite_eq_right hi, sub_zero]
  have hcs : tvDistVec P (uniformProb G) ^ 2 ≤
      (1 / 4 : ℝ) * (Fintype.card G : ℝ) * ∑ s : G, f s * f s := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s : G ↦ |f s|)
    simp only [Finset.card_univ, sq_abs] at hsq
    rw [Finset.sum_congr rfl fun _ _ ↦ sq _] at hsq
    rw [tvDistVec_apply,
      show ((1 / 2 : ℝ) * ∑ s : G, |f s|) ^ 2 = (1 / 4 : ℝ) * (∑ s : G, |f s|) ^ 2 by ring]
    linarith
  calc tvDistVec P (uniformProb G) ^ 2
      ≤ (1 / 4 : ℝ) * (Fintype.card G : ℝ) * ∑ s : G, f s * f s := hcs
    _ = (1 / 4 : ℝ) * ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) *
          (LinearMap.trace ℂ (W i) (fourierTransform (fun s ↦ (f s : ℂ)) (ρ i) ∘ₗ
            (fourierTransform (fun s ↦ (f s : ℂ)) (ρ i)).adjoint)).re := by
        rw [plancherel_real ρ hind hcard hunit f f, mul_assoc, mul_inv_cancel_left₀ hGpos.ne']
    _ = _ := by
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hf_i₀, LinearMap.zero_comp,
          map_zero, Complex.zero_re, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hf_ne i (Finset.mem_erase.mp hi).1]

/-- **Theorem 3** (iterated convolution form):
$\|P^{\star k} - U\|_{\mathrm{TV}}^2 \le \frac{1}{4} \sum_{i \neq i_0} d_i\,
\mathrm{Re}\,\mathrm{Tr}(\widehat{P}(\rho_i)^k\,(\widehat{P}(\rho_i)^k)^*)$. -/
theorem upper_bound_lemma_convPow [DecidableEq G] [DecidableEq ι]
    {i₀ : ι} (hi₀ : Nonempty ((ρ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {P : G → ℝ} (hP : IsProbDist P) (k : ℕ) :
    tvDistVec (groupConvPow P k) (uniformProb G) ^ 2 ≤
      (1 / 4 : ℝ) *
        ∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (W i) : ℝ) *
          (LinearMap.trace ℂ (W i)
            (((fourierTransform (fun s ↦ (P s : ℂ)) (ρ i)) ^ k) ∘ₗ
              ((fourierTransform (fun s ↦ (P s : ℂ)) (ρ i)) ^ k).adjoint)).re := by
  have hds := diaconis_shahshahani_upper_bound ρ hind hcard hunit hi₀ hP k
  rw [tvDistVec_apply]; simp_rw [uniformProb_apply]; linarith

omit [Fintype ι] hind hcard hunit in
/-- Trace-adjoint evaluation for the $k$-th power of the Fourier transform of a class function on
an irreducible unitary representation:
$\mathrm{Re}\,\mathrm{Tr}(\widehat{f}(\rho_i)^k (\widehat{f}(\rho_i)^k)^*) =
d_i \|\mathrm{Tr}(\widehat{f}(\rho_i)) / d_i\|^{2k}$. -/
theorem trace_fourierTransform_convPow_class_unitary
    {f : G → ℂ} (hf : ∀ s t : G, f (t * s * t⁻¹) = f s) (i : ι) (k : ℕ) :
    (LinearMap.trace ℂ (W i)
      (((fourierTransform f (ρ i)) ^ k) ∘ₗ
        ((fourierTransform f (ρ i)) ^ k).adjoint)).re =
      (Module.finrank ℂ (W i) : ℝ) *
        ‖LinearMap.trace ℂ (W i) (fourierTransform f (ρ i)) /
          (Module.finrank ℂ (W i) : ℂ)‖ ^ (2 * k) := by
  set c : ℂ :=
    LinearMap.trace ℂ (W i) (fourierTransform f (ρ i)) / (Module.finrank ℂ (W i) : ℂ)
  have hT : fourierTransform f (ρ i) = c • LinearMap.id :=
    fourierTransform_class_smul_id hf (ρ i)
  have hTk : (fourierTransform f (ρ i)) ^ k = (c ^ k) • LinearMap.id := by
    rw [hT, smul_pow, ← Module.End.one_eq_id, one_pow]
  have hTk_adj : ((fourierTransform f (ρ i)) ^ k).adjoint = (star (c ^ k)) • LinearMap.id := by
    rw [hTk, map_smulₛₗ, LinearMap.adjoint_id, starRingEnd_apply]
  rw [hTk_adj, hTk, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp,
    map_smul, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]
  have hmul : c ^ k * star (c ^ k) = ((‖c‖ ^ (2 * k) : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', norm_pow, mul_comm 2 k, pow_mul]
    push_cast
    rfl
  rw [show c ^ k * (star (c ^ k) * (Module.finrank ℂ (W i) : ℂ)) =
      (Module.finrank ℂ (W i) : ℂ) * (c ^ k * star (c ^ k)) by ring,
    hmul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Lemma 8** (unitary Fourier inversion formula, proved via the Kronecker delta $\delta_g$ and
Plancherel's formula):
$f(g) = \sum_i \frac{d_i}{|G|}\,\mathrm{Tr}(\rho_i(g)^*\,\widehat{f}(\rho_i))$. -/
theorem fourier_inversion_unitary (f : G → ℂ) (g : G) :
    f g =
      ∑ i : ι, ((Module.finrank ℂ (W i) : ℂ) / (Fintype.card G : ℂ)) *
        LinearMap.trace ℂ (W i) ((ρ i g).adjoint ∘ₗ fourierTransform f (ρ i)) := by
  classical
  let δ : G → ℂ := Pi.single g 1
  have hδ : ∀ i : ι, fourierTransform δ (ρ i) = ρ i g := fun i ↦ by
    rw [fourierTransform_def, Finset.sum_eq_single g
      (fun _ _ hs ↦ by simp [δ, Pi.single_eq_of_ne hs]) (fun hg ↦ absurd (Finset.mem_univ g) hg)]
    simp [δ]
  have hpl := plancherel_hermitian_unitary ρ hind hcard hunit f δ
  rw [Finset.sum_eq_single g (fun _ _ hs ↦ by simp [δ, Pi.single_eq_of_ne hs])
    (fun hg ↦ absurd (Finset.mem_univ g) hg), Finset.mul_sum] at hpl
  simp only [δ, Pi.single_eq_same, star_one, mul_one] at hpl
  rw [hpl]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hδ i, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp,
      div_eq_mul_inv]; ring

end UnitaryPlancherel

private def permTwoSignChar : Equiv.Perm (Fin 2) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Equiv.Perm.sign

private def permTwoIrrep : Fin 2 → Representation ℂ (Equiv.Perm (Fin 2)) ℂ
  | ⟨0, _⟩ => Representation.trivial ℂ (Equiv.Perm (Fin 2)) ℂ
  | ⟨1, _⟩ => Representation.ofLinearCharacter permTwoSignChar

private lemma sum_perm_fin_two {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]

private lemma permTwoIrrep_isIrreducible (i : Fin 2) : (permTwoIrrep i).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one (permTwoIrrep i) (Module.finrank_self ℂ)

private lemma permTwoIrrep_pairwise :
    Pairwise fun i j : Fin 2 ↦ IsEmpty ((permTwoIrrep i).Equiv (permTwoIrrep j)) := fun i j hij ↦
  ⟨fun e ↦ by
    have hch := congrFun (Representation.char_iso e) (Equiv.swap 0 1)
    have h0 : (permTwoIrrep 0).character (Equiv.swap 0 1) = 1 := by
      change LinearMap.trace ℂ ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 1; simp
    have h1 : (permTwoIrrep 1).character (Equiv.swap 0 1) = -1 := by
      change (Representation.ofLinearCharacter permTwoSignChar).character (Equiv.swap 0 1) = -1
      simp [Representation.char_ofLinearCharacter, permTwoSignChar,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [h0, h1] at hch; norm_num at hch)⟩

private lemma card_fin_two_eq_card_conjClasses_perm_two :
    Nat.card (Fin 2) = Nat.card (ConjClasses (Equiv.Perm (Fin 2))) := by
  have hcomm : ∀ a b : Equiv.Perm (Fin 2), a * b = b * a := by decide
  have hbij : Function.Bijective (ConjClasses.mk : Equiv.Perm (Fin 2) → _) :=
    ⟨fun a b hab ↦ by
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab)
      rw [← hg, hcomm g a, mul_inv_cancel_right],
     fun c ↦ Quot.inductionOn c fun a ↦ ⟨a, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]; simp [Fintype.card_perm]

private lemma permTwoIrrep_unitary (i : Fin 2) (g : Equiv.Perm (Fin 2)) (u v : ℂ) :
    ⟪permTwoIrrep i g u, permTwoIrrep i g v⟫_ℂ = ⟪u, v⟫_ℂ := by
  fin_cases i
  · rfl
  · change ⟪Representation.ofLinearCharacter permTwoSignChar g u,
      Representation.ofLinearCharacter permTwoSignChar g v⟫_ℂ = ⟪u, v⟫_ℂ
    simp only [Representation.ofLinearCharacter_apply, permTwoSignChar, MonoidHom.comp_apply,
      Units.coe_map]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]

/-- **Formalization note #1 counterexample**: omitting complex conjugation in Eq. fails on
$\mathfrak{S}_2 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,2)$ with its
two canonical unitary 1D irreps and $f = h \equiv i$, giving $\mathrm{LHS} = -2 \neq 2 =
\mathrm{RHS}$. -/
theorem plancherel_without_conj_counterexample :
    ∃ (ρ : Fin 2 → Representation ℂ (Equiv.Perm (Fin 2)) ℂ),
      (∀ i, (ρ i).IsIrreducible) ∧
      (Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) ∧
      Nat.card (Fin 2) = Nat.card (ConjClasses (Equiv.Perm (Fin 2))) ∧
      (∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) ∧
      let f : Equiv.Perm (Fin 2) → ℂ := fun _ ↦ Complex.I
      let lhs : ℂ := ∑ s : Equiv.Perm (Fin 2), f s * f s
      let rhs : ℂ := (Fintype.card (Equiv.Perm (Fin 2)) : ℂ)⁻¹ *
        ∑ i : Fin 2, (Module.finrank ℂ ℂ : ℂ) *
          LinearMap.trace ℂ ℂ (fourierTransform f (ρ i) ∘ₗ (fourierTransform f (ρ i)).adjoint)
      lhs = -2 ∧ rhs = 2 ∧ lhs ≠ rhs := by
  refine ⟨permTwoIrrep, permTwoIrrep_isIrreducible, permTwoIrrep_pairwise,
    card_fin_two_eq_card_conjClasses_perm_two, permTwoIrrep_unitary, ?_⟩
  dsimp only
  apply fun {a b : ℂ} (ha : a = -2) (hb : b = 2) ↦
    (⟨ha, hb, by rw [ha, hb]; norm_num⟩ : a = -2 ∧ b = 2 ∧ a ≠ b)
  · rw [sum_perm_fin_two, Complex.I_mul_I]; norm_num
  · have hft0 : fourierTransform (fun _ ↦ Complex.I) (permTwoIrrep 0) =
        (2 * Complex.I) • LinearMap.id := by
      change fourierTransform (fun _ ↦ Complex.I) (Representation.trivial ℂ _ ℂ) = _
      rw [fourierTransform_trivial, sum_perm_fin_two, two_mul]
    have hft1 : fourierTransform (fun _ ↦ Complex.I) (permTwoIrrep 1) = 0 := by
      apply LinearMap.ext; intro v
      rw [fourierTransform_apply, sum_perm_fin_two, LinearMap.zero_apply]
      change Complex.I • Representation.ofLinearCharacter permTwoSignChar 1 v +
        Complex.I • Representation.ofLinearCharacter permTwoSignChar (Equiv.swap 0 1) v = 0
      simp [Representation.ofLinearCharacter_apply, permTwoSignChar,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    rw [Fin.sum_univ_two, hft0, hft1, map_smulₛₗ, LinearMap.adjoint_id, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.id_comp, map_smul, map_smul, LinearMap.trace_id,
      LinearMap.zero_comp, map_zero, mul_zero, add_zero, Module.finrank_self, Nat.cast_one,
      smul_eq_mul, smul_eq_mul, mul_one, one_mul, starRingEnd_apply, star_mul', Complex.star_def,
      Complex.conj_ofNat, Complex.conj_I, Fintype.card_perm, Fintype.card_fin]
    rw [show 2 * Complex.I * (2 * -Complex.I) = -4 * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]
    norm_num

/-! ### 4. Fourier Inversion (Lemma 8) and Modified Upper Bound Lemma (Lemma 7) -/

section ModifiedUBL
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]

private lemma sum_groupConvPow_eq_one [DecidableEq G] {P : G → ℝ} (hsum : ∑ g : G, P g = 1)
    (t : ℕ) : ∑ g : G, groupConvPow P t g = 1 := by
  induction t with
  | zero =>
    rw [groupConvPow_zero, Finset.sum_eq_single 1 (fun _ _ hg ↦ by simp [Pi.single_eq_of_ne hg])
      (fun h1 ↦ absurd (Finset.mem_univ 1) h1), Pi.single_eq_same]
  | succ t ih =>
    simp only [groupConvPow_succ, groupConv_apply]; rw [Finset.sum_comm]
    have hinner : ∀ y : G, ∑ x : G, P y * groupConvPow P t (y⁻¹ * x) = P y := fun y ↦ by
      rw [← Finset.mul_sum,
        Fintype.sum_equiv (Equiv.mulLeft y⁻¹) (fun x ↦ groupConvPow P t (y⁻¹ * x))
          (groupConvPow P t) fun _ ↦ rfl,
        ih, mul_one]
    simp_rw [hinner]; exact hsum

private lemma sum_groupConvPow_complex_eq_one [DecidableEq G] {P : G → ℂ}
    (hsum : ∑ g : G, P g = 1) (t : ℕ) : ∑ g : G, groupConvPow P t g = 1 := by
  induction t with
  | zero =>
    rw [groupConvPow_zero, Finset.sum_eq_single 1 (fun _ _ hg ↦ by simp [Pi.single_eq_of_ne hg])
      (fun h1 ↦ absurd (Finset.mem_univ 1) h1), Pi.single_eq_same]
  | succ t ih =>
    simp only [groupConvPow_succ, groupConv_apply]; rw [Finset.sum_comm]
    have hinner : ∀ y : G, ∑ x : G, P y * groupConvPow P t (y⁻¹ * x) = P y := fun y ↦ by
      rw [← Finset.mul_sum,
        Fintype.sum_equiv (Equiv.mulLeft y⁻¹) (fun x ↦ groupConvPow P t (y⁻¹ * x))
          (groupConvPow P t) fun _ ↦ rfl,
        ih, mul_one]
    simp_rw [hinner]; exact hsum

private lemma ofReal_groupConvPow [DecidableEq G] (P : G → ℝ) (t : ℕ) (g : G) :
    ((groupConvPow P t g : ℝ) : ℂ) = groupConvPow (fun s ↦ (P s : ℂ)) t g := by
  induction t generalizing g with
  | zero =>
    rw [groupConvPow_zero, groupConvPow_zero]
    by_cases hg : g = 1 <;> [subst hg; skip] <;> simp [Pi.single_eq_of_ne, *]
  | succ t ih =>
    simp only [groupConvPow_succ, groupConv_apply, Complex.ofReal_sum, Complex.ofReal_mul, ih]

private lemma sum_norm_char_le_card {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) [ρ.IsIrreducible] :
    ∑ g : G, ‖ρ.character g‖ ≤ (Fintype.card G : ℝ) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hpair := ClassFunction.characterPairing_ofCharacter_self (k := ℂ) ρ
  rw [ClassFunction.characterPairing_ofCharacter, Nat.card_eq_fintype_card] at hpair
  have hsq : ∑ g : G, ‖ρ.character g‖ ^ 2 = (Fintype.card G : ℝ) :=
    Complex.ofReal_injective <| by
      have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Complex.ofReal_sum, Complex.ofReal_natCast, ← mul_inv_cancel_left₀ hG (∑ g : G, _),
        show (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ((‖ρ.character g‖ ^ 2 : ℝ) : ℂ) = 1 from by
          rw [← hpair]; congr 1
          exact Finset.sum_congr rfl fun g _ ↦ by
            rw [← Representation.conj_char ρ g, Complex.mul_conj']; push_cast; rfl,
        mul_one]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun g : G ↦ ‖ρ.character g‖)
  rw [Finset.card_univ, hsq, ← sq] at hcs
  have hnn : 0 ≤ ∑ g : G, ‖ρ.character g‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hGnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  nlinarith

variable (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- **Lemma 8** (general Fourier inversion formula without inner-product assumptions):
$f(g) = \sum_i \frac{d_i}{|G|}\,\mathrm{Tr}(\rho_i(g^{-1})\,\widehat{f}(\rho_i))$. -/
theorem fourier_inversion_general (f : G → ℂ) (g : G) :
    f g =
      ∑ i : ι, ((Module.finrank ℂ (V i) : ℂ) / (Fintype.card G : ℂ)) *
        LinearMap.trace ℂ (V i) (ρ i g⁻¹ ∘ₗ fourierTransform f (ρ i)) := by
  rw [fourier_inversion ρ hind hcard f g, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring

/-- **Lemma 7** (`\label{modifiedULM}`, Teyssier's Modified Upper Bound Lemma): for any real-valued
class function $P$ on a finite group $G$ with $\sum_{g \in G} P(g) = 1$, subset
$S \subseteq \iota \setminus \{i_0\}$, and step count $t \in \mathbb{N}$,
$$\left|\|P^{\star t} - U\|_{\mathrm{TV}} - \frac{1}{2|G|} \sum_{g \in G}
\left\|\sum_{i \in S} d_i s_i^t\,\overline{\chi_i(g)}\right\|\right| \le
\frac{1}{2} \sum_{i \in (\iota \setminus \{i_0\}) \setminus S} d_i \|s_i^t\|,$$
where $s_i = \mathrm{Tr}(\widehat{P}(\rho_i)) / d_i$. -/
theorem modified_upper_bound_lemma [DecidableEq G] [DecidableEq ι]
    {i₀ : ι} (hi₀ : Nonempty ((ρ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {P : G → ℝ} (hsum : ∑ g : G, P g = 1) (hconj : ∀ x y : G, P (y * x * y⁻¹) = P x)
    {S : Finset ι} (hS : S ⊆ Finset.univ.erase i₀) (t : ℕ) :
    let s : ι → ℂ := fun i ↦
      LinearMap.trace ℂ (V i) (fourierTransform (fun g ↦ (P g : ℂ)) (ρ i)) /
        (Module.finrank ℂ (V i) : ℂ)
    |tvDistVec (groupConvPow P t) (uniformProb G) -
      (1 / (2 * (Fintype.card G : ℝ))) * ∑ g : G,
        ‖∑ i ∈ S, (Module.finrank ℂ (V i) : ℂ) * (s i) ^ t * star ((ρ i).character g)‖| ≤
      (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ.erase i₀) \ S,
        (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ := by
  intro s
  let f : G → ℂ := fun g ↦ ((groupConvPow P t g - uniformProb G g : ℝ) : ℂ)
  let term : ι → G → ℂ := fun i g ↦
    (Module.finrank ℂ (V i) : ℂ) * (s i) ^ t * star ((ρ i).character g)
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_i₀ : fourierTransform f (ρ i₀) = 0 := by
    rw [fourierTransform_eq_sum_smul_id_of_equiv_trivial hi₀, ← Complex.ofReal_sum,
      Finset.sum_sub_distrib, sum_groupConvPow_eq_one hsum t,
      (isProbDist_uniformProb (G := G)).sum_eq_one, sub_self, Complex.ofReal_zero, zero_smul]
  have hf_ne : ∀ i : ι, i ≠ i₀ →
      fourierTransform f (ρ i) = ((s i) ^ t) • LinearMap.id := fun i hi ↦ by
    rw [show f = groupConvPow (fun g ↦ (P g : ℂ)) t - (fun _ ↦ (Fintype.card G : ℂ)⁻¹) from
        funext fun g ↦ by simp only [f, Pi.sub_apply, uniformProb_apply, Complex.ofReal_sub,
          ofReal_groupConvPow, Complex.ofReal_inv, Complex.ofReal_natCast],
      fourierTransform_sub, fourierTransform_uniform_cases ρ hind hi₀ i, ite_eq_right hi, sub_zero,
      fourierTransform_convPow_class (fun x y ↦ by rw [hconj x y]) (ρ i) t]
  have hinv_pt : ∀ g : G,
      |groupConvPow P t g - uniformProb G g| =
        (Fintype.card G : ℝ)⁻¹ * ‖∑ i ∈ Finset.univ.erase i₀, term i g‖ := fun g ↦ by
    have hfg : f g = (Fintype.card G : ℂ)⁻¹ * ∑ i ∈ Finset.univ.erase i₀, term i g := by
      rw [fourier_inversion_general ρ hind hcard f g,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hf_i₀, LinearMap.comp_zero, map_zero,
        mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hf_ne i (Finset.mem_erase.mp hi).1, LinearMap.comp_smul, LinearMap.comp_id, map_smul,
        smul_eq_mul]
      change ((Module.finrank ℂ (V i) : ℂ) / (Fintype.card G : ℂ)) *
          ((s i) ^ t * (ρ i).character g⁻¹) = (Fintype.card G : ℂ)⁻¹ * term i g
      rw [← Representation.conj_char (ρ i) g, ← RCLike.star_def, div_eq_mul_inv]; dsimp [term]; ring
    simpa only [f, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv,
      Complex.norm_natCast] using congrArg norm hfg
  have htv : tvDistVec (groupConvPow P t) (uniformProb G) =
      (1 / (2 * (Fintype.card G : ℝ))) * ∑ g : G, ‖∑ i ∈ Finset.univ.erase i₀, term i g‖ := by
    rw [tvDistVec_apply]; simp_rw [hinv_pt, ← Finset.mul_sum]; ring
  have hscale : (0 : ℝ) < 1 / (2 * (Fintype.card G : ℝ)) := by positivity
  rw [htv, ← mul_sub, abs_mul, abs_of_pos hscale, ← Finset.sum_sub_distrib]
  calc (1 / (2 * (Fintype.card G : ℝ))) *
        |∑ g : G, (‖∑ i ∈ Finset.univ.erase i₀, term i g‖ - ‖∑ i ∈ S, term i g‖)|
      ≤ (1 / (2 * (Fintype.card G : ℝ))) *
          ∑ g : G, |‖∑ i ∈ Finset.univ.erase i₀, term i g‖ - ‖∑ i ∈ S, term i g‖| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hscale.le
    _ ≤ (1 / (2 * (Fintype.card G : ℝ))) *
          ∑ g : G, ‖∑ i ∈ (Finset.univ.erase i₀) \ S, term i g‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ by
          rw [show ∑ i ∈ (Finset.univ.erase i₀) \ S, term i g =
            ∑ i ∈ Finset.univ.erase i₀, term i g - ∑ i ∈ S, term i g by
              rw [← Finset.sum_sdiff hS, add_sub_cancel_right]]
          exact abs_norm_sub_norm_le _ _) hscale.le
    _ ≤ (1 / (2 * (Fintype.card G : ℝ))) *
          ∑ g : G, ∑ i ∈ (Finset.univ.erase i₀) \ S, ‖term i g‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ norm_sum_le _ _) hscale.le
    _ = (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ.erase i₀) \ S,
          (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ *
            ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖(ρ i).character g‖) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [show ∀ g : G, ‖term i g‖ = (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ *
          ‖(ρ i).character g‖ from fun g ↦ by
            simp only [term, norm_mul, Complex.norm_natCast, norm_star], ← Finset.mul_sum]
        ring
    _ ≤ (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ.erase i₀) \ S,
          (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
          have hchar : (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖(ρ i).character g‖ ≤ 1 := by
            rw [inv_mul_le_iff₀ hGpos, mul_one]; exact sum_norm_char_le_card (ρ i)
          have hnn : 0 ≤ (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ := by positivity
          nlinarith) (by positivity)

/-- **Theorem 3** (central / class-function specialization without `InnerProductSpace`):
for any conjugation-invariant probability distribution $P$ on $G$,
$\|P^{\star k} - U\|_{\mathrm{TV}}^2 \le \frac{1}{4} \sum_{i \neq i_0} d_i^2\,
\bigl\|d_i^{-1} \sum_{s \in G} P(s)\,\chi_{\rho_i}(s)\bigr\|^{2k}$. -/
theorem upper_bound_lemma_central [DecidableEq G] [DecidableEq ι]
    {i₀ : ι} (hi₀ : Nonempty ((ρ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {P : G → ℝ} (hP : IsProbDist P) (hconj : ∀ s t : G, P (t * s * t⁻¹) = P s) (k : ℕ) :
    tvDistVec (groupConvPow P k) (uniformProb G) ^ 2 ≤
      (1 / 4 : ℝ) *
        ∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (V i) : ℝ) ^ 2 *
          ‖(∑ s : G, (P s : ℂ) * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)‖ ^ (2 * k) := by
  have hds := diaconis_shahshahani_upper_bound_central ρ hind hcard hi₀ hP hconj k
  rw [tvDistVec_apply]; simp_rw [uniformProb_apply]; linarith

/-- **Lemma 7** (`\label{modifiedULM}`, complex class-function form of Teyssier's Modified Upper
Bound Lemma): for any complex-valued class function $P : G \to \mathbb{C}$ with
$\sum_{g \in G} P(g) = 1$, subset $S \subseteq \iota \setminus \{i_0\}$, and step count
$t \in \mathbb{N}$,
$$\left|\frac{1}{2} \sum_{g \in G} \|P^{\star t}(g) - |G|^{-1}\| - \frac{1}{2|G|} \sum_{g \in G}
\left\|\sum_{i \in S} d_i s_i^t\,\overline{\chi_i(g)}\right\|\right| \le
\frac{1}{2} \sum_{i \in (\iota \setminus \{i_0\}) \setminus S} d_i \|s_i^t\|,$$
where $s_i = \mathrm{Tr}(\widehat{P}(\rho_i)) / d_i$. -/
theorem modified_upper_bound_lemma_complex [DecidableEq G] [DecidableEq ι]
    {i₀ : ι} (hi₀ : Nonempty ((ρ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {P : G → ℂ} (hsum : ∑ g : G, P g = 1) (hconj : ∀ x y : G, P (y * x * y⁻¹) = P x)
    {S : Finset ι} (hS : S ⊆ Finset.univ.erase i₀) (t : ℕ) :
    let s : ι → ℂ := fun i ↦
      LinearMap.trace ℂ (V i) (fourierTransform P (ρ i)) / (Module.finrank ℂ (V i) : ℂ)
    |(1 / 2 : ℝ) * ∑ g : G, ‖groupConvPow P t g - (Fintype.card G : ℂ)⁻¹‖ -
      (1 / (2 * (Fintype.card G : ℝ))) * ∑ g : G,
        ‖∑ i ∈ S, (Module.finrank ℂ (V i) : ℂ) * (s i) ^ t * star ((ρ i).character g)‖| ≤
      (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ.erase i₀) \ S,
        (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ := by
  intro s
  let f : G → ℂ := fun g ↦ groupConvPow P t g - (Fintype.card G : ℂ)⁻¹
  let term : ι → G → ℂ := fun i g ↦
    (Module.finrank ℂ (V i) : ℂ) * (s i) ^ t * star ((ρ i).character g)
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf_i₀ : fourierTransform f (ρ i₀) = 0 := by
    rw [fourierTransform_eq_sum_smul_id_of_equiv_trivial hi₀]
    have hsf : ∑ g : G, f g = 0 := by
      simp only [f, Finset.sum_sub_distrib, sum_groupConvPow_complex_eq_one hsum t,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hGne, sub_self]
    rw [hsf, zero_smul]
  have hf_ne : ∀ i : ι, i ≠ i₀ →
      fourierTransform f (ρ i) = ((s i) ^ t) • LinearMap.id := fun i hi ↦ by
    rw [show f = groupConvPow P t - (fun _ ↦ (Fintype.card G : ℂ)⁻¹) from rfl,
      fourierTransform_sub, fourierTransform_uniform_cases ρ hind hi₀ i, ite_eq_right hi, sub_zero,
      fourierTransform_convPow_class (fun x y ↦ by rw [hconj x y]) (ρ i) t]
  have hinv_pt : ∀ g : G,
      ‖groupConvPow P t g - (Fintype.card G : ℂ)⁻¹‖ =
        (Fintype.card G : ℝ)⁻¹ * ‖∑ i ∈ Finset.univ.erase i₀, term i g‖ := fun g ↦ by
    have hfg : f g = (Fintype.card G : ℂ)⁻¹ * ∑ i ∈ Finset.univ.erase i₀, term i g := by
      rw [fourier_inversion_general ρ hind hcard f g,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hf_i₀, LinearMap.comp_zero, map_zero,
        mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hf_ne i (Finset.mem_erase.mp hi).1, LinearMap.comp_smul, LinearMap.comp_id, map_smul,
        smul_eq_mul]
      change ((Module.finrank ℂ (V i) : ℂ) / (Fintype.card G : ℂ)) *
          ((s i) ^ t * (ρ i).character g⁻¹) = (Fintype.card G : ℂ)⁻¹ * term i g
      rw [← Representation.conj_char (ρ i) g, ← RCLike.star_def, div_eq_mul_inv]; dsimp [term]; ring
    simpa only [f, norm_mul, norm_inv, Complex.norm_natCast] using congrArg norm hfg
  have htv : (1 / 2 : ℝ) * ∑ g : G, ‖groupConvPow P t g - (Fintype.card G : ℂ)⁻¹‖ =
      (1 / (2 * (Fintype.card G : ℝ))) * ∑ g : G, ‖∑ i ∈ Finset.univ.erase i₀, term i g‖ := by
    simp_rw [hinv_pt, ← Finset.mul_sum]; ring
  have hscale : (0 : ℝ) < 1 / (2 * (Fintype.card G : ℝ)) := by positivity
  rw [htv, ← mul_sub, abs_mul, abs_of_pos hscale, ← Finset.sum_sub_distrib]
  calc (1 / (2 * (Fintype.card G : ℝ))) *
        |∑ g : G, (‖∑ i ∈ Finset.univ.erase i₀, term i g‖ - ‖∑ i ∈ S, term i g‖)|
      ≤ (1 / (2 * (Fintype.card G : ℝ))) *
          ∑ g : G, |‖∑ i ∈ Finset.univ.erase i₀, term i g‖ - ‖∑ i ∈ S, term i g‖| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hscale.le
    _ ≤ (1 / (2 * (Fintype.card G : ℝ))) *
          ∑ g : G, ‖∑ i ∈ (Finset.univ.erase i₀) \ S, term i g‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ by
          rw [show ∑ i ∈ (Finset.univ.erase i₀) \ S, term i g =
            ∑ i ∈ Finset.univ.erase i₀, term i g - ∑ i ∈ S, term i g by
              rw [← Finset.sum_sdiff hS, add_sub_cancel_right]]
          exact abs_norm_sub_norm_le _ _) hscale.le
    _ ≤ (1 / (2 * (Fintype.card G : ℝ))) *
          ∑ g : G, ∑ i ∈ (Finset.univ.erase i₀) \ S, ‖term i g‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ norm_sum_le _ _) hscale.le
    _ = (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ.erase i₀) \ S,
          (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ *
            ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖(ρ i).character g‖) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [show ∀ g : G, ‖term i g‖ = (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ *
          ‖(ρ i).character g‖ from fun g ↦ by
            simp only [term, norm_mul, Complex.norm_natCast, norm_star], ← Finset.mul_sum]
        ring
    _ ≤ (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ.erase i₀) \ S,
          (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
          have hchar : (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖(ρ i).character g‖ ≤ 1 := by
            rw [inv_mul_le_iff₀ hGpos, mul_one]; exact sum_norm_char_le_card (ρ i)
          have hnn : 0 ≤ (Module.finrank ℂ (V i) : ℝ) * ‖(s i) ^ t‖ := by positivity
          nlinarith) (by positivity)

end ModifiedUBL

/-- **Formalization note #2 counterexample**: without the unit-mass assumption
$\sum_{g \in G} P(g) = 1$, Lemma 7 fails on $\mathfrak{S}_2$ with the
class function $P \equiv 0$, $t = 1$, and $S = \emptyset$, giving $\mathrm{LHS} = \frac{1}{2} > 0
= \mathrm{RHS}$. -/
theorem modified_upper_bound_lemma_without_sum_one_counterexample :
    ∃ (ρ : Fin 2 → Representation ℂ (Equiv.Perm (Fin 2)) ℂ),
      (∀ i, (ρ i).IsIrreducible) ∧
      (Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) ∧
      Nat.card (Fin 2) = Nat.card (ConjClasses (Equiv.Perm (Fin 2))) ∧
      Nonempty ((ρ 0).Equiv (Representation.trivial ℂ (Equiv.Perm (Fin 2)) ℂ)) ∧
      let P : Equiv.Perm (Fin 2) → ℝ := 0
      (∀ x y : Equiv.Perm (Fin 2), P (y * x * y⁻¹) = P x) ∧
      let S : Finset (Fin 2) := ∅
      let s : Fin 2 → ℂ := fun i ↦
        LinearMap.trace ℂ ℂ (fourierTransform (fun g ↦ (P g : ℂ)) (ρ i)) /
          (Module.finrank ℂ ℂ : ℂ)
      let lhs : ℝ := |tvDistVec (groupConvPow P 1) (uniformProb (Equiv.Perm (Fin 2))) -
        (1 / (2 * (Fintype.card (Equiv.Perm (Fin 2)) : ℝ))) * ∑ g : Equiv.Perm (Fin 2),
          ‖∑ i ∈ S, (Module.finrank ℂ ℂ : ℂ) * (s i) ^ 1 * star ((ρ i).character g)‖|
      let rhs : ℝ := (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ.erase (0 : Fin 2)) \ S,
        (Module.finrank ℂ ℂ : ℝ) * ‖(s i) ^ 1‖
      lhs = 1 / 2 ∧ rhs = 0 ∧ ¬ lhs ≤ rhs := by
  refine ⟨permTwoIrrep, permTwoIrrep_isIrreducible, permTwoIrrep_pairwise,
    card_fin_two_eq_card_conjClasses_perm_two, ⟨Representation.Equiv.refl _⟩, fun _ _ ↦ rfl, ?_⟩
  dsimp only
  apply fun {a b : ℝ} (ha : a = 1 / 2) (hb : b = 0) ↦
    (⟨ha, hb, by rw [ha, hb]; norm_num⟩ : a = 1 / 2 ∧ b = 0 ∧ ¬ a ≤ b)
  · rw [groupConvPow_one, tvDistVec_apply]
    simp only [Finset.sum_empty, norm_zero, Finset.sum_const_zero, mul_zero, sub_zero,
      Pi.zero_apply, zero_sub, abs_neg, uniformProb_apply, Fintype.card_perm, Fintype.card_fin]
    rw [sum_perm_fin_two]; norm_num
  · simp [show ∀ i : Fin 2, fourierTransform (fun _ ↦ (0 : ℂ)) (permTwoIrrep i) = 0 from
      fun i ↦ fourierTransform_zero (permTwoIrrep i)]

/-- **Lemma 7 specialized to random transpositions on $\mathfrak{S}_n$**: for $n \ge 2$, $t \in
\mathbb{N}$, and any subset $S \subseteq \widehat{\mathfrak{S}_n} \setminus \{(n)\}$,
$$\left|\|\nu_n^{\star t} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}} -
\frac{1}{2 n!} \sum_{\sigma \in \mathfrak{S}_n}
\left|\sum_{\lambda \in S} d_\lambda\,\theta(\lambda)^t\,\chi^\lambda(\sigma)\right|\right| \le
\frac{1}{2} \sum_{\lambda \in (\widehat{\mathfrak{S}_n} \setminus \{(n)\}) \setminus S}
d_\lambda\,|\theta(\lambda)|^t.$$ -/
theorem modified_upper_bound_lemma_randomTranspositions {n : ℕ} (hn : 2 ≤ n) (t : ℕ)
    {S : Finset n.Partition}
    (hS : S ⊆ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)) :
    have : NeZero n := ⟨by omega⟩
    |tvDistVec (groupConvPow (randomTranspositionDist n) t) (uniformProb (Equiv.Perm (Fin n))) -
      (1 / (2 * (n ! : ℝ))) * ∑ σ : Equiv.Perm (Fin n),
        (|∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) *
          (randomTranspositionMultiplier lam : ℝ) ^ t * (spechtChar lam σ : ℝ)|)| ≤
      (1 / 2 : ℝ) * ∑ lam ∈ ((Finset.univ : Finset n.Partition).erase
          (Nat.Partition.indiscrete n)) \ S,
        (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) *
          |(randomTranspositionMultiplier lam : ℝ)| ^ t := by
  intro
  let ρ : ∀ lam : n.Partition, Representation ℂ (Equiv.Perm (Fin n)) (spechtModuleℂ lam) :=
    fun lam ↦ (spechtModuleℂ lam).ρ
  have : ∀ lam : n.Partition, (ρ lam).IsIrreducible := fun lam ↦
    (FDRep.simple_iff_isIrreducible (spechtModuleℂ lam)).mp inferInstance
  have hind : Pairwise fun lam κ : n.Partition ↦ IsEmpty ((ρ lam).Equiv (ρ κ)) := fun lam κ hne ↦
    ⟨fun e ↦ hne ((spechtModuleℂ_iso_iff lam κ).mp (nonempty_fdRepIso_iff.mpr ⟨e⟩))⟩
  have hcard : Nat.card n.Partition = Nat.card (ConjClasses (Equiv.Perm (Fin n))) :=
    Nat.card_congr (partitionEquivConjClasses n)
  have hi₀ : Nonempty ((ρ (Nat.Partition.indiscrete n)).Equiv
      (Representation.trivial ℂ (Equiv.Perm (Fin n)) ℂ)) := by
    have htriv : ∀ σ : Equiv.Perm (Fin n), ρ (Nat.Partition.indiscrete n) σ = LinearMap.id :=
      fun σ ↦ by
        change (spechtModuleℂ (Nat.Partition.indiscrete n)).ρ σ = LinearMap.id
        rw [spechtModuleℂ_def, spechtModule_indiscrete_ρ_eq_trivial n, FDRep.of_ρ',
          Representation.baseChange_apply]
        exact LinearMap.baseChange_id
    have hb : Module.Basis (Fin 1) ℂ (spechtModuleℂ (Nat.Partition.indiscrete n)) :=
      (Module.finBasis ℂ _).reindex
        (finCongr (by rw [finrank_spechtModuleℂ, finrank_spechtModule_indiscrete]))
    exact ⟨Representation.Equiv.mk (hb.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ))
      fun σ ↦ by ext v; simp [htriv σ]⟩
  have hbase := modified_upper_bound_lemma ρ hind hcard hi₀
    (isProbDist_randomTranspositionDist n).sum_eq_one (randomTranspositionDist_conj (n := n)) hS t
  have hs_val : ∀ lam : n.Partition,
      LinearMap.trace ℂ (spechtModuleℂ lam)
          (fourierTransform (fun σ ↦ (randomTranspositionDist n σ : ℂ)) (ρ lam)) /
          (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) =
        ((randomTranspositionMultiplier lam : ℝ) : ℂ) := fun lam ↦ by
    rw [trace_fourierTransform]
    simpa only [Complex.ofReal_ratCast, FDRep.character, Representation.character, ρ] using
      sum_randomTranspositionDist_mul_spechtChar hn lam
  have hchar_val : ∀ (lam : n.Partition) (σ : Equiv.Perm (Fin n)),
      star ((ρ lam).character σ) = ((spechtChar lam σ : ℝ) : ℂ) := fun lam σ ↦ by
    rw [show (ρ lam).character σ = ((spechtChar lam σ : ℤ) : ℂ) from
        character_spechtModuleℂ_intCast lam σ,
      ← Complex.ofReal_intCast, RCLike.star_def, Complex.conj_ofReal]
  dsimp only at hbase
  rw [Fintype.card_perm, Fintype.card_fin] at hbase
  simp_rw [hs_val, hchar_val, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hbase
  refine le_trans (le_of_eq ?_) hbase
  congr 2; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show ∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) *
        (((randomTranspositionMultiplier lam : ℝ) : ℂ)) ^ t *
        ((spechtChar lam σ : ℝ) : ℂ) =
      ((∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) *
        (randomTranspositionMultiplier lam : ℝ) ^ t * (spechtChar lam σ : ℝ) : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]

private def permThreeSignChar : Equiv.Perm (Fin 3) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Equiv.Perm.sign

private def permThreeReflSubmodule : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) where
  carrier := {v | v 0 + v 1 + v 2 = 0}
  add_mem' {u v} hu hv := by
    change u 0 + u 1 + u 2 = 0 at hu
    change v 0 + v 1 + v 2 = 0 at hv
    change (u + v) 0 + (u + v) 1 + (u + v) 2 = 0
    simp only [PiLp.add_apply]
    linear_combination hu + hv
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change v 0 + v 1 + v 2 = 0 at hv
    change (c • v) 0 + (c • v) 1 + (c • v) 2 = 0
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination c * hv

private lemma finrank_permThreeReflSubmodule :
    Module.finrank ℂ permThreeReflSubmodule = 2 := by
  let lin : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v 0 + v 1 + v 2
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c v ↦ by simp; ring }
  have hker : permThreeReflSubmodule = LinearMap.ker lin := by
    ext v; rfl
  have hsurj : LinearMap.range lin = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine ⟨WithLp.toLp 2 (fun k : Fin 3 ↦ if k = 0 then z else 0), ?_⟩
    simp [lin]
  have hrk := LinearMap.finrank_range_add_finrank_ker lin
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, finrank_euclideanSpace_fin] at hrk
  omega

private noncomputable def permThreeReflLin (σ : Equiv.Perm (Fin 3)) :
    permThreeReflSubmodule →ₗ[ℂ] permThreeReflSubmodule where
  toFun v :=
    ⟨WithLp.toLp 2 (fun k : Fin 3 ↦ v.1 (σ⁻¹ k)), by
      change v.1 (σ⁻¹ 0) + v.1 (σ⁻¹ 1) + v.1 (σ⁻¹ 2) = 0
      have hsum : v.1 (σ⁻¹ 0) + v.1 (σ⁻¹ 1) + v.1 (σ⁻¹ 2) = ∑ k : Fin 3, v.1 (σ⁻¹ k) := by
        rw [Fin.sum_univ_three]
      rw [hsum, Fintype.sum_equiv σ⁻¹ _ (fun k ↦ v.1 k) fun _ ↦ rfl, Fin.sum_univ_three]
      exact v.2⟩
  map_add' u v := by apply Subtype.ext; apply PiLp.ext; intro k; simp
  map_smul' c v := by apply Subtype.ext; apply PiLp.ext; intro k; simp

private noncomputable def permThreeReflRep :
    Representation ℂ (Equiv.Perm (Fin 3)) permThreeReflSubmodule where
  toFun := permThreeReflLin
  map_one' := by ext v k; simp [permThreeReflLin]; rfl
  map_mul' σ τ := by ext v k; simp [permThreeReflLin]; rfl

private lemma permThreeReflRep_unitary (σ : Equiv.Perm (Fin 3))
    (u v : permThreeReflSubmodule) :
    ⟪permThreeReflRep σ u, permThreeReflRep σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  change ⟪(permThreeReflLin σ u).1, (permThreeReflLin σ v).1⟫_ℂ = ⟪u.1, v.1⟫_ℂ
  simp only [PiLp.inner_apply, permThreeReflLin]
  exact Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ rfl

private lemma permThreeReflRep_isIrreducible : permThreeReflRep.IsIrreducible := by
  have : Nontrivial permThreeReflSubmodule :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_permThreeReflSubmodule]; norm_num)
  constructor
  intro U
  have hle : Module.finrank ℂ U.toSubmodule ≤ 2 := by
    simpa [finrank_permThreeReflSubmodule] using Submodule.finrank_le U.toSubmodule
  rcases Nat.lt_trichotomy (Module.finrank ℂ U.toSubmodule) 1 with h0 | h1 | hgt
  · left
    have h0' : Module.finrank ℂ U.toSubmodule = 0 := by omega
    exact Subrepresentation.ext (Submodule.finrank_eq_zero.mp h0')
  · exfalso
    obtain ⟨u, hu⟩ := finrank_eq_one_iff'.mp h1
    have hu_mem : (u : permThreeReflSubmodule) ∈ U.toSubmodule := u.2
    have hu_ne : (u : permThreeReflSubmodule) ≠ 0 := Subtype.coe_ne_coe.mpr hu.1
    have hspec : ∀ σ : Equiv.Perm (Fin 3), ∃ c : ℂ, permThreeReflRep σ u = c • u := by
      intro σ
      obtain ⟨c, hc⟩ := hu.2 ⟨permThreeReflRep σ u, U.apply_mem_toSubmodule σ hu_mem⟩
      exact ⟨c, Subtype.ext_iff.mp hc.symm⟩
    have hsum : u.1.1 0 + u.1.1 1 + u.1.1 2 = 0 := u.1.2
    obtain ⟨c, hc⟩ := hspec (Equiv.swap 0 1)
    have hc0 : u.1.1 1 = c * u.1.1 0 := by
      simpa [permThreeReflRep, permThreeReflLin] using congrArg (fun x ↦ x.1 0) hc
    have hc1 : u.1.1 0 = c * u.1.1 1 := by
      simpa [permThreeReflRep, permThreeReflLin] using congrArg (fun x ↦ x.1 1) hc
    have hc2 : u.1.1 2 = c * u.1.1 2 := by
      simpa [permThreeReflRep, permThreeReflLin,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
          (by decide : (2 : Fin 3) ≠ 1)] using
        congrArg (fun x ↦ x.1 2) hc
    obtain ⟨d, hd⟩ := hspec (Equiv.swap 1 2)
    have hd0 : u.1.1 0 = d * u.1.1 0 := by
      simpa [permThreeReflRep, permThreeReflLin,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (0 : Fin 3) ≠ 2)] using
        congrArg (fun x ↦ x.1 0) hd
    have hd1 : u.1.1 2 = d * u.1.1 1 := by
      simpa [permThreeReflRep, permThreeReflLin] using congrArg (fun x ↦ x.1 1) hd
    have hd2 : u.1.1 1 = d * u.1.1 2 := by
      simpa [permThreeReflRep, permThreeReflLin] using congrArg (fun x ↦ x.1 2) hd
    apply hu_ne
    apply Subtype.ext
    apply PiLp.ext
    intro k
    have h0zero : u.1.1 0 = 0 := by
      by_cases hc_one : c = 1
      · have h10 : u.1.1 1 = u.1.1 0 := by rw [hc0, hc_one, one_mul]
        have h20 : u.1.1 2 = -2 * u.1.1 0 := by linear_combination hsum - h10
        have heq1 : -2 * u.1.1 0 = d * u.1.1 0 := by rw [← h20, ← h10, hd1]
        linear_combination (hd0 - heq1) / 3
      · have hu2 : u.1.1 2 = 0 := by
          have hmul : (c - 1) * u.1.1 2 = 0 := by linear_combination -hc2
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc_one)
        have h10 : u.1.1 1 = -u.1.1 0 := by linear_combination hsum - hu2
        have heq2 : -u.1.1 0 = 0 := by rw [← h10, hd2, hu2, mul_zero]
        linear_combination -heq2
    have h1zero : u.1.1 1 = 0 := by rw [hc0, h0zero, mul_zero]
    have h2zero : u.1.1 2 = 0 := by linear_combination hsum - h0zero - h1zero
    fin_cases k <;> simp [h0zero, h1zero, h2zero]
  · right
    have h2 : Module.finrank ℂ U.toSubmodule = 2 := by omega
    exact Subrepresentation.ext (Submodule.eq_top_of_finrank_eq
      (h2.trans finrank_permThreeReflSubmodule.symm))

/-- **Non-abelian witness for Theorem 3**: on $G = \mathfrak{S}_3$, the trivial
1D representation, the sign 1D representation, and the standard 2D reflection representation on
$\{v \in \mathbb{C}^3 : v_0 + v_1 + v_2 = 0\}$ form a complete family of pairwise inequivalent
unitary irreducible representations satisfying the Upper Bound Lemma for the non-uniform
random-transpositions distribution on $\mathfrak{S}_3$. -/
theorem upper_bound_lemma_nonabelian_witness :
    ∃ (W : Fin 3 → Type)
      (_ : ∀ i, NormedAddCommGroup (W i))
      (_ : ∀ i, InnerProductSpace ℂ (W i))
      (_ : ∀ i, FiniteDimensional ℂ (W i))
      (ρ : ∀ i, Representation ℂ (Equiv.Perm (Fin 3)) (W i))
      (P : Equiv.Perm (Fin 3) → ℝ),
      (∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
      (∃ S : Submodule ℂ (EuclideanSpace ℂ (Fin 3)),
        (∀ v, v ∈ S ↔ v 0 + v 1 + v 2 = 0) ∧ W 2 = (S : Type)) ∧
      Module.finrank ℂ (W 0) = 1 ∧
      Module.finrank ℂ (W 1) = 1 ∧
      Module.finrank ℂ (W 2) = 2 ∧
      (∀ i, (ρ i).IsIrreducible) ∧
      (Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) ∧
      Nat.card (Fin 3) = Nat.card (ConjClasses (Equiv.Perm (Fin 3))) ∧
      (∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) ∧
      Nonempty ((ρ 0).Equiv (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ)) ∧
      IsProbDist P ∧
      0 < tvDistVec P (uniformProb (Equiv.Perm (Fin 3))) ∧
      tvDistVec P (uniformProb (Equiv.Perm (Fin 3))) ^ 2 ≤
        (1 / 4 : ℝ) *
          ∑ i ∈ (Finset.univ : Finset (Fin 3)).erase 0,
            (Module.finrank ℂ (W i) : ℝ) *
              (LinearMap.trace ℂ (W i)
                (fourierTransform (fun s ↦ (P s : ℂ)) (ρ i) ∘ₗ
                  (fourierTransform (fun s ↦ (P s : ℂ)) (ρ i)).adjoint)).re := by
  let W : Fin 3 → Type
    | ⟨0, _⟩ => ℂ
    | ⟨1, _⟩ => ℂ
    | ⟨2, _⟩ => permThreeReflSubmodule
  let instNormed : ∀ i : Fin 3, NormedAddCommGroup (W i)
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
  let instInner : ∀ i : Fin 3, InnerProductSpace ℂ (W i)
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
  let instFinDim : ∀ i : Fin 3, FiniteDimensional ℂ (W i)
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
  let ρ : ∀ i : Fin 3, Representation ℂ (Equiv.Perm (Fin 3)) (W i)
    | ⟨0, _⟩ => Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ
    | ⟨1, _⟩ => Representation.ofLinearCharacter permThreeSignChar
    | ⟨2, _⟩ => permThreeReflRep
  have hirr : ∀ i : Fin 3, (ρ i).IsIrreducible
    | ⟨0, _⟩ => Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
    | ⟨1, _⟩ => Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
    | ⟨2, _⟩ => permThreeReflRep_isIrreducible
  have hind : Pairwise fun i j : Fin 3 ↦ IsEmpty ((ρ i).Equiv (ρ j)) := fun i j hij ↦
    ⟨fun e ↦ by
      have hdim : Module.finrank ℂ (W i) = Module.finrank ℂ (W j) := e.toLinearEquiv.finrank_eq
      have hch := congrFun (Representation.char_iso e) (Equiv.swap 0 1)
      have h0 : (ρ ⟨0, by decide⟩).character (Equiv.swap 0 1) = 1 := by
        change LinearMap.trace ℂ ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 1; simp
      have h1 : (ρ ⟨1, by decide⟩).character (Equiv.swap 0 1) = -1 := by
        change (Representation.ofLinearCharacter permThreeSignChar).character (Equiv.swap 0 1) = -1
        simp [Representation.char_ofLinearCharacter, permThreeSignChar,
          Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
      have hd0 : Module.finrank ℂ (W ⟨0, by decide⟩) = 1 := Module.finrank_self ℂ
      have hd1 : Module.finrank ℂ (W ⟨1, by decide⟩) = 1 := Module.finrank_self ℂ
      have hd2 : Module.finrank ℂ (W ⟨2, by decide⟩) = 2 := finrank_permThreeReflSubmodule
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact absurd (h0.symm.trans (hch.trans h1)) (by norm_num)
      · exact absurd (hd0.symm.trans (hdim.trans hd2)) (by decide)
      · exact absurd (h1.symm.trans (hch.trans h0)) (by norm_num)
      · exact absurd rfl hij
      · exact absurd (hd1.symm.trans (hdim.trans hd2)) (by decide)
      · exact absurd (hd2.symm.trans (hdim.trans hd0)) (by decide)
      · exact absurd (hd2.symm.trans (hdim.trans hd1)) (by decide)
      · exact absurd rfl hij⟩
  have hcard : Nat.card (Fin 3) = Nat.card (ConjClasses (Equiv.Perm (Fin 3))) := by
    let f3 : Fin 3 → ConjClasses (Equiv.Perm (Fin 3))
      | ⟨0, _⟩ => ConjClasses.mk 1
      | ⟨1, _⟩ => ConjClasses.mk (Equiv.swap 0 1)
      | ⟨2, _⟩ => ConjClasses.mk (Equiv.swap 0 1 * Equiv.swap 1 2)
    refine Nat.card_congr (Equiv.ofBijective f3 ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩)
    · fin_cases i <;> fin_cases j <;>
        simp only [f3, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hij ⊢ <;>
        exact absurd hij (by decide)
    · refine Quot.inductionOn c fun σ ↦ ?_
      have hσ : (∃ c : Equiv.Perm (Fin 3), c * 1 * c⁻¹ = σ) ∨
          (∃ c : Equiv.Perm (Fin 3), c * Equiv.swap 0 1 * c⁻¹ = σ) ∨
          (∃ c : Equiv.Perm (Fin 3), c * (Equiv.swap 0 1 * Equiv.swap 1 2) * c⁻¹ = σ) := by
        decide +revert
      rcases hσ with h | h | h
      · refine ⟨⟨0, by decide⟩, ?_⟩
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr h)
      · refine ⟨⟨1, by decide⟩, ?_⟩
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr h)
      · refine ⟨⟨2, by decide⟩, ?_⟩
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr h)
  have hunit : ∀ (i : Fin 3) (g : Equiv.Perm (Fin 3)) (u v : W i),
      ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ := fun i g u v ↦ by
    fin_cases i
    · rfl
    · change ⟪Representation.ofLinearCharacter permThreeSignChar g u,
        Representation.ofLinearCharacter permThreeSignChar g v⟫_ℂ = ⟪u, v⟫_ℂ
      simp only [Representation.ofLinearCharacter_apply, permThreeSignChar, MonoidHom.comp_apply,
        Units.coe_map]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
    · exact permThreeReflRep_unitary g u v
  have hi₀ : Nonempty ((ρ 0).Equiv (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ)) :=
    ⟨Representation.Equiv.refl _⟩
  let P : Equiv.Perm (Fin 3) → ℝ := randomTranspositionDist 3
  have hP : IsProbDist P := isProbDist_randomTranspositionDist 3
  have hne_unif : P ≠ uniformProb (Equiv.Perm (Fin 3)) := fun h ↦ by
    have h1 := congrFun h 1
    have hw := (randomTranspositionDist_three_witness).1
    rw [uniformProb_apply, Fintype.card_perm, Fintype.card_fin] at h1
    change randomTranspositionDist 3 (1 : Equiv.Perm (Fin 3)) = ((3 ! : ℕ) : ℝ)⁻¹ at h1
    rw [hw] at h1
    norm_num at h1
  have hpos_tv : 0 < tvDistVec P (uniformProb (Equiv.Perm (Fin 3))) :=
    lt_of_le_of_ne (tvDistVec_nonneg _ _) (Ne.symm (mt tvDistVec_eq_zero_iff.mp hne_unif))
  refine ⟨W, instNormed, instInner, instFinDim, ρ, P,
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩,
    ⟨permThreeReflSubmodule, fun _ ↦ Iff.rfl, rfl⟩,
    Module.finrank_self ℂ, Module.finrank_self ℂ, finrank_permThreeReflSubmodule,
    hirr, hind, hcard, hunit, hi₀, hP, hpos_tv,
    @upper_bound_lemma (Equiv.Perm (Fin 3)) (Fin 3) _ _ _ W instNormed instInner instFinDim
      ρ hirr hind hcard hunit _ (0 : Fin 3) hi₀ P hP⟩

end Papers.arxiv_2112_04655
