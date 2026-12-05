module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otmane Benchiheb, Fatimaezzahra Sadek,
   Mohamed Amouch, "On super-rigid and uniformly super-rigid operators", arXiv:2108.01424,
   https://arxiv.org/abs/2108.01424. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Rigidity.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2108_01424.RealBlockMatrix

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import PaperLib.Dynamics.LinearDynamics.Rigidity.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2108_01424.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Finite-Dimensional Real Characterization (`arXiv:2108.01424v1`, Section 4)

Formalization of the real finite-dimensional characterization theorem in Section 4 of
*On super-rigid and uniformly super-rigid operators* by Otmane Benchiheb, Fatimaezzahra Sadek, and
Mohamed Amouch (`arXiv:2108.01424v1`, submitted 2021-08-03;
`main.tex` lines 757–832).

We prove the four-way equivalence `Papers.arxiv_2108_01424.tfae_superRecurrent_real_euclidean`
between super-recurrence, super-rigidity, uniform super-rigidity, and similarity to a canonical real
block-diagonal matrix `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix sgn a b` with $R > 0$,
$\mathrm{sgn}_i \in \{R, -R\}$, and $a_j^2 + b_j^2 = R^2$, together with explicit counterexamples
witnessing the necessity of both $R > 0$ and $a_j^2 + b_j^2 = R^2$ omitted in the source text.

## Main declarations

- **Real finite-dimensional characterization (`main.tex:759–793`)**:
  `Papers.arxiv_2108_01424.tfae_superRecurrent_real_euclidean`,
  `Papers.arxiv_2108_01424.exists_nontrivial_realSuperRigidBlockMatrix_tfae_witness`.
- **Section 4 repaired-statement counterexamples (`main.tex:784–791`)**:
  `Papers.arxiv_2108_01424.real_literal_block_form_without_pos_not_superRecurrent`,
  `Papers.arxiv_2108_01424.real_literal_block_form_without_norm_eq_not_superRecurrent`.

## Source correspondence

Corresponds to the real finite-dimensional part of Section 4 of
`main.tex` (`arXiv:2108.01424v1`, lines 757–832):

- Real finite-dimensional theorem (`main.tex:759–793`):
  `Papers.arxiv_2108_01424.tfae_superRecurrent_real_euclidean`,
  `Papers.arxiv_2108_01424.exists_nontrivial_realSuperRigidBlockMatrix_tfae_witness`.
- Omitted hypotheses in `(4)` (`main.tex:784–791`):
  `Papers.arxiv_2108_01424.real_literal_block_form_without_pos_not_superRecurrent`,
  `Papers.arxiv_2108_01424.real_literal_block_form_without_norm_eq_not_superRecurrent`.

## Formalization notes

1. Typo at `main.tex:760` (`arXiv:2108.01424v1`): states `Let T \in \mathbb{R}^d` instead of
   `T \in \mathcal{B}(\mathbb{R}^d)`
   (`T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)`).
2. Omitted hypotheses in item `(4)` at `main.tex:784–791` (`arXiv:2108.01424v1`): does not state
   $R > 0$ (allowing the singular zero matrix at $R = 0$ for $d \ge 1$,
   `real_literal_block_form_without_pos_not_superRecurrent`) and does not impose $a^2 + b^2 = R^2$
   on the $2 \times 2$ blocks (allowing non-super-recurrent invertible block matrices such as
   $\mathrm{diag}(1, 2, 2)$ with $R = 1$,
   `real_literal_block_form_without_norm_eq_not_superRecurrent`).
-/

@[expose] public section

namespace Papers.arxiv_2108_01424

open Dynamics

section RealBlockHelpers

private lemma finset_eigenspace_sum_eq_zero_real
    {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (S : Finset ℂ) (g : ℂ → V) (hg_mem : ∀ μ ∈ S, g μ ∈ f.eigenspace μ)
    (hsum : ∑ μ ∈ S, g μ = 0) :
    ∀ μ ∈ S, g μ = 0 := by
  intro μ hμ
  have hind : iSupIndep f.eigenspace := Module.End.eigenspaces_iSupIndep f
  rw [iSupIndep_def] at hind
  have h1 : g μ ∈ f.eigenspace μ := hg_mem μ hμ
  have heq : g μ = - ∑ ν ∈ S.erase μ, g ν := by
    have hsplit : g μ + ∑ ν ∈ S.erase μ, g ν = 0 := by
      simpa only [Finset.add_sum_erase S g hμ] using hsum
    exact eq_neg_of_add_eq_zero_left hsplit
  have h2 : g μ ∈ ⨆ (ν : ℂ) (_ : ν ≠ μ), f.eigenspace ν := by
    rw [heq]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun ν hν ↦ ?_)
    exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem
      (Finset.ne_of_mem_erase hν) (hg_mem ν (Finset.mem_of_mem_erase hν)))
  exact Submodule.disjoint_def.mp (hind μ) (g μ) h1 h2

private lemma ofReal_re_eq_half_add_conj {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (z : TauCeti.Complexification X) :
    TauCeti.Complexification.ofReal z.re =
      ((1 / 2 : ℂ)) • z + ((1 / 2 : ℂ)) • TauCeti.Complexification.conj X z := by
  ext
  · simp only [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.add_re,
      TauCeti.Complexification.smul_re, TauCeti.Complexification.conj_re,
      TauCeti.Complexification.conj_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_smul, sub_zero]
    module
  · simp only [TauCeti.Complexification.ofReal_im, TauCeti.Complexification.add_im,
      TauCeti.Complexification.smul_im, TauCeti.Complexification.conj_re,
      TauCeti.Complexification.conj_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_smul, zero_add]
    module

private lemma ofReal_im_eq_half_I_sub_conj {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (z : TauCeti.Complexification X) :
    TauCeti.Complexification.ofReal z.im =
      ((-Complex.I / 2 : ℂ)) • z + ((Complex.I / 2 : ℂ)) • TauCeti.Complexification.conj X z := by
  ext
  · simp only [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.add_re,
      TauCeti.Complexification.smul_re, TauCeti.Complexification.conj_re,
      TauCeti.Complexification.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_div,
      zero_smul, zero_sub]
    module
  · simp only [TauCeti.Complexification.ofReal_im, TauCeti.Complexification.add_im,
      TauCeti.Complexification.smul_im, TauCeti.Complexification.conj_re,
      TauCeti.Complexification.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_div,
      zero_smul, add_zero]
    module

private lemma ofReal_add {X : Type*} [NormedAddCommGroup X] (x y : X) :
    TauCeti.Complexification.ofReal (x + y) =
      TauCeti.Complexification.ofReal x + TauCeti.Complexification.ofReal y := by
  ext1 <;> simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
    TauCeti.Complexification.add_re, TauCeti.Complexification.add_im]

private lemma ofReal_sum {X ι : Type*} [NormedAddCommGroup X]
    (s : Finset ι) (g : ι → X) :
    TauCeti.Complexification.ofReal (∑ i ∈ s, g i) =
      ∑ i ∈ s, TauCeti.Complexification.ofReal (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.Complexification.ofReal_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ofReal_add, ih]

private lemma ofReal_complex_ofReal_smul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℝ) (x : X) :
    (r : ℂ) • TauCeti.Complexification.ofReal x =
      TauCeti.Complexification.ofReal (r • x) := by
  ext1 <;> simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]

private lemma real_comb_complexification_pair {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p q : ℝ) (z : TauCeti.Complexification X) :
    (p : ℂ) • TauCeti.Complexification.ofReal z.re +
        (q : ℂ) • TauCeti.Complexification.ofReal z.im =
      (((p : ℂ) - Complex.I * (q : ℂ)) / 2) • z +
        (((p : ℂ) + Complex.I * (q : ℂ)) / 2) • TauCeti.Complexification.conj X z := by
  rw [ofReal_re_eq_half_add_conj z, ofReal_im_eq_half_I_sub_conj z, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : (p : ℂ) * (1 / 2 : ℂ) + (q : ℂ) * (-Complex.I / 2 : ℂ) =
      ((p : ℂ) - Complex.I * (q : ℂ)) / 2 := by ring
  have h2 : (p : ℂ) * (1 / 2 : ℂ) + (q : ℂ) * (Complex.I / 2 : ℂ) =
      ((p : ℂ) + Complex.I * (q : ℂ)) / 2 := by ring
  calc
    ((p : ℂ) * (1 / 2)) • z + ((p : ℂ) * (1 / 2)) • TauCeti.Complexification.conj X z +
        (((q : ℂ) * (-Complex.I / 2)) • z +
          ((q : ℂ) * (Complex.I / 2)) • TauCeti.Complexification.conj X z)
        = (((p : ℂ) * (1 / 2) + (q : ℂ) * (-Complex.I / 2)) • z) +
          (((p : ℂ) * (1 / 2) + (q : ℂ) * (Complex.I / 2)) •
            TauCeti.Complexification.conj X z) := by
          abel_nf
          rw [add_smul, add_smul]
          abel
    _ = (((p : ℂ) - Complex.I * (q : ℂ)) / 2) • z +
          (((p : ℂ) + Complex.I * (q : ℂ)) / 2) • TauCeti.Complexification.conj X z := by
          rw [h1, h2]

private lemma complexify_eigen_partition_finrank {d : ℕ}
    [FiniteDimensional ℂ (TauCeti.Complexification (EuclideanSpace ℝ (Fin d)))]
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hsemi : ⨆ μ : ℂ, Module.End.eigenspace T.complexify.toLinearMap μ = ⊤) :
    (∑ μ ∈ (Module.End.finite_hasEigenvalue T.complexify.toLinearMap).toFinset.filter
        (fun μ : ℂ ↦ μ.im = 0),
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.re)) +
    2 * (∑ μ ∈ (Module.End.finite_hasEigenvalue T.complexify.toLinearMap).toFinset.filter
        (fun μ : ℂ ↦ 0 < μ.im),
      Module.finrank ℂ (Module.End.eigenspace T.complexify.toLinearMap μ)) = d := by
  let f : Module.End ℂ (TauCeti.Complexification (EuclideanSpace ℝ (Fin d))) :=
    T.complexify.toLinearMap
  let E := (Module.End.finite_hasEigenvalue f).toFinset
  let E_real := E.filter (fun μ : ℂ ↦ μ.im = 0)
  let E_pos := E.filter (fun μ : ℂ ↦ 0 < μ.im)
  let E_neg := E.filter (fun μ : ℂ ↦ μ.im < 0)
  have hE_top : ⨆ μ : E, f.eigenspace μ.1 = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← hsemi]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ ∈ E
    · exact le_iSup (fun ν : E ↦ f.eigenspace ν.1) ⟨μ, hμ⟩
    · have hbot : f.eigenspace μ = ⊥ := by
        by_contra hne
        exact hμ ((Set.Finite.mem_toFinset _).mpr hne)
      rw [hbot]
      exact bot_le
  have hind : iSupIndep (fun μ : E ↦ f.eigenspace μ.1) :=
    (Module.End.eigenspaces_iSupIndep f).comp Subtype.coe_injective
  have hfin_sum : ∑ μ ∈ E, Module.finrank ℂ (f.eigenspace μ) = d := by
    have hfin := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind
    rw [hE_top, finrank_top, TauCeti.Complexification.finrank_eq,
      finrank_euclideanSpace_fin] at hfin
    calc
      ∑ μ ∈ E, Module.finrank ℂ (f.eigenspace μ)
          = ∑ μ ∈ E.attach, Module.finrank ℂ (f.eigenspace μ.1) :=
            (Finset.sum_attach E (fun μ ↦ Module.finrank ℂ (f.eigenspace μ))).symm
      _ = ∑ μ : E, Module.finrank ℂ (f.eigenspace μ.1) := by rw [Finset.univ_eq_attach]
      _ = d := hfin.symm
  have hdisj_rp : Disjoint E_real E_pos :=
    Finset.disjoint_filter.mpr fun μ _ h1 h2 ↦ h2.ne' h1
  have hdisj_rpn : Disjoint (E_real ∪ E_pos) E_neg :=
    Finset.disjoint_left.mpr fun μ hμ hneg ↦ by
      simp only [E_real, E_pos, E_neg, Finset.mem_union, Finset.mem_filter] at hμ hneg
      rcases hμ with h | h <;> linarith
  have hE_union : E = (E_real ∪ E_pos) ∪ E_neg := by
    ext μ
    simp only [E_real, E_pos, E_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hμ
      rcases lt_trichotomy μ.im 0 with hlt | heq | hgt
      · exact Or.inr ⟨hμ, hlt⟩
      · exact Or.inl (Or.inl ⟨hμ, heq⟩)
      · exact Or.inl (Or.inr ⟨hμ, hgt⟩)
    · rintro ((⟨hμ, _⟩ | ⟨hμ, _⟩) | ⟨hμ, _⟩) <;> exact hμ
  have hconj_eig : ∀ μ : ℂ, f.HasEigenvalue μ → f.HasEigenvalue (starRingEnd ℂ μ) := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv' : f.HasEigenvector (starRingEnd ℂ μ)
        (TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d)) v) := by
      refine ⟨?_, ?_⟩
      · rw [ContinuousLinearMap.conj_mem_genEigenspace_complexify_iff]
        exact hv.1
      · intro h0
        have := congrArg (TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d))) h0
        rw [TauCeti.Complexification.conj_conj, map_zero] at this
        exact hv.2 this
    exact Module.End.hasEigenvalue_of_hasEigenvector hv'
  have hpos_neg : ∑ μ ∈ E_pos, Module.finrank ℂ (f.eigenspace μ) =
      ∑ μ ∈ E_neg, Module.finrank ℂ (f.eigenspace μ) := by
    refine Finset.sum_nbij' (starRingEnd ℂ) (starRingEnd ℂ) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      simp only [E_pos, E_neg, E, Set.Finite.mem_toFinset, Finset.mem_filter] at hμ ⊢
      exact ⟨hconj_eig μ hμ.1, by simp [hμ.2]⟩
    · intro ν hν
      simp only [E_pos, E_neg, E, Set.Finite.mem_toFinset, Finset.mem_filter] at hν ⊢
      exact ⟨hconj_eig ν hν.1, by simp [hν.2]⟩
    · intro μ _; exact Complex.conj_conj μ
    · intro ν _; exact Complex.conj_conj ν
    · intro μ _; exact (finrank_eigenspace_complexify_conj T μ).symm
  have hreal_eq : ∑ μ ∈ E_real, Module.finrank ℂ (f.eigenspace μ) =
      ∑ μ ∈ E_real, Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.re) := by
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have him : μ.im = 0 := (Finset.mem_filter.mp hμ).2
    have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him
    conv_lhs => rw [hμ_eq]
    exact ContinuousLinearMap.finrank_eigenspace_complexify_ofReal T μ.re
  rw [hE_union, Finset.sum_union hdisj_rpn, Finset.sum_union hdisj_rp,
    hreal_eq, ← hpos_neg] at hfin_sum
  change (∑ μ ∈ E_real, Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.re)) +
      2 * (∑ μ ∈ E_pos, Module.finrank ℂ (f.eigenspace μ)) = d
  linarith

private lemma real_block_basis_linearIndependent {d : ℕ}
    [FiniteDimensional ℂ (TauCeti.Complexification (EuclideanSpace ℝ (Fin d)))]
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (E_real E_pos : Finset ℂ)
    (hE_real : ∀ μ ∈ E_real, Module.End.HasEigenvalue T.complexify.toLinearMap μ ∧ μ.im = 0)
    (hE_pos : ∀ μ ∈ E_pos, Module.End.HasEigenvalue T.complexify.toLinearMap μ ∧ 0 < μ.im)
    (eR : Fin E_real.card ≃ E_real) (eC : Fin E_pos.card ≃ E_pos)
    (dimsR : Fin E_real.card → ℕ) (dimsC : Fin E_pos.card → ℕ)
    (hdimsR : ∀ k, dimsR k = Module.finrank ℝ (Module.End.eigenspace T.toLinearMap (eR k).1.re))
    (hdimsC : ∀ k, dimsC k =
      Module.finrank ℂ (Module.End.eigenspace T.complexify.toLinearMap (eC k).1))
    (vReal : (i : Fin (∑ k, dimsR k)) → EuclideanSpace ℝ (Fin d))
    (hvReal : ∀ i : Fin (∑ k, dimsR k),
      let idxR := finSigmaFinEquiv.symm i
      let bR := Module.finBasis ℝ (Module.End.eigenspace T.toLinearMap (eR idxR.1).1.re)
      vReal i = (bR (Fin.cast (hdimsR idxR.1) idxR.2) : EuclideanSpace ℝ (Fin d)))
    (zPos : (j : Fin (∑ k, dimsC k)) →
      TauCeti.Complexification (EuclideanSpace ℝ (Fin d)))
    (hzPos : ∀ j : Fin (∑ k, dimsC k),
      let idxC := finSigmaFinEquiv.symm j
      let bC := Module.finBasis ℂ (Module.End.eigenspace T.complexify.toLinearMap (eC idxC.1).1)
      zPos j = (bC (Fin.cast (hdimsC idxC.1) idxC.2) :
        TauCeti.Complexification (EuclideanSpace ℝ (Fin d)))) :
    let r := ∑ k, dimsR k
    let s := ∑ k, dimsC k
    let vecSigma : (Σ k : Fin r ⊕ Fin s, realSuperRigidBlockSize r s k) →
        EuclideanSpace ℝ (Fin d) :=
      fun ⟨k, p⟩ ↦ match k with
        | Sum.inl i => vReal i
        | Sum.inr j => if p = 0 then (zPos j).re else (zPos j).im
    LinearIndependent ℝ (vecSigma ∘ (realSuperRigidSigmaEquiv r s).symm) := by
  intro r s vecSigma
  let f : Module.End ℂ (TauCeti.Complexification (EuclideanSpace ℝ (Fin d))) :=
    T.complexify.toLinearMap
  let E : Finset ℂ := E_real ∪ E_pos ∪ E_pos.image (starRingEnd ℂ)
  rw [linearIndependent_equiv' (realSuperRigidSigmaEquiv r s).symm rfl]
  rw [Fintype.linearIndependent_iff]
  intro c hc x
  have hsum_split :
      (∑ i : Fin r, c ⟨Sum.inl i, 0⟩ • vReal i) +
      (∑ j : Fin s, (c ⟨Sum.inr j, 0⟩ • (zPos j).re +
        c ⟨Sum.inr j, 1⟩ • (zPos j).im)) = 0 := by
    rw [Fintype.sum_sigma, Fintype.sum_sum_type] at hc
    simpa [vecSigma, Fin.sum_univ_one, Fin.sum_univ_two] using hc
  let cr : Fin r → ℝ := fun i ↦ c ⟨Sum.inl i, 0⟩
  let cp : Fin s → ℝ := fun j ↦ c ⟨Sum.inr j, 0⟩
  let cq : Fin s → ℝ := fun j ↦ c ⟨Sum.inr j, 1⟩
  let idxR : Fin r ≃ Σ k : Fin E_real.card, Fin (dimsR k) := finSigmaFinEquiv.symm
  let idxC : Fin s ≃ Σ k : Fin E_pos.card, Fin (dimsC k) := finSigmaFinEquiv.symm
  let g : ℂ → TauCeti.Complexification (EuclideanSpace ℝ (Fin d)) := fun μ ↦
    (∑ i : Fin r, if (eR (idxR i).1).1 = μ then
        (cr i : ℂ) • TauCeti.Complexification.ofReal (vReal i) else 0) +
    (∑ j : Fin s, if (eC (idxC j).1).1 = μ then
        (((cp j : ℂ) - Complex.I * (cq j : ℂ)) / 2) • zPos j else 0) +
    (∑ j : Fin s, if starRingEnd ℂ (eC (idxC j).1).1 = μ then
        (((cp j : ℂ) + Complex.I * (cq j : ℂ)) / 2) •
          TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d)) (zPos j) else 0)
  have hg_mem : ∀ μ ∈ E, g μ ∈ f.eigenspace μ := fun μ _ ↦ by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.sum_mem _ fun i _ ↦ ?_
      split_ifs with hμ
      · rw [← hμ]
        have hre_mem : vReal i ∈ Module.End.eigenspace T.toLinearMap (eR (idxR i).1).1.re := by
          rw [hvReal i]
          exact (Module.finBasis ℝ
            (Module.End.eigenspace T.toLinearMap (eR (idxR i).1).1.re)
            (Fin.cast (hdimsR (idxR i).1) (idxR i).2)).2
        have hc_mem : TauCeti.Complexification.ofReal (vReal i) ∈
            f.eigenspace ((eR (idxR i).1).1.re : ℂ) := by
          rw [ContinuousLinearMap.mem_eigenspace_complexify_ofReal_iff,
            TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
          exact ⟨hre_mem, Submodule.zero_mem _⟩
        have him0 : (eR (idxR i).1).1 = ((eR (idxR i).1).1.re : ℂ) :=
          Complex.ext rfl (hE_real _ (eR (idxR i).1).2).2
        rw [him0]
        exact Submodule.smul_mem _ _ hc_mem
      · exact Submodule.zero_mem _
    · refine Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs with hμ
      · rw [← hμ]
        refine Submodule.smul_mem _ _ ?_
        rw [hzPos j]
        exact (Module.finBasis ℂ (f.eigenspace (eC (idxC j).1).1)
          (Fin.cast (hdimsC (idxC j).1) (idxC j).2)).2
      · exact Submodule.zero_mem _
    · refine Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs with hμ
      · rw [← hμ]
        refine Submodule.smul_mem _ _ ?_
        change TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d)) (zPos j) ∈
          f.genEigenspace (starRingEnd ℂ (eC (idxC j).1).1) 1
        rw [ContinuousLinearMap.conj_mem_genEigenspace_complexify_iff]
        rw [hzPos j]
        exact (Module.finBasis ℂ (f.eigenspace (eC (idxC j).1).1)
          (Fin.cast (hdimsC (idxC j).1) (idxC j).2)).2
      · exact Submodule.zero_mem _
  have hsum_g : ∑ μ ∈ E, g μ = 0 := by
    have hE1 : ∀ i : Fin r, (eR (idxR i).1).1 ∈ E := fun i ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (eR (idxR i).1).2)
    have hE2 : ∀ j : Fin s, (eC (idxC j).1).1 ∈ E := fun j ↦
      Finset.mem_union_left _ (Finset.mem_union_right _ (eC (idxC j).1).2)
    have hE3 : ∀ j : Fin s, starRingEnd ℂ (eC (idxC j).1).1 ∈ E := fun j ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (eC (idxC j).1).2)
    have hs1 : (∑ μ ∈ E, ∑ i : Fin r,
          if (eR (idxR i).1).1 = μ then
            (cr i : ℂ) • TauCeti.Complexification.ofReal (vReal i) else 0) =
        ∑ i : Fin r, (cr i : ℂ) • TauCeti.Complexification.ofReal (vReal i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left (hE1 i)]
    have hs2 : (∑ μ ∈ E, ∑ j : Fin s,
          if (eC (idxC j).1).1 = μ then
            (((cp j : ℂ) - Complex.I * (cq j : ℂ)) / 2) • zPos j else 0) =
        ∑ j : Fin s, (((cp j : ℂ) - Complex.I * (cq j : ℂ)) / 2) • zPos j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left (hE2 j)]
    have hs3 : (∑ μ ∈ E, ∑ j : Fin s,
          if starRingEnd ℂ (eC (idxC j).1).1 = μ then
            (((cp j : ℂ) + Complex.I * (cq j : ℂ)) / 2) •
              TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d)) (zPos j) else 0) =
        ∑ j : Fin s, (((cp j : ℂ) + Complex.I * (cq j : ℂ)) / 2) •
          TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d)) (zPos j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left (hE3 j)]
    dsimp only [g]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs1, hs2, hs3, add_assoc,
      ← Finset.sum_add_distrib]
    have hpair : ∀ j : Fin s,
        (((cp j : ℂ) - Complex.I * (cq j : ℂ)) / 2) • zPos j +
          (((cp j : ℂ) + Complex.I * (cq j : ℂ)) / 2) •
            TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d)) (zPos j) =
        (cp j : ℂ) • TauCeti.Complexification.ofReal (zPos j).re +
          (cq j : ℂ) • TauCeti.Complexification.ofReal (zPos j).im :=
      fun j ↦ (real_comb_complexification_pair (cp j) (cq j) (zPos j)).symm
    simp_rw [hpair, ofReal_complex_ofReal_smul, ← ofReal_add, ← ofReal_sum, ← ofReal_add]
    rw [hsum_split, TauCeti.Complexification.ofReal_zero]
  have hkill := finset_eigenspace_sum_eq_zero_real f E g hg_mem hsum_g
  have hcr_zero : ∀ i : Fin r, cr i = 0 := fun i ↦ by
    have hμ0 := hkill (eR (idxR i).1).1
      (Finset.mem_union_left _ (Finset.mem_union_left _ (eR (idxR i).1).2))
    dsimp only [g] at hμ0
    have him0 : (eR (idxR i).1).1.im = 0 := (hE_real _ (eR (idxR i).1).2).2
    have hs2_zero : (∑ j : Fin s, if (eC (idxC j).1).1 = (eR (idxR i).1).1 then
        (((cp j : ℂ) - Complex.I * (cq j : ℂ)) / 2) • zPos j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ by
        have hpos := (hE_pos _ (eC (idxC j).1).2).2
        linarith [congrArg Complex.im heq]
    have hs3_zero : (∑ j : Fin s, if starRingEnd ℂ (eC (idxC j).1).1 = (eR (idxR i).1).1 then
        (((cp j : ℂ) + Complex.I * (cq j : ℂ)) / 2) •
          TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d)) (zPos j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ by
        have hpos := (hE_pos _ (eC (idxC j).1).2).2
        have him := congrArg Complex.im heq
        simp only [Complex.conj_im] at him
        linarith
    rw [hs2_zero, hs3_zero, add_zero, add_zero] at hμ0
    have hre := congrArg (TauCeti.Complexification.reCLM (EuclideanSpace ℝ (Fin d))) hμ0
    rw [map_sum, map_zero] at hre
    let k₀ := (idxR i).1
    have hblock : (∑ p : Fin (dimsR k₀), cr (idxR.symm ⟨k₀, p⟩) •
        ((Module.finBasis ℝ (Module.End.eigenspace T.toLinearMap (eR k₀).1.re))
          (Fin.cast (hdimsR k₀) p) : EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [← hre]
      dsimp only [k₀]
      rw [← idxR.symm.sum_comp (fun i' ↦ TauCeti.Complexification.reCLM (EuclideanSpace ℝ (Fin d))
          (if (eR (idxR i').1).1 = (eR (idxR i).1).1 then
            (cr i' : ℂ) • TauCeti.Complexification.ofReal (vReal i') else 0)),
        Fintype.sum_sigma, Fintype.sum_eq_single (idxR i).1]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hmem : (eR (idxR (idxR.symm ⟨(idxR i).1, p⟩)).1).1 = (eR (idxR i).1).1 := by simp
        rw [ite_eq_left hmem, ofReal_complex_ofReal_smul, TauCeti.Complexification.reCLM_apply,
          TauCeti.Complexification.ofReal_re, hvReal]
        generalize hq : idxR (idxR.symm ⟨(idxR i).1, p⟩) = q
        have hq' : q = ⟨(idxR i).1, p⟩ := hq.symm.trans (idxR.apply_symm_apply _)
        subst hq'
        rfl
      · intro k hk
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : (eR (idxR (idxR.symm ⟨k, p⟩)).1).1 ≠ (eR (idxR i).1).1 := by
          intro heq
          apply hk
          have := eR.injective (Subtype.ext heq)
          simpa using this
        rw [ite_eq_right hne, map_zero]
    have hsub : ∑ p : Fin (dimsR k₀), cr (idxR.symm ⟨k₀, p⟩) •
        (Module.finBasis ℝ (Module.End.eigenspace T.toLinearMap (eR k₀).1.re))
          (Fin.cast (hdimsR k₀) p) = 0 :=
      Subtype.ext (by simpa using hblock)
    have hlin := (Module.finBasis ℝ (Module.End.eigenspace T.toLinearMap (eR k₀).1.re)).reindex
      (finCongr (hdimsR k₀).symm) |>.linearIndependent
    have h0 := Fintype.linearIndependent_iff.mp hlin (fun p ↦ cr (idxR.symm ⟨k₀, p⟩))
      (by simpa using hsub) (idxR i).2
    simpa [k₀] using h0
  have hcpq_zero : ∀ j : Fin s, cp j = 0 ∧ cq j = 0 := fun j ↦ by
    have hμ0 := hkill (eC (idxC j).1).1
      (Finset.mem_union_left _ (Finset.mem_union_right _ (eC (idxC j).1).2))
    dsimp only [g] at hμ0
    have hpos_j : 0 < (eC (idxC j).1).1.im := (hE_pos _ (eC (idxC j).1).2).2
    have hs1_zero : (∑ i : Fin r, if (eR (idxR i).1).1 = (eC (idxC j).1).1 then
        (cr i : ℂ) • TauCeti.Complexification.ofReal (vReal i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun heq ↦ by
        have him := (hE_real _ (eR (idxR i).1).2).2
        linarith [congrArg Complex.im heq]
    have hs3_zero : (∑ j' : Fin s, if starRingEnd ℂ (eC (idxC j').1).1 = (eC (idxC j).1).1 then
        (((cp j' : ℂ) + Complex.I * (cq j' : ℂ)) / 2) •
          TauCeti.Complexification.conj (EuclideanSpace ℝ (Fin d)) (zPos j') else 0) = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ ite_eq_right fun heq ↦ by
        have hpos_j' := (hE_pos _ (eC (idxC j').1).2).2
        have him := congrArg Complex.im heq
        simp only [Complex.conj_im] at him
        linarith
    rw [hs1_zero, zero_add, hs3_zero, add_zero] at hμ0
    let k₀ := (idxC j).1
    have hblock : (∑ p : Fin (dimsC k₀),
        (((cp (idxC.symm ⟨k₀, p⟩) : ℂ) - Complex.I * (cq (idxC.symm ⟨k₀, p⟩) : ℂ)) / 2) •
          ((Module.finBasis ℂ (f.eigenspace (eC k₀).1)) (Fin.cast (hdimsC k₀) p) :
            TauCeti.Complexification (EuclideanSpace ℝ (Fin d)))) = 0 := by
      rw [← hμ0]
      dsimp only [k₀]
      rw [← idxC.symm.sum_comp (fun j' ↦
          if (eC (idxC j').1).1 = (eC (idxC j).1).1 then
            (((cp j' : ℂ) - Complex.I * (cq j' : ℂ)) / 2) • zPos j' else 0),
        Fintype.sum_sigma, Fintype.sum_eq_single (idxC j).1]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hmem : (eC (idxC (idxC.symm ⟨(idxC j).1, p⟩)).1).1 = (eC (idxC j).1).1 := by simp
        rw [ite_eq_left hmem, hzPos]
        generalize hq : idxC (idxC.symm ⟨(idxC j).1, p⟩) = q
        have hq' : q = ⟨(idxC j).1, p⟩ := hq.symm.trans (idxC.apply_symm_apply _)
        subst hq'
        rfl
      · intro k hk
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : (eC (idxC (idxC.symm ⟨k, p⟩)).1).1 ≠ (eC (idxC j).1).1 := by
          intro heq
          apply hk
          have := eC.injective (Subtype.ext heq)
          simpa using this
        exact ite_eq_right hne
    have hsub : ∑ p : Fin (dimsC k₀),
        (((cp (idxC.symm ⟨k₀, p⟩) : ℂ) - Complex.I * (cq (idxC.symm ⟨k₀, p⟩) : ℂ)) / 2) •
          (Module.finBasis ℂ (f.eigenspace (eC k₀).1)) (Fin.cast (hdimsC k₀) p) = 0 :=
      Subtype.ext (by simpa using hblock)
    have hlin := (Module.finBasis ℂ (f.eigenspace (eC k₀).1)).reindex
      (finCongr (hdimsC k₀).symm) |>.linearIndependent
    have hcoeff := Fintype.linearIndependent_iff.mp hlin
      (fun p ↦ ((cp (idxC.symm ⟨k₀, p⟩) : ℂ) - Complex.I * (cq (idxC.symm ⟨k₀, p⟩) : ℂ)) / 2)
      (by simpa using hsub) (idxC j).2
    have hc_eq : (cp j : ℂ) - Complex.I * (cq j : ℂ) = 0 := by
      have hh : ((cp j : ℂ) - Complex.I * (cq j : ℂ)) / 2 = 0 := by simpa [k₀] using hcoeff
      linear_combination 2 * hh
    have hre := congrArg Complex.re hc_eq
    have him := congrArg Complex.im hc_eq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, sub_zero, Complex.zero_re,
      Complex.sub_im, Complex.mul_im, one_mul, zero_add, zero_sub, Complex.zero_im] at hre him
    exact ⟨hre, neg_eq_zero.mp him⟩
  rcases x with ⟨k, p⟩
  cases k with
  | inl i =>
    fin_cases p
    exact hcr_zero i
  | inr j =>
    fin_cases p
    · exact (hcpq_zero j).1
    · exact (hcpq_zero j).2

end RealBlockHelpers

section RealFiniteDimensional

private lemma real_block_basis_similarity {d r s : ℕ} (hdim : r + 2 * s = d)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    (vecSigma : (Σ k : Fin r ⊕ Fin s, realSuperRigidBlockSize r s k) →
      EuclideanSpace ℝ (Fin d))
    (hvec_lin : LinearIndependent ℝ (vecSigma ∘ (realSuperRigidSigmaEquiv r s).symm))
    (hvec_real : ∀ i : Fin r, T (vecSigma ⟨Sum.inl i, 0⟩) = sgn i • vecSigma ⟨Sum.inl i, 0⟩)
    (hvec_rot0 : ∀ j : Fin s, T (vecSigma ⟨Sum.inr j, 0⟩) =
      a j • vecSigma ⟨Sum.inr j, 0⟩ + (-b j) • vecSigma ⟨Sum.inr j, 1⟩)
    (hvec_rot1 : ∀ j : Fin s, T (vecSigma ⟨Sum.inr j, 1⟩) =
      b j • vecSigma ⟨Sum.inr j, 0⟩ + a j • vecSigma ⟨Sum.inr j, 1⟩) :
    ∃ P : Matrix (Fin d) (Fin d) ℝ, IsUnit P.det ∧
      P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis T.toLinearMap * P =
        Matrix.reindex (finCongr hdim) (finCongr hdim)
          (realSuperRigidBlockMatrix sgn a b) := by
  let vec : Fin (r + 2 * s) → EuclideanSpace ℝ (Fin d) :=
    vecSigma ∘ (realSuperRigidSigmaEquiv r s).symm
  let vecD : Fin d → EuclideanSpace ℝ (Fin d) := vec ∘ (finCongr hdim).symm
  have hvecD_lin : LinearIndependent ℝ vecD :=
    hvec_lin.comp _ (finCongr hdim).symm.injective
  let b_bas : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank' vecD hvecD_lin (by simp)
  have hb_eq : ∀ q : Fin (r + 2 * s), b_bas (finCongr hdim q) = vec q := fun q ↦ by
    have h := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank' vecD hvecD_lin (by simp))
      (finCongr hdim q)
    rw [h]
    exact congrArg vec (Equiv.symm_apply_apply (finCongr hdim) q)
  let std := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let P : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b_bas std LinearMap.id
  let Q : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix std b_bas LinearMap.id
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hQP : Q * P = 1 := by
    dsimp only [P, Q]
    rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hP_unit : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hQ_eq : P⁻¹ = Q := by
    calc
      P⁻¹ = P⁻¹ * (P * Q) := by rw [hPQ, Matrix.mul_one]
      _ = (P⁻¹ * P) * Q := by rw [Matrix.mul_assoc]
      _ = Q := by rw [Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
  have hT_mat : LinearMap.toMatrix b_bas b_bas T.toLinearMap =
      Matrix.reindex (finCongr hdim) (finCongr hdim)
        (realSuperRigidBlockMatrix sgn a b) := by
    ext p' q'
    obtain ⟨p, rfl⟩ := (finCongr hdim).surjective p'
    obtain ⟨q, rfl⟩ := (finCongr hdim).surjective q'
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.symm_apply_apply]
    change b_bas.repr (T (b_bas (finCongr hdim q))) (finCongr hdim p) =
      realSuperRigidBlockMatrix sgn a b p q
    obtain ⟨⟨kp, up⟩, rfl⟩ := (realSuperRigidSigmaEquiv r s).surjective p
    obtain ⟨⟨kq, uq⟩, rfl⟩ := (realSuperRigidSigmaEquiv r s).surjective q
    have hs_inl : ∀ i : Fin r,
        realSuperRigidSigmaEquiv r s ⟨Sum.inl i, 0⟩ = Fin.castAdd (2 * s) i :=
      fun i ↦ realSuperRigidSigmaEquiv_inl i 0
    have hs_inr : ∀ (j : Fin s) (u : Fin 2),
        realSuperRigidSigmaEquiv r s ⟨Sum.inr j, u⟩ = realSuperRigidRotIdx j u :=
      fun j u ↦ realSuperRigidSigmaEquiv_inr j u
    have hb_inl : ∀ i : Fin r,
        b_bas (finCongr hdim (Fin.castAdd (2 * s) i)) = vecSigma ⟨Sum.inl i, 0⟩ := fun i ↦ by
      rw [hb_eq, ← hs_inl i]
      simp [vec]
    have hb_inr : ∀ (j : Fin s) (u : Fin 2),
        b_bas (finCongr hdim (realSuperRigidRotIdx j u)) = vecSigma ⟨Sum.inr j, u⟩ := fun j u ↦ by
      rw [hb_eq, ← hs_inr j u]
      simp [vec]
    cases kq with
    | inl iq =>
      have huq0 : uq = (0 : Fin 1) := Subsingleton.elim _ _
      subst huq0
      rw [hs_inl iq, hb_inl iq, hvec_real iq, ← hb_inl iq, map_smul, Finsupp.smul_apply,
        smul_eq_mul, b_bas.repr_self]
      cases kp with
      | inl ip =>
        have hup0 : up = (0 : Fin 1) := Subsingleton.elim _ _
        subst hup0
        rw [hs_inl ip]
        by_cases hi : ip = iq
        · subst hi; simp
        · simp [hi, realSuperRigidBlockMatrix_castAdd_ne sgn a b hi]
      | inr jp =>
        rw [hs_inr jp up]
        have hne : (Fin.castAdd (2 * s) iq : Fin (r + 2 * s)) ≠ realSuperRigidRotIdx jp up := by
          intro heq
          have hv1 := congrArg Fin.val heq
          simp only [Fin.val_castAdd, val_realSuperRigidRotIdx] at hv1
          omega
        simp [hne.symm, realSuperRigidBlockMatrix_rotIdx_castAdd]
    | inr jq =>
      have hrot_inl : ∀ (jq : Fin s) (uq : Fin 2) (c0 c1 : ℝ) (ip : Fin r),
          c0 * (if finCongr hdim (realSuperRigidRotIdx (r := r) jq 0) =
              finCongr hdim (realSuperRigidSigmaEquiv r s ⟨Sum.inl ip, (0 : Fin 1)⟩)
              then (1 : ℝ) else 0) +
            c1 * (if finCongr hdim (realSuperRigidRotIdx (r := r) jq 1) =
              finCongr hdim (realSuperRigidSigmaEquiv r s ⟨Sum.inl ip, (0 : Fin 1)⟩)
              then (1 : ℝ) else 0) =
          realSuperRigidBlockMatrix sgn a b
            (realSuperRigidSigmaEquiv r s ⟨Sum.inl ip, (0 : Fin 1)⟩)
            (realSuperRigidRotIdx jq uq) := by
        intro jq uq c0 c1 ip
        rw [hs_inl ip]
        have hne0 : (Fin.castAdd (2 * s) ip : Fin (r + 2 * s)) ≠ realSuperRigidRotIdx jq 0 := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        have hne1 : (Fin.castAdd (2 * s) ip : Fin (r + 2 * s)) ≠ realSuperRigidRotIdx jq 1 := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        simp [hne0.symm, hne1.symm]
      have hrot_inr : ∀ (jq : Fin s) (uq : Fin 2) (c0 c1 : ℝ) (jp : Fin s) (up_idx : Fin 2),
          (jp = jq →
            c0 * (if realSuperRigidRotIdx (r := r) jq 0 = realSuperRigidRotIdx jq up_idx
                then (1 : ℝ) else 0) +
              c1 * (if realSuperRigidRotIdx (r := r) jq 1 = realSuperRigidRotIdx jq up_idx
                then (1 : ℝ) else 0) =
              realTwoByTwoRotBlock (a jq) (b jq) up_idx uq) →
          c0 * (if finCongr hdim (realSuperRigidRotIdx (r := r) jq 0) =
              finCongr hdim (realSuperRigidSigmaEquiv r s ⟨Sum.inr jp, up_idx⟩)
              then (1 : ℝ) else 0) +
            c1 * (if finCongr hdim (realSuperRigidRotIdx (r := r) jq 1) =
              finCongr hdim (realSuperRigidSigmaEquiv r s ⟨Sum.inr jp, up_idx⟩)
              then (1 : ℝ) else 0) =
          realSuperRigidBlockMatrix sgn a b
            (realSuperRigidSigmaEquiv r s ⟨Sum.inr jp, up_idx⟩)
            (realSuperRigidRotIdx jq uq) := by
        intro jq uq c0 c1 jp up_idx hself
        rw [hs_inr jp up_idx]
        by_cases hj : jp = jq
        · subst hj
          simpa [(finCongr hdim).injective.eq_iff, realSuperRigidBlockMatrix_rotIdx_self] using
            hself rfl
        · have hne0 : realSuperRigidRotIdx (r := r) jp up_idx ≠ realSuperRigidRotIdx jq 0 := by
            intro heq; apply hj; have := congrArg Fin.val heq
            simp only [val_realSuperRigidRotIdx] at this; ext; omega
          have hne1 : realSuperRigidRotIdx (r := r) jp up_idx ≠ realSuperRigidRotIdx jq 1 := by
            intro heq; apply hj; have := congrArg Fin.val heq
            simp only [val_realSuperRigidRotIdx] at this; ext; omega
          simp [hne0.symm, hne1.symm, realSuperRigidBlockMatrix_rotIdx_ne sgn a b hj]
      have huq_cases : (uq : Fin 2) = (0 : Fin 2) ∨ (uq : Fin 2) = (1 : Fin 2) := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (uq : Fin 2).isLt with h | h
        · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h))
        · exact Or.inr (Fin.ext h)
      have hrot_ne : realSuperRigidRotIdx (r := r) jq 0 ≠ realSuperRigidRotIdx jq 1 := by
        intro heq
        have := congrArg Fin.val heq
        simp only [val_realSuperRigidRotIdx] at this
        omega
      rcases huq_cases with huq | huq
      · change uq = (0 : Fin 2) at huq
        subst huq
        rw [hs_inr jq 0, hb_inr jq 0, hvec_rot0 jq, ← hb_inr jq 0, ← hb_inr jq 1,
          map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, b_bas.repr_self, b_bas.repr_self,
          Finsupp.single_apply, Finsupp.single_apply]
        cases kp with
        | inl ip =>
          have hup0 : up = (0 : Fin 1) := Subsingleton.elim _ _
          subst hup0
          exact hrot_inl jq 0 (a jq) (-b jq) ip
        | inr jp =>
          refine hrot_inr jq 0 (a jq) (-b jq) jp up fun _ ↦ ?_
          have hup_cases : (up : Fin 2) = (0 : Fin 2) ∨ (up : Fin 2) = (1 : Fin 2) := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (up : Fin 2).isLt with h | h
            · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h))
            · exact Or.inr (Fin.ext h)
          rcases hup_cases with hup | hup <;> simp [hup, hrot_ne, hrot_ne.symm]
      · change uq = (1 : Fin 2) at huq
        subst huq
        rw [hs_inr jq 1, hb_inr jq 1, hvec_rot1 jq, ← hb_inr jq 0, ← hb_inr jq 1,
          map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, b_bas.repr_self, b_bas.repr_self,
          Finsupp.single_apply, Finsupp.single_apply]
        cases kp with
        | inl ip =>
          have hup0 : up = (0 : Fin 1) := Subsingleton.elim _ _
          subst hup0
          exact hrot_inl jq 1 (b jq) (a jq) ip
        | inr jp =>
          refine hrot_inr jq 1 (b jq) (a jq) jp up fun _ ↦ ?_
          have hup_cases : (up : Fin 2) = (0 : Fin 2) ∨ (up : Fin 2) = (1 : Fin 2) := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (up : Fin 2).isLt with h | h
            · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h))
            · exact Or.inr (Fin.ext h)
          rcases hup_cases with hup | hup <;> simp [hup, hrot_ne, hrot_ne.symm]
  refine ⟨P, hP_unit, ?_⟩
  rw [hQ_eq]
  dsimp only [P, Q]
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
    LinearMap.comp_id, hT_mat]

private lemma tfae_1_to_4_real_euclidean (d : ℕ)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hT : IsSuperRecurrent T) :
    ∃ (r s : ℕ) (hdim : r + 2 * s = d)
      (P : Matrix (Fin d) (Fin d) ℝ) (sgn : Fin r → ℝ) (a b : Fin s → ℝ) (R : ℝ),
      IsUnit P.det ∧ 0 < R ∧ (∀ i : Fin r, sgn i = R ∨ sgn i = -R) ∧
      (∀ j : Fin s, a j ^ 2 + b j ^ 2 = R ^ 2) ∧
      P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis T.toLinearMap * P =
        Matrix.reindex (finCongr hdim) (finCongr hdim)
          (realSuperRigidBlockMatrix sgn a b) := by
  have : FiniteDimensional ℂ (TauCeti.Complexification (EuclideanSpace ℝ (Fin d))) :=
    (TauCeti.Complexification.finiteDimensional_iff _).mpr inferInstance
  let f : Module.End ℂ (TauCeti.Complexification (EuclideanSpace ℝ (Fin d))) :=
    T.complexify.toLinearMap
  obtain ⟨⟨R, hR, hcircle⟩, hsemi⟩ := real_superRecurrent_spectral_and_complex_semisimple hT
  let E := (Module.End.finite_hasEigenvalue f).toFinset
  let E_real := E.filter (fun μ : ℂ ↦ μ.im = 0)
  let E_pos := E.filter (fun μ : ℂ ↦ 0 < μ.im)
  have hpart := complexify_eigen_partition_finrank T hsemi
  let eR : Fin E_real.card ≃ E_real := E_real.equivFin.symm
  let eC : Fin E_pos.card ≃ E_pos := E_pos.equivFin.symm
  let dimsR : Fin E_real.card → ℕ :=
    fun k ↦ Module.finrank ℝ (Module.End.eigenspace T.toLinearMap (eR k).1.re)
  let dimsC : Fin E_pos.card → ℕ :=
    fun k ↦ Module.finrank ℂ (f.eigenspace (eC k).1)
  let r : ℕ := ∑ k, dimsR k
  let s : ℕ := ∑ k, dimsC k
  have hdim : r + 2 * s = d := by
    have hr : r = ∑ μ ∈ E_real, Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.re) :=
      (Fintype.sum_equiv eR _ (fun μ : E_real ↦
        Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.1.re)) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort E_real
          (fun μ : ℂ ↦ Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.re)))
    have hs : s = ∑ μ ∈ E_pos, Module.finrank ℂ (f.eigenspace μ) :=
      (Fintype.sum_equiv eC _ (fun μ : E_pos ↦
        Module.finrank ℂ (f.eigenspace μ.1)) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort E_pos (fun μ : ℂ ↦ Module.finrank ℂ (f.eigenspace μ)))
    simpa only [hr, hs] using hpart
  let idxR : Fin r ≃ Σ k : Fin E_real.card, Fin (dimsR k) := finSigmaFinEquiv.symm
  let idxC : Fin s ≃ Σ k : Fin E_pos.card, Fin (dimsC k) := finSigmaFinEquiv.symm
  let sgn : Fin r → ℝ := fun i ↦ (eR (idxR i).1).1.re
  let a : Fin s → ℝ := fun j ↦ (eC (idxC j).1).1.re
  let b : Fin s → ℝ := fun j ↦ (eC (idxC j).1).1.im
  let vReal : Fin r → EuclideanSpace ℝ (Fin d) := fun i ↦
    (Module.finBasis ℝ (Module.End.eigenspace T.toLinearMap (eR (idxR i).1).1.re)
      (idxR i).2 : EuclideanSpace ℝ (Fin d))
  let zPos : Fin s → TauCeti.Complexification (EuclideanSpace ℝ (Fin d)) := fun j ↦
    (Module.finBasis ℂ (f.eigenspace (eC (idxC j).1).1) (idxC j).2 :
      TauCeti.Complexification (EuclideanSpace ℝ (Fin d)))
  let vecSigma : (Σ k : Fin r ⊕ Fin s, realSuperRigidBlockSize r s k) →
      EuclideanSpace ℝ (Fin d) :=
    fun ⟨k, p⟩ ↦ match k with
      | Sum.inl i => vReal i
      | Sum.inr j => if p = 0 then (zPos j).re else (zPos j).im
  have hE_real_spec : ∀ μ ∈ E_real, f.HasEigenvalue μ ∧ μ.im = 0 := fun μ hμ ↦ by
    have h1 := Finset.mem_filter.mp hμ
    exact ⟨(Set.Finite.mem_toFinset _).mp h1.1, h1.2⟩
  have hE_pos_spec : ∀ μ ∈ E_pos, f.HasEigenvalue μ ∧ 0 < μ.im := fun μ hμ ↦ by
    have h1 := Finset.mem_filter.mp hμ
    exact ⟨(Set.Finite.mem_toFinset _).mp h1.1, h1.2⟩
  have hvec_lin := real_block_basis_linearIndependent T E_real E_pos hE_real_spec hE_pos_spec
    eR eC dimsR dimsC (fun _ ↦ rfl) (fun _ ↦ rfl) vReal (fun _ ↦ rfl) zPos (fun _ ↦ rfl)
  have hv_real : ∀ i : Fin r, T (vecSigma ⟨Sum.inl i, 0⟩) = sgn i • vecSigma ⟨Sum.inl i, 0⟩ :=
    fun i ↦ by
      have hmem := (Module.finBasis ℝ
        (Module.End.eigenspace T.toLinearMap (eR (idxR i).1).1.re) (idxR i).2).2
      rw [Module.End.mem_eigenspace_iff] at hmem
      exact hmem
  have hv_rot : ∀ j : Fin s,
      T (zPos j).re = a j • (zPos j).re + (-b j) • (zPos j).im ∧
      T (zPos j).im = b j • (zPos j).re + a j • (zPos j).im := fun j ↦ by
    have hmem := (Module.finBasis ℂ (f.eigenspace (eC (idxC j).1).1) (idxC j).2).2
    rw [Module.End.mem_eigenspace_iff] at hmem
    have hTc : T.complexify (zPos j) = (eC (idxC j).1).1 • zPos j := hmem
    have hre := congrArg TauCeti.Complexification.re hTc
    have him := congrArg TauCeti.Complexification.im hTc
    rw [ContinuousLinearMap.complexify_apply_re, TauCeti.Complexification.smul_re] at hre
    rw [ContinuousLinearMap.complexify_apply_im, TauCeti.Complexification.smul_im] at him
    exact ⟨by simpa [a, b, sub_eq_add_neg, neg_smul] using hre,
      by simpa [a, b] using him⟩
  obtain ⟨P, hP_unit, hsim⟩ := real_block_basis_similarity hdim T sgn a b vecSigma hvec_lin
    hv_real (fun j ↦ (hv_rot j).1) (fun j ↦ (hv_rot j).2)
  refine ⟨r, s, hdim, P, sgn, a, b, R, hP_unit, hR, fun i ↦ ?_, fun j ↦ ?_, hsim⟩
  · have hspec := hE_real_spec _ (eR (idxR i).1).2
    have hnorm := hcircle _ hspec.1
    have hμ_eq : (eR (idxR i).1).1 = (sgn i : ℂ) := Complex.ext rfl hspec.2
    rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact abs_eq hR.le |>.mp hnorm
  · have hspec := hE_pos_spec _ (eC (idxC j).1).2
    have hnorm := hcircle _ hspec.1
    have hsq : ‖(eC (idxC j).1).1‖ ^ 2 = R ^ 2 := by rw [hnorm]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq
    exact hsq

/-- Four-way equivalence in Section 4 (`main.tex:759–793`): for $T \in \mathcal{B}(\mathbb{R}^d)$,
super-recurrence, super-rigidity, uniform super-rigidity, and similarity of its standard matrix $A$
to a real block-diagonal matrix `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix sgn a b`
with $R > 0$, $\mathrm{sgn}_i \in \{R, -R\}$, and $a_j^2 + b_j^2 = R^2$ are equivalent. -/
theorem tfae_superRecurrent_real_euclidean (d : ℕ)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    List.TFAE [
      IsSuperRecurrent T,
      IsSuperRigid T,
      IsUniformlySuperRigid T,
      ∃ (r s : ℕ) (hdim : r + 2 * s = d)
        (P : Matrix (Fin d) (Fin d) ℝ) (sgn : Fin r → ℝ) (a b : Fin s → ℝ) (R : ℝ),
        IsUnit P.det ∧ 0 < R ∧ (∀ i : Fin r, sgn i = R ∨ sgn i = -R) ∧
        (∀ j : Fin s, a j ^ 2 + b j ^ 2 = R ^ 2) ∧
        P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis T.toLinearMap * P =
          Matrix.reindex (finCongr hdim) (finCongr hdim)
            (realSuperRigidBlockMatrix sgn a b)
    ] := by
  tfae_have 3 → 2 := fun h ↦ h.isSuperRigid
  tfae_have 2 → 1 := fun h ↦ h.isSuperRecurrent
  tfae_have 4 → 3 := by
    rintro ⟨r, s, hdim, P, sgn, a, b, R, hP, hR, hsgn, hab, hsim⟩
    subst hdim
    have hsim' : P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (r + 2 * s)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (r + 2 * s)) ℝ).toBasis T.toLinearMap * P =
        realSuperRigidBlockMatrix sgn a b := by
      simpa using hsim
    exact similarity_toEuclideanLin_transfer hP hsim'
      (isUniformlySuperRigid_toEuclideanLin_realSuperRigidBlockMatrix hR hsgn hab)
  tfae_have 1 → 4 := fun hT ↦ tfae_1_to_4_real_euclidean d T hT
  tfae_finish

/-- Non-degenerate 3-dimensional witness for `tfae_superRecurrent_real_euclidean` (`r = 1`,
`s = 1`, `R = 2`): the mixed block-diagonal operator combining a $1 \times 1$ block $-2$ with the
$2 \times 2$ rotation-dilation block $\begin{pmatrix} 0 & 2 \\ -2 & 0 \end{pmatrix}$ is non-zero,
non-identity, invertible, uniformly super-rigid, super-rigid, and super-recurrent. -/
theorem exists_nontrivial_realSuperRigidBlockMatrix_tfae_witness :
    ∃ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      T ≠ 0 ∧ T ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      IsUniformlySuperRigid T ∧ IsSuperRigid T ∧ IsSuperRecurrent T ∧ IsUnit T := by
  let sgn : Fin 1 → ℝ := fun _ ↦ -2
  let a : Fin 1 → ℝ := fun _ ↦ 0
  let b : Fin 1 → ℝ := fun _ ↦ 2
  let M : Matrix (Fin (1 + 2 * 1)) (Fin (1 + 2 * 1)) ℝ := realSuperRigidBlockMatrix sgn a b
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    M.toEuclideanLin.toContinuousLinearMap
  have husr : IsUniformlySuperRigid T :=
    isUniformlySuperRigid_toEuclideanLin_realSuperRigidBlockMatrix (R := 2) two_pos
      (fun _ ↦ Or.inr rfl) (fun _ ↦ by norm_num [a, b])
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0)
  have hTe0_0 : (T e0).ofLp 0 = -2 := by
    have hm := realSuperRigidBlockMatrix_mulVec_castAdd sgn a b e0.ofLp 0
    simpa [T, M, e0, sgn] using hm
  have hne0 : T ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) (DFunLike.congr_fun h0 e0)
    rw [hTe0_0] at hz
    norm_num at hz
  have hne1 : T ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := fun h1 ↦ by
    have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) (DFunLike.congr_fun h1 e0)
    rw [hTe0_0] at hz
    simp [e0] at hz
    norm_num at hz
  exact ⟨T, hne0, hne1, husr, husr.isSuperRigid, husr.isSuperRigid.isSuperRecurrent,
    isUnit_of_isUniformlySuperRigid husr⟩

end RealFiniteDimensional

section SectionFourCounterexamples

/-- Counterexample for `main.tex:784`: omitting $R > 0$ allows $R = 0$, giving the
singular $1 \times 1$ zero matrix `realSuperRigidBlockMatrix (fun _ ↦ 0) Fin.elim0 Fin.elim0`,
which satisfies $\mathrm{sgn}_i \in \{R, -R\}$ and $a_j^2 + b_j^2 = R^2$ yet is not
super-recurrent. -/
theorem real_literal_block_form_without_pos_not_superRecurrent :
    let R : ℝ := 0
    let sgn : Fin 1 → ℝ := fun _ ↦ 0
    let a : Fin 0 → ℝ := Fin.elim0
    let b : Fin 0 → ℝ := Fin.elim0
    let M := realSuperRigidBlockMatrix sgn a b
    let T : EuclideanSpace ℝ (Fin (1 + 2 * 0)) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 2 * 0)) :=
      M.toEuclideanLin.toContinuousLinearMap
    (0 ≤ R) ∧ (∀ i : Fin 1, sgn i = R ∨ sgn i = -R) ∧
      (∀ j : Fin 0, a j ^ 2 + b j ^ 2 = R ^ 2) ∧
      (∃ P : Matrix (Fin (1 + 2 * 0)) (Fin (1 + 2 * 0)) ℝ, IsUnit P.det ∧
        P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (1 + 2 * 0)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (1 + 2 * 0)) ℝ).toBasis T.toLinearMap * P = M) ∧
      ¬ IsSuperRecurrent T := by
  refine ⟨le_rfl, fun _ ↦ Or.inl rfl, fun j ↦ j.elim0, ⟨1, by simp, ?_⟩, ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin, inv_one, Matrix.one_mul, Matrix.mul_one]
  · intro hsr
    have hunit := isUnit_of_isSuperRecurrent_finiteDimensional hsr
    let v : EuclideanSpace ℝ (Fin (1 + 2 * 0)) := WithLp.toLp 2 (fun _ ↦ 1)
    have hv0 : v ≠ 0 := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2 * 0)) ↦ x.ofLp 0) h
      simp [v] at this
    have hTv : (realSuperRigidBlockMatrix (fun _ : Fin 1 ↦ (0 : ℝ)) Fin.elim0
        Fin.elim0).toEuclideanLin.toContinuousLinearMap v = 0 := by
      ext i
      fin_cases i
      change Matrix.mulVec (realSuperRigidBlockMatrix (fun _ : Fin 1 ↦ (0 : ℝ)) Fin.elim0
        Fin.elim0) v.ofLp 0 = 0
      simpa using realSuperRigidBlockMatrix_mulVec_castAdd (fun _ : Fin 1 ↦ (0 : ℝ))
        Fin.elim0 Fin.elim0 v.ofLp 0
    obtain ⟨u, hu⟩ := hunit
    have hveq0 : v = 0 := by
      calc
        v = ((u.inv : _) * (u : _)) v := by simp
        _ = u.inv ((u : EuclideanSpace ℝ (Fin (1 + 2 * 0)) →L[ℝ] _) v) := rfl
        _ = u.inv 0 := by rw [hu, hTv]
        _ = 0 := map_zero _
    exact hv0 hveq0

/-- Counterexample for `main.tex:785–791`: omitting $a^2 + b^2 = R^2$ allows the invertible
block-diagonal operator $\mathrm{diag}(1, \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix})$ on
$\mathbb{R}^3$ (`R = 1 > 0`, `sgn 0 = 1`, `a 0 = 2`, `b 0 = 0`), which is not super-recurrent. -/
theorem real_literal_block_form_without_norm_eq_not_superRecurrent :
    let R : ℝ := 1
    let sgn : Fin 1 → ℝ := fun _ ↦ 1
    let a : Fin 1 → ℝ := fun _ ↦ 2
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let M := realSuperRigidBlockMatrix sgn a b
    let T : EuclideanSpace ℝ (Fin (1 + 2 * 1)) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 2 * 1)) :=
      M.toEuclideanLin.toContinuousLinearMap
    (0 < R) ∧ (∀ i : Fin 1, sgn i = R ∨ sgn i = -R) ∧
      (∃ P : Matrix (Fin (1 + 2 * 1)) (Fin (1 + 2 * 1)) ℝ, IsUnit P.det ∧
        P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (1 + 2 * 1)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (1 + 2 * 1)) ℝ).toBasis T.toLinearMap * P = M) ∧
      IsUnit T ∧ ¬ IsSuperRecurrent T := by
  let R : ℝ := 1
  let sgn : Fin 1 → ℝ := fun _ ↦ 1
  let a : Fin 1 → ℝ := fun _ ↦ 2
  let b : Fin 1 → ℝ := fun _ ↦ 0
  let M := realSuperRigidBlockMatrix sgn a b
  let T : EuclideanSpace ℝ (Fin (1 + 2 * 1)) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 2 * 1)) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hT_inv : IsUnit T := by
    let M_inv := realSuperRigidBlockMatrix (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ))
    let S : EuclideanSpace ℝ (Fin (1 + 2 * 1)) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 2 * 1)) :=
      M_inv.toEuclideanLin.toContinuousLinearMap
    have hTS : T * S = 1 := by
      ext x i
      have hmul : M * M_inv = 1 := by
        dsimp only [M, M_inv]
        rw [realSuperRigidBlockMatrix_mul]
        simp [sgn, a, b]
      change (M.toEuclideanLin.comp M_inv.toEuclideanLin) x i = x i
      have hcomp : (M * M_inv).toEuclideanLin = LinearMap.id := by
        rw [hmul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
      have hcomp2 : M.toEuclideanLin.comp M_inv.toEuclideanLin = (M * M_inv).toEuclideanLin := by
        let std := (EuclideanSpace.basisFun (Fin (1 + 2 * 1)) ℝ).toBasis
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul std std std]
      rw [hcomp2, hcomp, LinearMap.id_apply]
    have hST : S * T = 1 := by
      ext x i
      have hmul : M_inv * M = 1 := by
        dsimp only [M, M_inv]
        rw [realSuperRigidBlockMatrix_mul]
        simp [sgn, a, b]
      change (M_inv.toEuclideanLin.comp M.toEuclideanLin) x i = x i
      have hcomp : (M_inv * M).toEuclideanLin = LinearMap.id := by
        rw [hmul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
      have hcomp2 : M_inv.toEuclideanLin.comp M.toEuclideanLin = (M_inv * M).toEuclideanLin := by
        let std := (EuclideanSpace.basisFun (Fin (1 + 2 * 1)) ℝ).toBasis
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul std std std]
      rw [hcomp2, hcomp, LinearMap.id_apply]
    exact ⟨⟨T, S, hTS, hST⟩, rfl⟩
  refine ⟨one_pos, fun _ ↦ Or.inl rfl, ⟨1, by simp, ?_⟩, hT_inv, ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin, inv_one, Matrix.one_mul, Matrix.mul_one]
  · intro hsr
    obtain ⟨⟨R', _, hcircle⟩, _⟩ := real_superRecurrent_spectral_and_complex_semisimple hsr
    let e0 : EuclideanSpace ℝ (Fin (1 + 2 * 1)) :=
      WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℝ) else 0)
    let e1 : EuclideanSpace ℝ (Fin (1 + 2 * 1)) :=
      WithLp.toLp 2 (fun i ↦ if i = 1 then (1 : ℝ) else 0)
    have he0_ne : e0 ≠ 0 := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2 * 1)) ↦ x.ofLp 0) h
      simp [e0] at this
    have he1_ne : e1 ≠ 0 := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2 * 1)) ↦ x.ofLp 1) h
      simp [e1] at this
    have hTe0 : T e0 = (1 : ℝ) • e0 := by
      ext i
      fin_cases i
      · have hm := realSuperRigidBlockMatrix_mulVec_castAdd sgn a b e0.ofLp 0
        simpa [T, M, e0, sgn] using hm
      · have hm := realSuperRigidBlockMatrix_mulVec_rotIdx_zero sgn a b e0.ofLp 0
        have hr0 : realSuperRigidRotIdx (r := 1) (s := 1) 0 0 = (1 : Fin 3) := rfl
        have hr1 : realSuperRigidRotIdx (r := 1) (s := 1) 0 1 = (2 : Fin 3) := rfl
        simpa [T, M, e0, a, b, hr0, hr1] using hm
      · have hm := realSuperRigidBlockMatrix_mulVec_rotIdx_one sgn a b e0.ofLp 0
        have hr0 : realSuperRigidRotIdx (r := 1) (s := 1) 0 0 = (1 : Fin 3) := rfl
        have hr1 : realSuperRigidRotIdx (r := 1) (s := 1) 0 1 = (2 : Fin 3) := rfl
        simpa [T, M, e0, a, b, hr0, hr1] using hm
    have hTe1 : T e1 = (2 : ℝ) • e1 := by
      ext i
      fin_cases i
      · have hm := realSuperRigidBlockMatrix_mulVec_castAdd sgn a b e1.ofLp 0
        simpa [T, M, e1, sgn] using hm
      · have hm := realSuperRigidBlockMatrix_mulVec_rotIdx_zero sgn a b e1.ofLp 0
        have hr0 : realSuperRigidRotIdx (r := 1) (s := 1) 0 0 = (1 : Fin 3) := rfl
        have hr1 : realSuperRigidRotIdx (r := 1) (s := 1) 0 1 = (2 : Fin 3) := rfl
        simpa [T, M, e1, a, b, hr0, hr1] using hm
      · have hm := realSuperRigidBlockMatrix_mulVec_rotIdx_one sgn a b e1.ofLp 0
        have hr0 : realSuperRigidRotIdx (r := 1) (s := 1) 0 0 = (1 : Fin 3) := rfl
        have hr1 : realSuperRigidRotIdx (r := 1) (s := 1) 0 1 = (2 : Fin 3) := rfl
        simpa [T, M, e1, a, b, hr0, hr1] using hm
    have heig1 : Module.End.HasEigenvalue T.complexify.toLinearMap (1 : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, fun hz ↦ he0_ne (by
        have hre := congrArg TauCeti.Complexification.re hz
        rw [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.zero_re] at hre
        exact hre)⟩
      rw [Module.End.mem_eigenspace_iff]
      change T.complexify (TauCeti.Complexification.ofReal e0) =
        (1 : ℂ) • TauCeti.Complexification.ofReal e0
      rw [ContinuousLinearMap.complexify_ofReal, hTe0, one_smul, one_smul]
    have heig2 : Module.End.HasEigenvalue T.complexify.toLinearMap (2 : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, fun hz ↦ he1_ne (by
        have hre := congrArg TauCeti.Complexification.re hz
        rw [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.zero_re] at hre
        exact hre)⟩
      rw [Module.End.mem_eigenspace_iff]
      change T.complexify (TauCeti.Complexification.ofReal e1) =
        (2 : ℂ) • TauCeti.Complexification.ofReal e1
      rw [ContinuousLinearMap.complexify_ofReal, hTe1]
      change TauCeti.Complexification.ofReal ((2 : ℝ) • e1) =
        ((2 : ℝ) : ℂ) • TauCeti.Complexification.ofReal e1
      exact (ofReal_complex_ofReal_smul (2 : ℝ) e1).symm
    have h1 : ‖(1 : ℂ)‖ = R' := hcircle 1 heig1
    have h2 : ‖(2 : ℂ)‖ = R' := hcircle 2 heig2
    norm_num at h1 h2
    linarith

end SectionFourCounterexamples

end Papers.arxiv_2108_01424
