module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Korotyaev, Natalia Saburova, "On
   continuous spectrum of magnetic Schr\"odinger operators on periodic discrete graphs",
   arXiv:2101.05571, https://arxiv.org/abs/2101.05571. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05571.TraceFormulas

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Compactness.Compact

/-!
# Main Spectral Theorems on Magnetic Schrödinger Operators

This module formalizes the main spectral theorems of Korotyaev and Saburova (see
`Papers.arxiv_2101_05571.Examples` for Examples `Ex1` and `Ex2`):

## Main declarations

* `Papers.arxiv_2101_05571.PeriodicGraph.first_band_nondegenerate_zero_magnetic` and
  `Papers.arxiv_2101_05571.PeriodicGraph.acSpectrum_zero_magnetic_nonempty`: unconditional
  proof of `[KS19]`, Theorem 2.1(ii): for $\alpha = 0$ and any periodic electric potential $Q$ on
  a periodic graph of rank $d \ge 1$, the first band function $\lambda_{0, 1}(k)$ is non-constant
  on $\mathbb{T}^d$, so $\sigma_{\mathrm{ac}}(H_0) \ne \emptyset$.
* `Papers.arxiv_2101_05571.PeriodicGraph.theorem_Tfmp_Icc` and
  `Papers.arxiv_2101_05571.PeriodicGraph.theorem_Tfmp`: Theorem `Tfmp` (`\lb{Tfmp}`): for any
  periodic magnetic potential $\alpha$, electric potential $Q$, and bounded interval
  $[a, b] \subset \mathbb{R}$ (in particular $[0, 1]$), the set of coupling constants
  $t \in [a, b]$ for which $\sigma_{\mathrm{ac}}(H_{t\alpha}) = \emptyset$ is finite.

## Source correspondence

* `main.tex`, Subsection 1.3 (`\lb{Tfmp}`), Subsection 2.1
  (`[KS19]`, Theorem 2.1(ii)), and Subsection 2.6 (`Proof of Theorem \ref{Tfmp}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_05571

open scoped Papers.arxiv_2101_05571

universe u v

/-! ### Section 1: Non-degeneracy of the first band for zero magnetic potential -/

section ZeroMagnetic

private lemma torusChar_apply_zero {d : ℕ} (m : Fin d → ℤ) : torusChar m 0 = 1 := by
  simp [torusChar_def]

private noncomputable def minEigenvalue {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev

private lemma minEigenvalue_le_eigenvalues {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (i : V) :
    minEigenvalue hA ≤ hA.eigenvalues i :=
  hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.isLt ((Fintype.equivOfCardEq _).symm i)))

private lemma eigenvectorBasis_expansion {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (f : V → ℂ) :
    f = ∑ i : V, inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 f) • ⇑(hA.eigenvectorBasis i) := by
  ext v; simpa [OrthonormalBasis.repr_apply_apply] using
    congrArg (fun y : EuclideanSpace ℂ V => y.ofLp v)
      (hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 f)).symm

private lemma quadForm_hermitian_expansion {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (f : V → ℂ) :
    RCLike.re (dotProduct (star f) (A.mulVec f)) =
      ∑ i : V, hA.eigenvalues i * ‖inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 f)‖ ^ 2 := by
  let c : V → ℂ := fun i => inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 f)
  have hf : f = ∑ i : V, c i • ⇑(hA.eigenvectorBasis i) := eigenvectorBasis_expansion hA f
  have hAf : A.mulVec f = ∑ i : V, (c i * (hA.eigenvalues i : ℂ)) • ⇑(hA.eigenvectorBasis i) := by
    rw [hf, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis]; ext v; simp [mul_assoc]
  have hortho : ∀ i j : V,
      dotProduct (star ⇑(hA.eigenvectorBasis i)) ⇑(hA.eigenvectorBasis j) =
        if i = j then (1 : ℂ) else 0 := by
    intro i j; rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    by_cases hij : i = j
    · subst hij; simp [hA.eigenvectorBasis.orthonormal.1 i]
    · simp [hij, hA.eigenvectorBasis.orthonormal.2 hij]
  have hdot : dotProduct (star f) (A.mulVec f) =
      ∑ i : V, (hA.eigenvalues i : ℂ) * (star (c i) * c i) := by
    rw [hAf, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf, star_sum, sum_dotProduct]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hortho,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [hdot, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hstar : star (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hstar]; norm_cast

private lemma norm_sq_sum_eq_sum_eigenCoeff {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (f : V → ℂ) :
    ∑ v : V, ‖f v‖ ^ 2 = ∑ i : V, ‖inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 f)‖ ^ 2 := by
  let x : EuclideanSpace ℂ V := WithLp.toLp 2 f
  have h2 : ‖hA.eigenvectorBasis.repr x‖ ^ 2 =
      ∑ i : V, ‖inner ℂ (hA.eigenvectorBasis i) x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [OrthonormalBasis.repr_apply_apply]
  simpa [x, EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map] using h2

private lemma rayleigh_ge_minEigenvalue {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (f : V → ℂ) :
    minEigenvalue hA * ∑ v : V, ‖f v‖ ^ 2 ≤ RCLike.re (dotProduct (star f) (A.mulVec f)) := by
  rw [quadForm_hermitian_expansion hA f, norm_sq_sum_eq_sum_eigenCoeff hA f, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hA i) (sq_nonneg _)

private lemma rayleigh_eq_imp_eigenvector {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (f : V → ℂ)
    (heq : RCLike.re (dotProduct (star f) (A.mulVec f)) = minEigenvalue hA * ∑ v : V, ‖f v‖ ^ 2) :
    A.mulVec f = (minEigenvalue hA : ℂ) • f := by
  let c : V → ℂ := fun i => inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 f)
  have hsum : ∑ i : V, (hA.eigenvalues i - minEigenvalue hA) * ‖c i‖ ^ 2 = 0 := by
    rw [quadForm_hermitian_expansion hA f, norm_sq_sum_eq_sum_eigenCoeff hA f, Finset.mul_sum,
      ← sub_eq_zero] at heq
    convert heq using 1; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i : V, (hA.eigenvalues i - minEigenvalue hA) * ‖c i‖ ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (minEigenvalue_le_eigenvalues hA j)) (sq_nonneg _)).mp
      hsum i (Finset.mem_univ i)
  rw [eigenvectorBasis_expansion hA f, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis]
  rcases mul_eq_zero.mp (hterm i) with hlam | hc0
  · rw [sub_eq_zero.mp hlam]; ext v; dsimp; ring
  · simp [c, norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)]

private lemma exists_minEigenvalue_eigenvector {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    ∃ g : V → ℂ, (∑ v : V, ‖g v‖ ^ 2 = 1) ∧ A.mulVec g = (minEigenvalue hA : ℂ) • g := by
  let i₀ : V := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
    (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev
  refine ⟨⇑(hA.eigenvectorBasis i₀), ?_, ?_⟩
  · have h1 : ‖hA.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rwa [EuclideanSpace.norm_sq_eq] at h1
  · have heig : hA.eigenvalues i₀ = minEigenvalue hA := by
      simp [Matrix.IsHermitian.eigenvalues, minEigenvalue, i₀]
    simpa [heig] using hA.mulVec_eigenvectorBasis i₀

namespace PeriodicGraph

variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

private lemma quotEdge_sum_split {β : Type*} [AddCommMonoid β] (g : G.QuotE → β) :
    ∑ u : G.QuotV, ∑ w : G.QuotV,
      ∑ e : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}, g e.1 = ∑ e : G.QuotE, g e := by
  let σEquiv :
      (Σ u : G.QuotV, Σ w : G.QuotV, {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}) ≃
        G.QuotE :=
    { toFun := fun x => x.2.2.1, invFun := fun e => ⟨G.quotSrc e, G.quotTgt e, ⟨e, rfl, rfl⟩⟩,
      left_inv := fun ⟨_, _, ⟨_, h1, h2⟩⟩ => by subst h1; subst h2; rfl, right_inv := fun _ => rfl }
  have h1 : (∑ u : G.QuotV, ∑ p : (Σ w : G.QuotV,
      {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}), g p.2.1) =
      ∑ u : G.QuotV, ∑ w : G.QuotV,
        ∑ e : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}, g e.1 :=
    Finset.sum_congr rfl fun _ _ => Fintype.sum_sigma _
  have h2 : (∑ x : (Σ u : G.QuotV, Σ w : G.QuotV,
      {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}), g x.2.2.1) =
      ∑ u : G.QuotV, ∑ p : (Σ w : G.QuotV,
        {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}), g p.2.1 :=
    Fintype.sum_sigma _
  rw [← h1, ← h2]
  exact Fintype.sum_equiv σEquiv (fun x => g x.2.2.1) g fun _ => rfl

private lemma quadForm_zero_mag_eq (Q : ElectricPotential G) (k : Torus d) (f : G.QuotV → ℂ) :
    RCLike.re (dotProduct (star f) ((G.fiberMatrix 0 Q k).mulVec f)) =
      ∑ v : G.QuotV, Q.quotVal v * ‖f v‖ ^ 2 + (1 / 2 : ℝ) * ∑ e : G.QuotE,
        ‖f (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e)‖ ^ 2 := by
  have hstar_norm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hquad : dotProduct (star f) ((G.fiberMatrix 0 Q k).mulVec f) =
      (∑ u : G.QuotV, (G.diagPotential Q u : ℂ) * (star (f u) * f u)) - ∑ e : G.QuotE,
        star (f (G.quotSrc e)) * (torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, G.fiberMatrix_apply,
      MagneticPotential.zero_quotVal, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      sub_mul, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun u _ => by ring) ?_
    have hswap : (∑ u : G.QuotV, ∑ w : G.QuotV,
        ∑ e : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w},
          star (f u) * (torusChar (-G.quotEdgeIndex e.1) k * f w)) =
        ∑ u : G.QuotV, ∑ w : G.QuotV,
          ∑ e : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w},
            star (f (G.quotSrc e.1)) * (torusChar (-G.quotEdgeIndex e.1) k * f (G.quotTgt e.1)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun e _ => by rw [e.2.1, e.2.2]
    rw [hswap]
    exact G.quotEdge_sum_split fun e =>
      star (f (G.quotSrc e)) * (torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e))
  have hdeg : (∑ u : G.QuotV, (G.quotDegree u : ℂ) * (star (f u) * f u)) =
      ∑ e : G.QuotE, star (f (G.quotSrc e)) * f (G.quotSrc e) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun e : G.QuotE => G.quotSrc e)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [G.quotDegree_def]
    have hc : (∑ i ∈ Finset.univ.filter (fun e : G.QuotE => G.quotSrc e = u),
        star (f (G.quotSrc i)) * f (G.quotSrc i)) =
        ∑ _i ∈ Finset.univ.filter (fun e : G.QuotE => G.quotSrc e = u), star (f u) * f u :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hc, Finset.sum_const, Fintype.card_subtype, nsmul_eq_mul]
  let hrev_equiv : G.QuotE ≃ G.QuotE :=
    ⟨G.quotRev, G.quotRev, G.quotRev_quotRev, G.quotRev_quotRev⟩
  have hsrc_tgt :
      (∑ e : G.QuotE, ‖f (G.quotTgt e)‖ ^ 2) = ∑ e : G.QuotE, ‖f (G.quotSrc e)‖ ^ 2 := by
    refine Fintype.sum_equiv hrev_equiv _ _ fun e => ?_
    have hst : G.quotSrc (G.quotRev e) = G.quotTgt e := by
      induction e using Quotient.inductionOn with | h _ => rfl
    dsimp [hrev_equiv]; rw [hst]
  have hedge_sq :
      (∑ e : G.QuotE,
        ‖f (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e)‖ ^ 2) =
      2 * (∑ e : G.QuotE, ‖f (G.quotSrc e)‖ ^ 2) - 2 * RCLike.re (∑ e : G.QuotE,
        star (f (G.quotSrc e)) * (torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e))) := by
    have hterm : ∀ e : G.QuotE,
        ‖f (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e)‖ ^ 2 =
          ‖f (G.quotSrc e)‖ ^ 2 + ‖f (G.quotTgt e)‖ ^ 2 - 2 * RCLike.re (star (f (G.quotSrc e)) *
            (torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e))) := by
      intro e
      set b := torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e)
      have hb : ‖b‖ = ‖f (G.quotTgt e)‖ := by simp [b, norm_torusChar]
      rw [← hb, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        RCLike.re_to_complex]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, map_sum]
    rw [hsrc_tgt]; ring
  rw [hquad, map_sub, map_sum, hedge_sq]
  have hdiag : (∑ u : G.QuotV, RCLike.re ((G.diagPotential Q u : ℂ) * (star (f u) * f u))) =
      (∑ e : G.QuotE, ‖f (G.quotSrc e)‖ ^ 2) + ∑ v : G.QuotV, Q.quotVal v * ‖f v‖ ^ 2 := by
    have hre : ∀ u : G.QuotV,
        RCLike.re ((G.diagPotential Q u : ℂ) * (star (f u) * f u)) =
          RCLike.re ((G.quotDegree u : ℂ) * (star (f u) * f u)) + Q.quotVal u * ‖f u‖ ^ 2 := by
      intro u; rw [G.diagPotential_def, Complex.ofReal_add, Complex.ofReal_natCast, hstar_norm]
      simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]; ring
    simp_rw [hre, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [← map_sum, hdeg, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [hstar_norm]; exact Complex.ofReal_re _
  rw [hdiag]; ring

private lemma quadForm_zero_mag_abs_le (Q : ElectricPotential G) (k : Torus d) (f : G.QuotV → ℂ) :
    RCLike.re (dotProduct (star fun v => (‖f v‖ : ℂ))
        ((G.fiberMatrix 0 Q 0).mulVec fun v => (‖f v‖ : ℂ))) ≤
      RCLike.re (dotProduct (star f) ((G.fiberMatrix 0 Q k).mulVec f)) := by
  rw [G.quadForm_zero_mag_eq Q 0, G.quadForm_zero_mag_eq Q k]
  refine add_le_add (Finset.sum_le_sum fun v _ => by simp)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by norm_num))
  simp only [torusChar_apply_zero, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hnorm : ‖torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e)‖ = ‖f (G.quotTgt e)‖ := by
    simp [norm_torusChar]
  have h1 : |‖f (G.quotSrc e)‖ - ‖f (G.quotTgt e)‖| ≤
      ‖f (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) k * f (G.quotTgt e)‖ := by
    rw [← hnorm]; exact abs_norm_sub_norm_le _ _
  nlinarith [sq_abs (‖f (G.quotSrc e)‖ - ‖f (G.quotTgt e)‖),
    abs_nonneg (‖f (G.quotSrc e)‖ - ‖f (G.quotTgt e)‖)]

private lemma groundState_zero_pos (Q : ElectricPotential G) (φ : G.QuotV → ℝ)
    (hnonneg : ∀ v, 0 ≤ φ v) (hne : φ ≠ 0)
    (heig : (G.fiberMatrix 0 Q 0).mulVec (fun v => (φ v : ℂ)) =
      (G.bandFun 0 Q ⟨0, Fintype.card_pos⟩ 0 : ℂ) • (fun v => (φ v : ℂ))) :
    ∀ v, 0 < φ v := by
  have hstep : ∀ u (e : G.QuotE), G.quotSrc e = u → φ u = 0 → φ (G.quotTgt e) = 0 := by
    intro u e hsrc hu0
    have hrow := congrArg (fun g : G.QuotV → ℂ => (g u).re) heig
    simp only [Matrix.mulVec, dotProduct, G.fiberMatrix_apply, MagneticPotential.zero_quotVal,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, torusChar_apply_zero, one_mul, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      hu0, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.zero_re] at hrow
    let eEquiv :
        (Σ w : G.QuotV, {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}) ≃
          {e' : G.QuotE // G.quotSrc e' = u} :=
      { toFun := fun x => ⟨x.2.1, x.2.2.1⟩,
        invFun := fun e' => ⟨G.quotTgt e'.1, ⟨e'.1, e'.2, rfl⟩⟩,
        left_inv := fun ⟨_, ⟨_, _, h2⟩⟩ => by subst h2; rfl, right_inv := fun _ => rfl }
    have hsum0 : ∑ e' : {e' : G.QuotE // G.quotSrc e' = u}, φ (G.quotTgt e'.1) = 0 := by
      rw [← Fintype.sum_equiv eEquiv (fun x => φ (G.quotTgt x.2.1))
        (fun e' => φ (G.quotTgt e'.1)) (fun _ => rfl), Fintype.sum_sigma]
      have hconst : (∑ w : G.QuotV,
          ∑ x : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}, φ (G.quotTgt x.1)) =
          ∑ w : G.QuotV, ∑ _x : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}, φ w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun x _ => congrArg φ x.2.2
      rw [hconst]; exact neg_eq_zero.mp (by simpa using hrow)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => hnonneg _).mp hsum0 ⟨e, hsrc⟩
      (Finset.mem_univ _)
  have hwalk : ∀ u w (es : List G.QuotE), G.IsQuotWalk u w es → φ u = 0 → φ w = 0 := by
    intro u w es hw hu0
    induction es generalizing u with
    | nil => rw [G.isQuotWalk_nil] at hw; rwa [← hw]
    | cons e es ih => rw [G.isQuotWalk_cons] at hw; exact ih (G.quotTgt e) hw.2 (hstep u e hw.1 hu0)
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hne
  intro u
  rcases (hnonneg u).lt_or_eq with hpos | hu0
  · exact hpos
  · obtain ⟨es, hes⟩ := G.quotConnected u w₀
    exact absurd (hwalk u w₀ es hes hu0.symm) hw₀

private lemma complex_eq_norm_sub_imp_unit_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : |‖a‖ - ‖b‖| = ‖a - b‖) : a / (‖a‖ : ℂ) = b / (‖b‖ : ℂ) := by
  have hsq : (‖a‖ - ‖b‖) ^ 2 = ‖a - b‖ ^ 2 := by rw [← sq_abs, heq]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub] at hsq
  have hre : (a * starRingEnd ℂ b).re = ‖a‖ * ‖b‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq; linarith
  have him : (a * starRingEnd ℂ b).im = 0 := by
    have hns : Complex.normSq (a * starRingEnd ℂ b) = (‖a‖ * ‖b‖) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj]
    rw [Complex.normSq_apply, hre] at hns; nlinarith
  have hprod : a * starRingEnd ℂ b = ((‖a‖ * ‖b‖ : ℝ) : ℂ) :=
    Complex.ext (by simpa using hre) (by simpa using him)
  have hb_mul : b * starRingEnd ℂ b = ((‖b‖ * ‖b‖ : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))]
  apply mul_right_cancel₀ (star_ne_zero.mpr hb)
  calc
    a * (‖b‖ : ℂ) * starRingEnd ℂ b = (a * starRingEnd ℂ b) * (‖b‖ : ℂ) := by ring
    _ = (‖a‖ : ℂ) * (b * starRingEnd ℂ b) := by rw [hprod, hb_mul]; push_cast; ring
    _ = b * (‖a‖ : ℂ) * starRingEnd ℂ b := by ring

/-- Unconditional proof of `[KS19]`, Theorem 2.1(ii): for zero magnetic potential $\alpha = 0$ and
any periodic electric potential $Q$ on a periodic graph of rank $d \ge 1$, the first band
function $\lambda_{0, 1}(k)$ is not constant on $\mathbb{T}^d$. -/
theorem first_band_nondegenerate_zero_magnetic (hd : 1 ≤ d) (Q : ElectricPotential G) :
    ¬ G.IsFlatBand 0 Q ⟨0, Fintype.card_pos⟩ := by
  intro hflat
  let j₀ : Fin (Fintype.card G.QuotV) := ⟨0, Fintype.card_pos⟩
  have hband_def : ∀ k, G.bandFun 0 Q j₀ k = minEigenvalue (G.isHermitian_fiberMatrix 0 Q k) :=
    fun k => by rw [G.bandFun_def, minEigenvalue]
  obtain ⟨w₀, c, hc_walk, hc_idx⟩ := G.exists_quotCycle_index_ne_zero hd
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hc_idx
  let k : Torus d := fun s =>
    if s = s₀ then ((Real.pi / (G.quotWalkIndex c s₀ : ℝ) : ℝ) : AddCircle (2 * Real.pi)) else 0
  have hband_eq : G.bandFun 0 Q j₀ k = G.bandFun 0 Q j₀ 0 :=
    (G.isFlatBand_iff 0 Q j₀).mp hflat k 0
  obtain ⟨g, hg_norm, hg_eig⟩ := exists_minEigenvalue_eigenvector (G.isHermitian_fiberMatrix 0 Q k)
  let absG : G.QuotV → ℂ := fun v => (‖g v‖ : ℂ)
  have habs_norm : ∑ v : G.QuotV, ‖absG v‖ ^ 2 = 1 := by simpa [absG] using hg_norm
  have hq_k : RCLike.re (dotProduct (star g) ((G.fiberMatrix 0 Q k).mulVec g)) =
      G.bandFun 0 Q j₀ k := by
    rw [hg_eig, dotProduct_smul, smul_eq_mul, hband_def]
    have hdot1 : dotProduct (star g) g = (1 : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm (starRingEnd ℂ (g _)),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]; exact_mod_cast hg_norm
    rw [hdot1, mul_one, RCLike.re_to_complex, Complex.ofReal_re]
  have hq_0_ge : G.bandFun 0 Q j₀ 0 ≤
      RCLike.re (dotProduct (star absG) ((G.fiberMatrix 0 Q 0).mulVec absG)) := by
    rw [hband_def, ← mul_one (minEigenvalue _), ← habs_norm]
    exact rayleigh_ge_minEigenvalue (G.isHermitian_fiberMatrix 0 Q 0) absG
  have hq_0_le := G.quadForm_zero_mag_abs_le Q k g
  have hq_0_eq : RCLike.re (dotProduct (star absG) ((G.fiberMatrix 0 Q 0).mulVec absG)) =
      minEigenvalue (G.isHermitian_fiberMatrix 0 Q 0) * ∑ v : G.QuotV, ‖absG v‖ ^ 2 := by
    rw [habs_norm, mul_one, ← hband_def]; linarith
  have habs_eig : (G.fiberMatrix 0 Q 0).mulVec absG = (G.bandFun 0 Q j₀ 0 : ℂ) • absG := by
    rw [hband_def]; exact rayleigh_eq_imp_eigenvector (G.isHermitian_fiberMatrix 0 Q 0) absG hq_0_eq
  have hg_pos : ∀ v : G.QuotV, 0 < ‖g v‖ :=
    G.groundState_zero_pos Q (fun v => ‖g v‖) (fun _ => norm_nonneg _)
      (fun h0 => by
        have hsum0 : ∑ v : G.QuotV, ‖g v‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun v _ => by simp [congrFun h0 v]
        linarith) habs_eig
  have hg_ne : ∀ v : G.QuotV, g v ≠ 0 := fun v => norm_ne_zero_iff.mp (hg_pos v).ne'
  have hquad_eq : RCLike.re (dotProduct (star absG) ((G.fiberMatrix 0 Q 0).mulVec absG)) =
      RCLike.re (dotProduct (star g) ((G.fiberMatrix 0 Q k).mulVec g)) := by linarith
  rw [G.quadForm_zero_mag_eq Q 0, G.quadForm_zero_mag_eq Q k] at hquad_eq
  have hnorm_edge : ∀ e : G.QuotE,
      ‖torusChar (-G.quotEdgeIndex e) k * g (G.quotTgt e)‖ = ‖g (G.quotTgt e)‖ := fun e => by
    simp [norm_torusChar]
  have hedge_pt : ∀ e : G.QuotE,
      ‖g (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) k * g (G.quotTgt e)‖ ^ 2 =
        ‖absG (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) 0 * absG (G.quotTgt e)‖ ^ 2 := by
    have hpot : (∑ v : G.QuotV, Q.quotVal v * ‖absG v‖ ^ 2) =
        ∑ v : G.QuotV, Q.quotVal v * ‖g v‖ ^ 2 := Finset.sum_congr rfl fun v _ => by simp [absG]
    have hdiff0 : ∑ e : G.QuotE,
        (‖g (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) k * g (G.quotTgt e)‖ ^ 2 -
          ‖absG (G.quotSrc e) -
            torusChar (-G.quotEdgeIndex e) 0 * absG (G.quotTgt e)‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]; linarith
    refine fun e => sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun e' _ => sub_nonneg.mpr
      ?_).mp hdiff0 e (Finset.mem_univ e))
    simp only [absG, torusChar_apply_zero, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : |‖g (G.quotSrc e')‖ - ‖g (G.quotTgt e')‖| ≤
        ‖g (G.quotSrc e') - torusChar (-G.quotEdgeIndex e') k * g (G.quotTgt e')‖ := by
      rw [← hnorm_edge e']; exact abs_norm_sub_norm_le _ _
    nlinarith [sq_abs (‖g (G.quotSrc e')‖ - ‖g (G.quotTgt e')‖),
      abs_nonneg (‖g (G.quotSrc e')‖ - ‖g (G.quotTgt e')‖)]
  let uPhase : G.QuotV → ℂ := fun v => g v / (‖g v‖ : ℂ)
  have hedge_phase : ∀ e : G.QuotE,
      uPhase (G.quotSrc e) = torusChar (-G.quotEdgeIndex e) k * uPhase (G.quotTgt e) := by
    intro e
    have hpe' : |‖g (G.quotSrc e)‖ - ‖torusChar (-G.quotEdgeIndex e) k * g (G.quotTgt e)‖| =
        ‖g (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) k * g (G.quotTgt e)‖ := by
      rw [hnorm_edge]
      have hsq : |‖g (G.quotSrc e)‖ - ‖g (G.quotTgt e)‖| ^ 2 =
          ‖g (G.quotSrc e) - torusChar (-G.quotEdgeIndex e) k * g (G.quotTgt e)‖ ^ 2 := by
        rw [sq_abs]
        simpa [absG, torusChar_apply_zero, ← Complex.ofReal_sub] using (hedge_pt e).symm
      exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    have hb_ne : torusChar (-G.quotEdgeIndex e) k * g (G.quotTgt e) ≠ 0 :=
      mul_ne_zero (by rw [← norm_ne_zero_iff, norm_torusChar]; exact one_ne_zero) (hg_ne _)
    have hunit := complex_eq_norm_sub_imp_unit_eq (hg_ne (G.quotSrc e)) hb_ne hpe'
    have hnorm_c : (‖torusChar (-G.quotEdgeIndex e) k * g (G.quotTgt e)‖ : ℂ) =
        (‖g (G.quotTgt e)‖ : ℂ) := by exact_mod_cast hnorm_edge e
    rw [hnorm_c] at hunit; simpa [uPhase, mul_div_assoc] using hunit
  have hwalk_phase : ∀ u w (es : List G.QuotE), G.IsQuotWalk u w es →
      uPhase u = torusChar (-G.quotWalkIndex es) k * uPhase w := by
    intro u w es hw
    induction es generalizing u with
    | nil => rw [G.isQuotWalk_nil] at hw; subst hw; simp
    | cons e es ih =>
      rw [G.isQuotWalk_cons] at hw; rcases hw with ⟨rfl, hw2⟩
      rw [G.quotWalkIndex_cons, neg_add, torusChar_add, mul_assoc, ← ih (G.quotTgt e) hw2]
      exact hedge_phase e
  have hu_ne : uPhase w₀ ≠ 0 :=
    div_ne_zero (hg_ne w₀) (Complex.ofReal_ne_zero.mpr (hg_pos w₀).ne')
  have hchar1 : torusChar (-G.quotWalkIndex c) k = 1 :=
    mul_right_cancel₀ hu_ne (by rw [one_mul, ← hwalk_phase w₀ w₀ c hc_walk])
  have hchar_neg1 : torusChar (-G.quotWalkIndex c) k = -1 := by
    rw [torusChar_def, Finset.prod_eq_single s₀ (fun s _ hs => by simp [k, hs])
      (fun hmem => absurd (Finset.mem_univ s₀) hmem)]
    simp only [k, ↓reduceIte, fourier_coe_apply, Pi.neg_apply, neg_neg, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hs₀_c : (G.quotWalkIndex c s₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs₀
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (G.quotWalkIndex c s₀ : ℂ) *
        ((Real.pi : ℂ) / (G.quotWalkIndex c s₀ : ℂ)) / (2 * (Real.pi : ℂ)) =
        Real.pi * Complex.I := by field_simp [hs₀_c, hpi_c]
    rw [hexp, Complex.exp_pi_mul_I]
  rw [hchar1] at hchar_neg1; norm_num at hchar_neg1

/-- Corollary of `first_band_nondegenerate_zero_magnetic`: the absolutely continuous spectrum
$\sigma_{\mathrm{ac}}(H_0)$ of the non-magnetic Schrödinger operator is nonempty when $1 \le d$. -/
theorem acSpectrum_zero_magnetic_nonempty (hd : 1 ≤ d) (Q : ElectricPotential G) :
    G.acSpectrum 0 Q ≠ ∅ := by
  rw [ne_eq, G.acSpectrum_eq_empty_iff]
  exact fun hall => G.first_band_nondegenerate_zero_magnetic hd Q (hall ⟨0, Fintype.card_pos⟩)

end PeriodicGraph

end ZeroMagnetic

/-! ### Section 2: Finiteness of flat-spectrum coupling constants (Theorem `Tfmp`) -/

section CouplingFiniteness

namespace PeriodicGraph

variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

/-- General bounded-interval form of Theorem `Tfmp` (`\lb{Tfmp}`): for any periodic magnetic
potential $\alpha$, electric potential $Q$, and bounded interval $[a, b] \subset \mathbb{R}$, the
magnetic Schrödinger operator $H_{t\alpha} = \Delta_{t\alpha} + Q$ has nonempty absolutely
continuous spectrum for all except finitely many coupling constants $t \in [a, b]$. -/
theorem theorem_Tfmp_Icc (hd : 1 ≤ d) (α : MagneticPotential G) (Q : ElectricPotential G)
    (a b : ℝ) :
    {t ∈ Set.Icc a b | G.acSpectrum (t • α) Q = ∅}.Finite := by
  have hne0 : G.acSpectrum 0 Q ≠ ∅ := G.acSpectrum_zero_magnetic_nonempty hd Q
  have hex : ∃ n ∈ Finset.Icc 1 (Fintype.card G.QuotV), ∃ γ : Fin d → ℤ,
      γ ≠ 0 ∧ G.fourierTraceCoeff 0 Q n γ ≠ 0 := by
    by_contra! hall
    exact hne0 (((G.theorem_Tfbs 0 Q).out 1 3).mpr hall)
  obtain ⟨n, hn, γ, hγ_ne, hcoeff0⟩ := hex
  let F : ℂ → ℂ := fun z =>
    ∑ c : G.ModCycleWithIndex n γ,
      (G.modCycleWeight Q c.1 : ℂ) *
        Complex.exp (-Complex.I * (z * (G.modCycleFlux α c.1 : ℂ)))
  have hF_diff : Differentiable ℂ F := by
    dsimp only [F]; fun_prop
  have hF_real : ∀ t : ℝ, F (t : ℂ) = G.fourierTraceCoeff (t • α) Q n γ := fun t => by
    rw [G.fourierTraceCoeff_smul]
  have hF0 : F 0 ≠ 0 := by
    have h0_eq : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
    have hzero : (0 : ℝ) • α = (0 : MagneticPotential G) := by ext e; simp
    rw [h0_eq, hF_real, hzero]; exact hcoeff0
  let S : Set ℝ := {t ∈ Set.Icc a b | F (t : ℂ) = 0}
  have hS_fin : S.Finite := by
    by_contra hinf
    obtain ⟨t₀, _, hacc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc fun _ ht => ht.1
    rw [accPt_iff_nhds] at hacc
    have hfreq : ∃ᶠ z in nhdsWithin (t₀ : ℂ) {(t₀ : ℂ)}ᶜ, F z = 0 := by
      rw [Filter.frequently_iff]; intro W hW
      obtain ⟨V, hV_open, ht₀V, hVW⟩ := mem_nhdsWithin.mp hW
      obtain ⟨t, ⟨htV, htS⟩, ht_ne⟩ := hacc (Complex.ofReal ⁻¹' V)
        (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hV_open.mem_nhds ht₀V))
      exact ⟨(t : ℂ), hVW ⟨htV, Set.mem_compl_singleton_iff.mpr
        (Complex.ofReal_injective.ne ht_ne)⟩, htS.2⟩
    exact hF0 ((hF_diff.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ (t₀ : ℂ)) hfreq (Set.mem_univ 0))
  refine hS_fin.subset fun t ht => ⟨ht.1, ?_⟩
  rw [Set.mem_ofPred_eq] at ht
  have hzero_coeff : ∀ m ∈ Finset.Icc 1 (Fintype.card G.QuotV), ∀ δ : Fin d → ℤ,
      δ ≠ 0 → G.fourierTraceCoeff (t • α) Q m δ = 0 :=
    ((G.theorem_Tfbs (t • α) Q).out 1 3).mp ht.2
  rw [hF_real]
  exact hzero_coeff n hn γ hγ_ne

/-- Theorem `Tfmp` (`\lb{Tfmp}`): for any periodic magnetic potential $\alpha$ and electric
potential $Q$ on a periodic graph $\mathcal{G}$ of rank $d \ge 1$, the magnetic Schrödinger
operator $H_{t\alpha} = \Delta_{t\alpha} + Q$ has nonempty absolutely continuous spectrum for all
except finitely many coupling constants $t \in [0, 1]$. -/
theorem theorem_Tfmp (hd : 1 ≤ d) (α : MagneticPotential G) (Q : ElectricPotential G) :
    {t ∈ Set.Icc (0 : ℝ) 1 | G.acSpectrum (t • α) Q = ∅}.Finite :=
  G.theorem_Tfmp_Icc hd α Q 0 1

end PeriodicGraph

end CouplingFiniteness

end Papers.arxiv_2101_05571
