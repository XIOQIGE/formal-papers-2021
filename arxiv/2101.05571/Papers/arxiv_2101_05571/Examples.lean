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

public import Papers.arxiv_2101_05571.MagneticOperator
public import Papers.arxiv_2101_05571.MainTheorems
public import Papers.arxiv_2101_05571.SpectralDecomposition

/-!
# Explicit Examples of Magnetic Schrödinger Operators with Empty A.C. Spectrum

This module formalizes Examples `Ex1` and `Ex2` from Subsection 1.3 and Subsection 2.4 of
Korotyaev and Saburova:

* Example `Ex1` (`\lb{Ex1}`, `\er{mpco1}`): periodic graphs whose oriented edges come in pairs
  with equal edge indices and magnetic potential difference $\pi$ have constant diagonal fiber
  operators $H_\alpha(k) = \mathrm{diag}(\kappa_v + Q(v))_{v \in \mathcal{V}_*}$ and purely flat
  spectrum $\sigma_{\mathrm{fb}}(H_\alpha) = \{\kappa_v + Q(v) : v \in \mathcal{V}_*\}$,
  together with a concrete inhabited instance `(ex1Graph, ex1MagPotential)`.
* Example `Ex2` (`\lb{Ex2}`, Fig. 1, `\er{gamm}`, `\er{fsE1}`): explicit $2\mathbb{Z}$-periodic
  graph on $\mathbb{Z}$ whose fiber operator $H_\alpha(k)$ depends non-trivially on $k$ while
  $\sigma_{\mathrm{ac}}(H_\alpha) = \emptyset$ and $\sigma_{\mathrm{fb}}(H_\alpha) =
  \{\lambda_1, \lambda_2\}$, together with an edge-orientation witness for $\mathbf{e}_3$ and a
  sign-convention witness comparing `\er{fado}` and `\er{mrSo}`–`\er{mrmL}`.

## Main declarations

* `Papers.arxiv_2101_05571.PeriodicGraph.example_Ex1_fiberMatrix`,
  `example_Ex1_conjFiberMatrix`, `example_Ex1_acSpectrum_eq_empty`,
  `example_Ex1_flatSpectrum_eq`, `example_Ex1_spectrum_eq`, and
  `example_Ex1_of_multiplicity_two`: spectral and fiber-matrix characterizations for paired-edge
  periodic graphs (`\lb{Ex1}`).
* `Papers.arxiv_2101_05571.ex1Graph`, `ex1MagPotential`, `ex1_inst_acSpectrum_eq_empty`,
  `ex1_inst_flatSpectrum_eq`, and `ex1_inst_spectrum_eq`: concrete $1$-dimensional paired-edge
  instance and its spectral formulas.
* `Papers.arxiv_2101_05571.ex2Graph`, `ex2V0`, `ex2V1`, `ex2ElectricPotential`,
  `ex2MagneticPotential`: $2\mathbb{Z}$-periodic graph on $\mathbb{Z}$ (`\lb{Ex2}`, Fig. 1) and
  its periodic potentials (`\er{gamm}`).
* `Papers.arxiv_2101_05571.ex2_e3_orientation`, `ex2_fiberMatrix_eq`,
  `ex2_conjFiberMatrix_eq`, `ex2_fiberMatrix_not_const`, `ex2_fado_vs_mrmL_sign_ne`:
  orientation, explicit fiber matrices, non-constancy, and sign-convention witnesses.
* `Papers.arxiv_2101_05571.ex2_acSpectrum_eq_empty`, `ex2_flatSpectrum_eq`,
  `ex2_spectrum_magSchrodingerOp_eq`, `ex2_infiniteMultiplicity_witness`, and
  `ex2_joint_witness`: empty a.c. spectrum, full flat-band spectrum (`\er{fsE1}`),
  infinite-multiplicity eigenvalue witnesses via `lemma_Lfbs` and
  `flatSpectrum_eq_infiniteMultiplicity_eigenvalues`, and joint non-degeneracy witness.

## Source correspondence

* `main.tex`, Subsection 1.3 (`\lb{Ex1}`, `\lb{Ex2}`, Fig. 1,
  `\er{mpco1}`, `\er{gamm}`, `\er{fsE1}`) and Subsection 2.4 (`\er{fado}`, `\er{mrSo}`–`\er{mrmL}`,
  `\er{fsE1}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_05571

open scoped Papers.arxiv_2101_05571

universe u v

private lemma torusChar_apply_zero {d : ℕ} (m : Fin d → ℤ) : torusChar m 0 = 1 := by
  simp [torusChar_def]

/-! ### Section 1: Paired multiple edges with $\pi$ flux difference (Example `Ex1`) -/

section Example1

namespace PeriodicGraph

variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

private lemma bandFun_eq_of_charpoly_eq {α₁ α₂ : MagneticPotential G} {Q₁ Q₂ : ElectricPotential G}
    {k₁ k₂ : Torus d} (hcp : (G.fiberMatrix α₁ Q₁ k₁).charpoly = (G.fiberMatrix α₂ Q₂ k₂).charpoly)
    (j : Fin (Fintype.card G.QuotV)) : G.bandFun α₁ Q₁ j k₁ = G.bandFun α₂ Q₂ j k₂ := by
  have heig := ((G.isHermitian_fiberMatrix α₁ Q₁ k₁).eigenvalues_eq_eigenvalues_iff
    (G.isHermitian_fiberMatrix α₂ Q₂ k₂)).mpr hcp
  let i₀ : G.QuotV := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card G.QuotV))) j.rev
  have hval := congrFun heig i₀
  simp only [Matrix.IsHermitian.eigenvalues, i₀, Equiv.symm_apply_apply] at hval
  rwa [← G.bandFun_def, ← G.bandFun_def] at hval

/-- Example `Ex1` (`\lb{Ex1}`, `\er{mpco1}`): if the oriented edges of $\mathcal{G}_*$ admit a
fixed-point-free involution pairing parallel edges with identical edge indices and magnetic
potential difference $\pi$, then
$H_\alpha(k) = \mathrm{diag}(\kappa_v + Q(v))_{v \in \mathcal{V}_*}$
for every quasimomentum $k \in \mathbb{T}^d$. -/
theorem example_Ex1_fiberMatrix (α : MagneticPotential G) (Q : ElectricPotential G)
    (pair : G.QuotE → G.QuotE) (hpair_invol : Function.Involutive pair)
    (hpair_src : ∀ e, G.quotSrc (pair e) = G.quotSrc e)
    (hpair_tgt : ∀ e, G.quotTgt (pair e) = G.quotTgt e)
    (hpair_idx : ∀ e, G.quotEdgeIndex (pair e) = G.quotEdgeIndex e)
    (hpair_mag : ∀ e, |α.quotVal e - α.quotVal (pair e)| = Real.pi) (k : Torus d) :
    G.fiberMatrix α Q k = Matrix.diagonal (fun v => (G.diagPotential Q v : ℂ)) := by
  ext u w; rw [G.fiberMatrix_apply, Matrix.diagonal_apply]
  suffices hsum0 : (∑ e : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w},
      Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (-G.quotEdgeIndex e.1) k) = 0 by
    rw [hsum0, sub_zero]
  let S := {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}
  let f : S → S := fun e => ⟨pair e.1, (hpair_src e.1).trans e.2.1, (hpair_tgt e.1).trans e.2.2⟩
  let hf_equiv : S ≃ S :=
    ⟨f, f, fun e => Subtype.ext (hpair_invol e.1), fun e => Subtype.ext (hpair_invol e.1)⟩
  let term : S → ℂ := fun e =>
    Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (-G.quotEdgeIndex e.1) k
  have hcancel : ∀ e : S, term e + term (f e) = 0 := by
    intro e
    have hexp : Complex.exp (Complex.I * (α.quotVal (pair e.1) : ℂ)) =
        -Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) := by
      rcases abs_eq (le_of_lt Real.pi_pos) |>.mp (hpair_mag e.1) with h1 | h2
      · have hm : α.quotVal (pair e.1) = α.quotVal e.1 - Real.pi := by linarith
        rw [hm, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
          mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, div_neg, div_one]
      · have hp : α.quotVal (pair e.1) = α.quotVal e.1 + Real.pi := by linarith
        rw [hp, Complex.ofReal_add, mul_add, Complex.exp_add,
          mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg_one]
    change Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (-G.quotEdgeIndex e.1) k +
      Complex.exp (Complex.I * (α.quotVal (pair e.1) : ℂ)) *
        torusChar (-G.quotEdgeIndex (pair e.1)) k = 0
    rw [hpair_idx e.1, hexp, neg_mul, add_neg_cancel]
  have h2 : (2 : ℂ) * ∑ e : S, term e = 0 := by
    calc (2 : ℂ) * ∑ e : S, term e = (∑ e : S, term e) + ∑ e : S, term e := two_mul _
      _ = (∑ e : S, term e) + ∑ e : S, term (f e) := by
          rw [Fintype.sum_equiv hf_equiv (fun e => term (f e)) term fun _ => rfl]
      _ = ∑ e : S, (term e + term (f e)) := (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun e _ => hcancel e
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Example `Ex1` (`\lb{Ex1}`, `\er{mrSo}`–`\er{mrmL}`): under the same paired-edge hypotheses,
the conjugate fiber matrix `conjFiberMatrix` also equals
$\mathrm{diag}(\kappa_v + Q(v))_{v \in \mathcal{V}_*}$ for every $k \in \mathbb{T}^d$. -/
theorem example_Ex1_conjFiberMatrix (α : MagneticPotential G) (Q : ElectricPotential G)
    (pair : G.QuotE → G.QuotE) (hpair_invol : Function.Involutive pair)
    (hpair_src : ∀ e, G.quotSrc (pair e) = G.quotSrc e)
    (hpair_tgt : ∀ e, G.quotTgt (pair e) = G.quotTgt e)
    (hpair_idx : ∀ e, G.quotEdgeIndex (pair e) = G.quotEdgeIndex e)
    (hpair_mag : ∀ e, |α.quotVal e - α.quotVal (pair e)| = Real.pi) (k : Torus d) :
    G.conjFiberMatrix α Q k = Matrix.diagonal (fun v => (G.diagPotential Q v : ℂ)) := by
  rw [G.conjFiberMatrix_eq_transpose,
    G.example_Ex1_fiberMatrix α Q pair hpair_invol hpair_src hpair_tgt hpair_idx hpair_mag k]
  ext u w; by_cases h : u = w <;> simp [h, Ne.symm]

/-- Under the hypotheses of Example `Ex1`, the a.c. spectrum of $H_\alpha$ is empty. -/
theorem example_Ex1_acSpectrum_eq_empty (α : MagneticPotential G) (Q : ElectricPotential G)
    (pair : G.QuotE → G.QuotE) (hpair_invol : Function.Involutive pair)
    (hpair_src : ∀ e, G.quotSrc (pair e) = G.quotSrc e)
    (hpair_tgt : ∀ e, G.quotTgt (pair e) = G.quotTgt e)
    (hpair_idx : ∀ e, G.quotEdgeIndex (pair e) = G.quotEdgeIndex e)
    (hpair_mag : ∀ e, |α.quotVal e - α.quotVal (pair e)| = Real.pi) :
    G.acSpectrum α Q = ∅ := by
  rw [G.acSpectrum_eq_empty_iff]
  refine fun j => (G.isFlatBand_iff α Q j).mpr fun k₁ k₂ => G.bandFun_eq_of_charpoly_eq ?_ j
  rw [G.example_Ex1_fiberMatrix α Q pair hpair_invol hpair_src hpair_tgt hpair_idx
      hpair_mag k₁,
    G.example_Ex1_fiberMatrix α Q pair hpair_invol hpair_src hpair_tgt hpair_idx
      hpair_mag k₂]

/-- Under the hypotheses of Example `Ex1`, the flat spectrum of $H_\alpha$ equals
$\{\kappa_v + Q(v) : v \in \mathcal{V}_*\}$. -/
theorem example_Ex1_flatSpectrum_eq (α : MagneticPotential G) (Q : ElectricPotential G)
    (pair : G.QuotE → G.QuotE) (hpair_invol : Function.Involutive pair)
    (hpair_src : ∀ e, G.quotSrc (pair e) = G.quotSrc e)
    (hpair_tgt : ∀ e, G.quotTgt (pair e) = G.quotTgt e)
    (hpair_idx : ∀ e, G.quotEdgeIndex (pair e) = G.quotEdgeIndex e)
    (hpair_mag : ∀ e, |α.quotVal e - α.quotVal (pair e)| = Real.pi) :
    G.flatSpectrum α Q = Set.range (G.diagPotential Q) := by
  rw [G.flatSpectrum_eq_iUnion_of_acSpectrum_eq_empty α Q
    (G.example_Ex1_acSpectrum_eq_empty α Q pair hpair_invol hpair_src hpair_tgt hpair_idx
      hpair_mag)]
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, spectrum.mem_iff,
    G.example_Ex1_fiberMatrix α Q pair hpair_invol hpair_src hpair_tgt hpair_idx
      hpair_mag]
  have hdiag : algebraMap ℝ (Matrix G.QuotV G.QuotV ℂ) x -
      Matrix.diagonal (fun v => (G.diagPotential Q v : ℂ)) =
      Matrix.diagonal (fun v => (x : ℂ) - (G.diagPotential Q v : ℂ)) := by
    ext u w; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, ite_sub_ite]
  rw [hdiag]
  simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Classical.not_not, exists_const (Torus d), Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, sub_eq_zero, Complex.ofReal_inj]
  exact exists_congr fun _ => eq_comm

/-- Under the hypotheses of Example `Ex1`, the full spectrum of $H_\alpha$ on
$\ell^2(\mathcal{V})$ equals $\{\kappa_v + Q(v) : v \in \mathcal{V}_*\}$. -/
theorem example_Ex1_spectrum_eq (α : MagneticPotential G) (Q : ElectricPotential G)
    (pair : G.QuotE → G.QuotE) (hpair_invol : Function.Involutive pair)
    (hpair_src : ∀ e, G.quotSrc (pair e) = G.quotSrc e)
    (hpair_tgt : ∀ e, G.quotTgt (pair e) = G.quotTgt e)
    (hpair_idx : ∀ e, G.quotEdgeIndex (pair e) = G.quotEdgeIndex e)
    (hpair_mag : ∀ e, |α.quotVal e - α.quotVal (pair e)| = Real.pi) :
    spectrum ℂ (G.magSchrodingerOp α Q) = ((↑) : ℝ → ℂ) '' Set.range (G.diagPotential Q) := by
  rw [G.spectrum_magSchrodingerOp_eq_ac_union_flat α Q,
    G.example_Ex1_acSpectrum_eq_empty α Q pair hpair_invol hpair_src hpair_tgt hpair_idx
      hpair_mag,
    Set.empty_union,
    G.example_Ex1_flatSpectrum_eq α Q pair hpair_invol hpair_src hpair_tgt hpair_idx hpair_mag]

/-- Example `Ex1` (`\lb{Ex1}`, `\er{mpco1}`) stated directly on $\mathcal{G}$: if every
oriented edge $\mathbf{e} \in \mathcal{A}$ has a unique parallel partner
$\widetilde{\mathbf{e}} \ne \mathbf{e}$ with the same initial and terminal vertices and
$|\alpha(\mathbf{e}) - \alpha(\widetilde{\mathbf{e}})| = \pi$, then
$\sigma_{\mathrm{ac}}(H_\alpha) = \emptyset$ and
$\sigma_{\mathrm{fb}}(H_\alpha) = \{\kappa_v + Q(v) : v \in \mathcal{V}_*\}$. -/
theorem example_Ex1_of_multiplicity_two (α : MagneticPotential G) (Q : ElectricPotential G)
    (hmult : ∀ e : G.toSerreGraph.E, ∃! e' : G.toSerreGraph.E,
      e' ≠ e ∧ G.toSerreGraph.src e' = G.toSerreGraph.src e ∧
        G.toSerreGraph.tgt e' = G.toSerreGraph.tgt e)
    (hmag : ∀ e e' : G.toSerreGraph.E, e' ≠ e →
      G.toSerreGraph.src e' = G.toSerreGraph.src e →
      G.toSerreGraph.tgt e' = G.toSerreGraph.tgt e →
      |α.val e - α.val e'| = Real.pi) :
    G.acSpectrum α Q = ∅ ∧ G.flatSpectrum α Q = Set.range (G.diagPotential Q) := by
  let pairE : G.toSerreGraph.E → G.toSerreGraph.E := fun e => Classical.choose (hmult e).exists
  have hpairE_spec : ∀ e, pairE e ≠ e ∧ G.toSerreGraph.src (pairE e) = G.toSerreGraph.src e ∧
      G.toSerreGraph.tgt (pairE e) = G.toSerreGraph.tgt e :=
    fun e => Classical.choose_spec (hmult e).exists
  have hpairE_invol : ∀ e, pairE (pairE e) = e := fun e =>
    (hmult (pairE e)).unique (hpairE_spec (pairE e))
      ⟨(hpairE_spec e).1.symm, (hpairE_spec e).2.1.symm, (hpairE_spec e).2.2.symm⟩
  have hpairE_eTrans : ∀ (m : Fin d → ℤ) (e : G.toSerreGraph.E),
      pairE (G.eTrans m e) = G.eTrans m (pairE e) := fun m e =>
    (hmult (G.eTrans m e)).unique (hpairE_spec (G.eTrans m e))
      ⟨(G.eTrans_right_injective m).ne (hpairE_spec e).1,
       by rw [G.src_eTrans, G.src_eTrans, (hpairE_spec e).2.1],
       by rw [G.tgt_eTrans, G.tgt_eTrans, (hpairE_spec e).2.2]⟩
  have hpairE_idx : ∀ e, G.edgeIndex (pairE e) = G.edgeIndex e := fun e => by
    rw [G.edgeIndex_def, G.edgeIndex_def, (hpairE_spec e).2.1, (hpairE_spec e).2.2]
  let pair : G.QuotE → G.QuotE :=
    Quotient.lift (fun e => G.toQuotE (pairE e)) fun _ _ ⟨m, hm⟩ =>
      Quotient.sound ⟨m, by rw [← hm, hpairE_eTrans]⟩
  have hpair_invol : Function.Involutive pair := by
    intro e; induction e using Quotient.inductionOn with
    | h e₀ =>
      change G.toQuotE (pairE (pairE e₀)) = G.toQuotE e₀
      rw [hpairE_invol]
  have hpair_src : ∀ e, G.quotSrc (pair e) = G.quotSrc e := by
    intro e; induction e using Quotient.inductionOn with
    | h e₀ =>
      change G.quotSrc (G.toQuotE (pairE e₀)) = G.quotSrc (G.toQuotE e₀)
      rw [G.quotSrc_toQuotE, G.quotSrc_toQuotE, (hpairE_spec e₀).2.1]
  have hpair_tgt : ∀ e, G.quotTgt (pair e) = G.quotTgt e := by
    intro e; induction e using Quotient.inductionOn with
    | h e₀ =>
      change G.quotTgt (G.toQuotE (pairE e₀)) = G.quotTgt (G.toQuotE e₀)
      rw [G.quotTgt_toQuotE, G.quotTgt_toQuotE, (hpairE_spec e₀).2.2]
  have hpair_idx : ∀ e, G.quotEdgeIndex (pair e) = G.quotEdgeIndex e := by
    intro e; induction e using Quotient.inductionOn with
    | h e₀ =>
      change G.quotEdgeIndex (G.toQuotE (pairE e₀)) = G.quotEdgeIndex (G.toQuotE e₀)
      rw [G.quotEdgeIndex_toQuotE, G.quotEdgeIndex_toQuotE, hpairE_idx]
  have hpair_mag : ∀ e, |α.quotVal e - α.quotVal (pair e)| = Real.pi := by
    intro e; induction e using Quotient.inductionOn with
    | h e₀ =>
      change |α.quotVal (G.toQuotE e₀) - α.quotVal (G.toQuotE (pairE e₀))| = Real.pi
      rw [α.quotVal_toQuotE, α.quotVal_toQuotE]
      exact hmag e₀ (pairE e₀) (hpairE_spec e₀).1 (hpairE_spec e₀).2.1 (hpairE_spec e₀).2.2
  exact ⟨G.example_Ex1_acSpectrum_eq_empty α Q pair hpair_invol hpair_src hpair_tgt hpair_idx
      hpair_mag,
    G.example_Ex1_flatSpectrum_eq α Q pair hpair_invol hpair_src hpair_tgt hpair_idx hpair_mag⟩

end PeriodicGraph

/-- Concrete non-degenerate periodic graph for Example `Ex1`: $\mathbb{Z}$ with two parallel
edges between $n$ and $n + 1$ for every $n \in \mathbb{Z}$. -/
noncomputable def ex1Graph : PeriodicGraph.{0, 0} 1 where
  toSerreGraph :=
    { V := ℤ, E := ℤ × Bool × Bool, src := fun e => if e.2.1 then e.1 else e.1 + 1,
      rev := fun e => (e.1, !e.2.1, e.2.2),
      rev_rev := fun e => by rcases e with ⟨_, d, _⟩; cases d <;> rfl,
      rev_ne := fun e => by rcases e with ⟨_, d, _⟩; cases d <;> simp }
  basis := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  pos n := WithLp.toLp 2 (fun _ : Fin 1 => (n : ℝ))
  vTrans m n := n + m 0
  eTrans m e := (e.1 + m 0, e.2.1, e.2.2)
  zero_vTrans _ := by simp
  add_vTrans _ _ _ := by simp; omega
  zero_eTrans e := by rcases e with ⟨_, _, _⟩; simp
  add_eTrans _ _ e := by rcases e with ⟨_, _, _⟩; simp; omega
  src_eTrans _ e := by rcases e with ⟨_, d, _⟩; cases d <;> simp; omega
  rev_eTrans _ _ := rfl
  pos_vTrans _ _ s := by fin_cases s; simp [OrthonormalBasis.coe_toBasis_repr_apply]
  nonemptyV := ⟨0⟩
  connected x y := by
    let Q : Quiver ℤ := ⟨fun a b => { e : ℤ × Bool × Bool //
      (if e.2.1 then e.1 else e.1 + 1) = a ∧ (if !e.2.1 then e.1 else e.1 + 1) = b }⟩
    have h0 : ∀ n : ℤ, Nonempty (Q.Path (0 : ℤ) n) ∧ Nonempty (Q.Path n (0 : ℤ)) := by
      intro n; induction n using Int.induction_on with
      | zero => exact ⟨⟨@Quiver.Path.nil ℤ Q 0⟩, ⟨@Quiver.Path.nil ℤ Q 0⟩⟩
      | succ k ih => obtain ⟨⟨p1⟩, ⟨p2⟩⟩ := ih; exact ⟨⟨Quiver.Path.cons p1
          ⟨(k, true, false), rfl, rfl⟩⟩, ⟨(Quiver.Path.cons (@Quiver.Path.nil ℤ Q (k + 1))
          ⟨(k, false, false), rfl, rfl⟩).comp p2⟩⟩
      | pred k ih => obtain ⟨⟨p1⟩, ⟨p2⟩⟩ := ih; exact ⟨⟨Quiver.Path.cons p1
          ⟨(-(k : ℤ) - 1, false, false), by simp, rfl⟩⟩, ⟨(Quiver.Path.cons
          (@Quiver.Path.nil ℤ Q (-(k : ℤ) - 1)) ⟨(-(k : ℤ) - 1, true, false), rfl, by simp⟩).comp
          p2⟩⟩
    obtain ⟨px⟩ := (h0 x).2; obtain ⟨py⟩ := (h0 y).1; exact ⟨px.comp py⟩
  finiteQuotV := Finite.of_surjective (fun _ : Unit => ⟦(0 : ℤ)⟧) fun q => by
    induction q using Quotient.inductionOn with
    | h n => exact ⟨(), Quotient.sound ⟨fun _ => n, by simp⟩⟩
  finiteQuotE := Finite.of_surjective
      (fun p : Bool × Bool => ⟦((0 : ℤ), p.1, p.2)⟧) fun q => by
    induction q using Quotient.inductionOn with
    | h e => exact ⟨(e.2.1, e.2.2), Quotient.sound ⟨fun _ => e.1, by simp⟩⟩

/-- Concrete magnetic potential on `ex1Graph` assigning phase $0$ to copy `false` and $\pi$ to
copy `true` along forward edges. -/
noncomputable def ex1MagPotential : MagneticPotential ex1Graph where
  val e := (if e.2.1 then 1 else -1) * (if e.2.2 then Real.pi else 0)
  rev_neg e := by rcases e with ⟨_, d, c⟩; cases d <;> cases c <;> simp [ex1Graph]
  eTrans_eq _ _ := rfl

private noncomputable def ex1Pair : ex1Graph.QuotE → ex1Graph.QuotE :=
  let flipE : ex1Graph.toSerreGraph.E → ex1Graph.toSerreGraph.E := fun e =>
    let t : ℤ × Bool × Bool := e; (t.1, t.2.1, !t.2.2)
  Quotient.lift (fun e : ex1Graph.toSerreGraph.E => ex1Graph.toQuotE (flipE e))
    fun a b ⟨m, hm⟩ => Quotient.sound ⟨m, by
      rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩
      simp only [ex1Graph, flipE] at hm ⊢; rcases hm with ⟨rfl, rfl, rfl⟩; exact rfl⟩

private lemma ex1Pair_spec :
    Function.Involutive ex1Pair ∧
    (∀ e, ex1Graph.quotSrc (ex1Pair e) = ex1Graph.quotSrc e) ∧
    (∀ e, ex1Graph.quotTgt (ex1Pair e) = ex1Graph.quotTgt e) ∧
    (∀ e, ex1Graph.quotEdgeIndex (ex1Pair e) = ex1Graph.quotEdgeIndex e) ∧
    (∀ e, |ex1MagPotential.quotVal e - ex1MagPotential.quotVal (ex1Pair e)| = Real.pi) := by
  let flipE : ex1Graph.toSerreGraph.E → ex1Graph.toSerreGraph.E := fun e =>
    let t : ℤ × Bool × Bool := e; (t.1, t.2.1, !t.2.2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e; induction e using Quotient.inductionOn with
    | h e₀ =>
      let e₁ : ex1Graph.toSerreGraph.E := flipE (flipE e₀)
      change ex1Graph.toQuotE e₁ = ex1Graph.toQuotE e₀
      have heq : e₁ = e₀ := by
        rcases e₀ with ⟨n, d, c⟩; change (n, d, !!c) = (n, d, c); cases d <;> cases c <;> rfl
      rw [heq]
  · intro e; induction e using Quotient.inductionOn with | h _ => rfl
  · intro e; induction e using Quotient.inductionOn with | h _ => rfl
  · intro e; induction e using Quotient.inductionOn with
    | h e₀ =>
      change ex1Graph.edgeIndex (flipE e₀) = ex1Graph.edgeIndex e₀
      rw [ex1Graph.edgeIndex_def, ex1Graph.edgeIndex_def]; rfl
  · intro e; induction e using Quotient.inductionOn with
    | h e₀ =>
      let e₁ : ex1Graph.toSerreGraph.E := flipE e₀
      change |ex1MagPotential.quotVal (ex1Graph.toQuotE e₀) -
        ex1MagPotential.quotVal (ex1Graph.toQuotE e₁)| = Real.pi
      rw [ex1MagPotential.quotVal_toQuotE, ex1MagPotential.quotVal_toQuotE]
      rcases e₀ with ⟨_, d, c⟩
      change |((if d then (1 : ℝ) else -1) * (if c then Real.pi else 0)) -
        ((if d then (1 : ℝ) else -1) * (if (!c) then Real.pi else 0))| = Real.pi
      cases d <;> cases c <;> simp [abs_of_pos Real.pi_pos]

/-- Concrete instantiation of Example `Ex1` on `(ex1Graph, ex1MagPotential)`: the a.c. spectrum
is empty for every periodic electric potential $Q$. -/
theorem ex1_inst_acSpectrum_eq_empty (Q : ElectricPotential ex1Graph) :
    ex1Graph.acSpectrum ex1MagPotential Q = ∅ :=
  have ⟨h1, h2, h3, h4, h5⟩ := ex1Pair_spec
  ex1Graph.example_Ex1_acSpectrum_eq_empty ex1MagPotential Q ex1Pair h1 h2 h3 h4 h5

/-- Concrete instantiation of Example `Ex1` on `(ex1Graph, ex1MagPotential)`: the flat spectrum
equals $\{\kappa_v + Q(v) : v \in \mathcal{V}_*\}$ for every periodic electric potential $Q$. -/
theorem ex1_inst_flatSpectrum_eq (Q : ElectricPotential ex1Graph) :
    ex1Graph.flatSpectrum ex1MagPotential Q = Set.range (ex1Graph.diagPotential Q) :=
  have ⟨h1, h2, h3, h4, h5⟩ := ex1Pair_spec
  ex1Graph.example_Ex1_flatSpectrum_eq ex1MagPotential Q ex1Pair h1 h2 h3 h4 h5

/-- Concrete instantiation of Example `Ex1` on `(ex1Graph, ex1MagPotential)`: the full spectrum
of $H_\alpha$ on $\ell^2(\mathcal{V})$ equals $\{\kappa_v + Q(v) : v \in \mathcal{V}_*\}$ for
every periodic electric potential $Q$. -/
theorem ex1_inst_spectrum_eq (Q : ElectricPotential ex1Graph) :
    spectrum ℂ (ex1Graph.magSchrodingerOp ex1MagPotential Q) =
      ((↑) : ℝ → ℂ) '' Set.range (ex1Graph.diagPotential Q) :=
  have ⟨h1, h2, h3, h4, h5⟩ := ex1Pair_spec
  ex1Graph.example_Ex1_spectrum_eq ex1MagPotential Q ex1Pair h1 h2 h3 h4 h5

end Example1

/-! ### Section 2: Non-constant fiber operator with purely flat spectrum (Example `Ex2`) -/

section Example2

/-- Explicit $2\mathbb{Z}$-periodic graph $\mathcal{G} = (\mathbb{Z}, \mathcal{E})$ from
Example `Ex2` (`\lb{Ex2}`, Fig. 1): two parallel edges $(n, n+1)$ for even $n \in \mathbb{Z}$ and
one edge $(n, n+1)$ for odd $n \in \mathbb{Z}$. -/
noncomputable def ex2Graph : PeriodicGraph.{0, 0} 1 where
  toSerreGraph :=
    { V := ℤ, E := { p : ℤ × Bool × Bool // p.2.2 = false ∨ Even p.1 },
      src := fun e => if e.1.2.1 then e.1.1 else e.1.1 + 1,
      rev := fun e => ⟨(e.1.1, !e.1.2.1, e.1.2.2), e.2⟩,
      rev_rev := fun e => Subtype.ext (by
        cases e with | mk p _ => cases p with | mk _ q => cases q with | mk d _ => cases d <;> rfl),
      rev_ne := fun e => by
        intro h; have hd := congrArg (fun x => x.1.2.1) h
        cases e with
        | mk p _ => cases p with | mk _ q => cases q with | mk d _ => cases d <;> simp at hd }
  basis := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.unitsSMul
    (fun _ => Units.mk0 (2 : ℝ) two_ne_zero)
  pos n := WithLp.toLp 2 (fun _ : Fin 1 => (n : ℝ))
  vTrans m n := n + 2 * m 0
  eTrans m e := ⟨(e.1.1 + 2 * m 0, e.1.2.1, e.1.2.2), by simpa [Int.even_add] using e.2⟩
  zero_vTrans _ := by simp
  add_vTrans _ _ _ := by simp; omega
  zero_eTrans e := Subtype.ext (by cases e with | mk p _ => cases p; simp)
  add_eTrans _ _ e := Subtype.ext (by cases e with | mk p _ => cases p; simp; omega)
  src_eTrans _ e := by
    cases e with
    | mk p _ => cases p with | mk _ q => cases q with | mk d _ => cases d <;> simp; omega
  rev_eTrans _ _ := rfl
  pos_vTrans _ _ s := by
    fin_cases s
    let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.unitsSMul
      (fun _ => Units.mk0 (2 : ℝ) two_ne_zero)
    have hrepr : ∀ x : ℝ, b.repr (WithLp.toLp 2 (fun _ : Fin 1 => x)) 0 = x * 2⁻¹ := by
      intro x
      have hvec : WithLp.toLp 2 (fun _ : Fin 1 => x) = (x * 2⁻¹) • b 0 := by
        ext s; fin_cases s; simp [b, Module.Basis.unitsSMul_apply, Units.smul_def]
      rw [hvec, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same]
    dsimp; rw [hrepr, hrepr]; push_cast; ring
  nonemptyV := ⟨0⟩
  connected x y := by
    let E := { p : ℤ × Bool × Bool // p.2.2 = false ∨ Even p.1 }
    let Q : Quiver ℤ := ⟨fun a b => { e : E //
      (if e.1.2.1 then e.1.1 else e.1.1 + 1) = a ∧ (if !e.1.2.1 then e.1.1 else e.1.1 + 1) = b }⟩
    have h0 : ∀ n : ℤ, Nonempty (Q.Path (0 : ℤ) n) ∧ Nonempty (Q.Path n (0 : ℤ)) := by
      intro n; induction n using Int.induction_on with
      | zero => exact ⟨⟨@Quiver.Path.nil ℤ Q 0⟩, ⟨@Quiver.Path.nil ℤ Q 0⟩⟩
      | succ k ih => obtain ⟨⟨p1⟩, ⟨p2⟩⟩ := ih; exact ⟨⟨Quiver.Path.cons p1
          ⟨⟨(k, true, false), Or.inl rfl⟩, rfl, rfl⟩⟩, ⟨(Quiver.Path.cons
          (@Quiver.Path.nil ℤ Q (k + 1)) ⟨⟨(k, false, false), Or.inl rfl⟩, rfl, rfl⟩).comp p2⟩⟩
      | pred k ih => obtain ⟨⟨p1⟩, ⟨p2⟩⟩ := ih; exact ⟨⟨Quiver.Path.cons p1
          ⟨⟨(-(k : ℤ) - 1, false, false), Or.inl rfl⟩, by simp, rfl⟩⟩, ⟨(Quiver.Path.cons
          (@Quiver.Path.nil ℤ Q (-(k : ℤ) - 1)) ⟨⟨(-(k : ℤ) - 1, true, false), Or.inl rfl⟩, rfl,
          by simp⟩).comp p2⟩⟩
    obtain ⟨px⟩ := (h0 x).2; obtain ⟨py⟩ := (h0 y).1; exact ⟨px.comp py⟩
  finiteQuotV :=
    Finite.of_surjective (fun b : Bool => ⟦(if b then (1 : ℤ) else 0)⟧) fun q => by
    induction q using Quotient.inductionOn with
    | h n =>
      refine ⟨decide (n % 2 = 1), Quotient.sound ⟨fun _ => n / 2, ?_⟩⟩
      change (if decide (n % 2 = 1) then (1 : ℤ) else 0) + 2 * (n / 2) = n
      split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  finiteQuotE := Finite.of_surjective
      (fun p : Bool × Bool × Bool =>
        ⟦(⟨(if p.1 then 1 else 0, p.2.1, if p.1 then false else p.2.2),
          p.1.casesOn (Or.inr ⟨0, rfl⟩) (Or.inl rfl)⟩ :
            { p : ℤ × Bool × Bool // p.2.2 = false ∨ Even p.1 })⟧) fun q => by
    induction q using Quotient.inductionOn with
    | h e =>
      refine ⟨(decide (e.1.1 % 2 = 1), e.1.2.1, e.1.2.2), Quotient.sound ⟨fun _ => e.1.1 / 2, ?_⟩⟩
      apply Subtype.ext
      change ((if decide (e.1.1 % 2 = 1) then (1 : ℤ) else 0) + 2 * (e.1.1 / 2),
        e.1.2.1, if decide (e.1.1 % 2 = 1) then false else e.1.2.2) = e.1
      rcases e.2 with hc | ⟨r, hr⟩
      · split_ifs with h <;> simp only [decide_eq_true_eq] at h <;>
          exact Prod.ext (by omega) (Prod.ext rfl (by simp [hc]))
      · have hmod : e.1.1 % 2 = 0 := by omega
        simp only [hmod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (by omega) (Prod.ext rfl rfl)

/-- Quotient vertex $v_0 = [0]_*$ of `ex2Graph`. -/
noncomputable def ex2V0 : ex2Graph.QuotV := Quotient.mk'' (0 : ℤ)

/-- Quotient vertex $v_1 = [1]_*$ of `ex2Graph`. -/
noncomputable def ex2V1 : ex2Graph.QuotV := Quotient.mk'' (1 : ℤ)

/-- $2$-periodic electric potential on `ex2Graph` with $Q(0) = 0$ and $Q(1) = q_1$ (`\er{gamm}`). -/
noncomputable def ex2ElectricPotential (q₁ : ℝ) : ElectricPotential ex2Graph where
  val n := by let z : ℤ := n; exact if Even z then 0 else q₁
  vTrans_eq m n := by
    dsimp [ex2Graph]; let z : ℤ := n
    change (if Even (z + 2 * m 0) then 0 else q₁) = (if Even z then 0 else q₁)
    simp [Int.even_add]

/-- $2$-periodic magnetic vector potential on `ex2Graph` (`\er{gamm}`). -/
noncomputable def ex2MagneticPotential (α₀ : ℝ) : MagneticPotential ex2Graph where
  val e := (if e.1.2.1 then 1 else -1) *
    (if Even e.1.1 then (if e.1.2.2 then Real.pi + α₀ else α₀) else 0)
  rev_neg e := by
    cases e with
    | mk p _ =>
      cases p with
      | mk _ q => cases q with | mk d _ => cases d <;> simp [ex2Graph] <;> split_ifs <;> ring
  eTrans_eq m e := by
    rcases e with ⟨⟨n, d, c⟩, _⟩
    change (if d then (1 : ℝ) else -1) *
        (if Even (n + 2 * m 0) then (if c then Real.pi + α₀ else α₀) else 0) =
      (if d then (1 : ℝ) else -1) * (if Even n then (if c then Real.pi + α₀ else α₀) else 0)
    simp [Int.even_add]

private lemma ex2V0_ne_ex2V1 : ex2V0 ≠ ex2V1 := by
  intro h; obtain ⟨m, hm⟩ := (ex2Graph.toQuotV_eq_iff).mp h
  change (0 : ℤ) + 2 * m 0 = 1 at hm; omega

private noncomputable def ex2QuotVEquiv : Fin 2 ≃ ex2Graph.QuotV where
  toFun i := if i = 0 then ex2V0 else ex2V1
  invFun w := if w = ex2V0 then 0 else 1
  left_inv i := by fin_cases i <;> simp [ex2V0_ne_ex2V1.symm]
  right_inv w := by
    induction w using Quotient.inductionOn with
    | h n =>
      let n' : ℤ := n; dsimp only
      by_cases hm : n' % 2 = 0
      · have h0 : (⟦n⟧ : ex2Graph.QuotV) = ex2V0 :=
          Quotient.sound ⟨fun _ => -(n' / 2), by change n' + 2 * (-(n' / 2)) = 0; omega⟩
        simp [h0]
      · have h1 : (⟦n⟧ : ex2Graph.QuotV) = ex2V1 :=
          Quotient.sound ⟨fun _ => -(n' / 2), by change n' + 2 * (-(n' / 2)) = 1; omega⟩
        simp [h1, ex2V0_ne_ex2V1.symm]

private noncomputable def ex2MkE (n : ℤ) (dir copy : Bool) (hp : copy = false ∨ Even n) :
    ex2Graph.QuotE :=
  Quotient.mk'' (⟨(n, dir, copy), hp⟩ : { p : ℤ × Bool × Bool // p.2.2 = false ∨ Even p.1 })

private noncomputable def ex2E1 : ex2Graph.QuotE := ex2MkE 0 true false (Or.inl rfl)
private noncomputable def ex2E2 : ex2Graph.QuotE := ex2MkE 0 true true (Or.inr ⟨0, rfl⟩)
private noncomputable def ex2E3 : ex2Graph.QuotE := ex2MkE 1 true false (Or.inl rfl)

private def ex2EdgeCode (p : ℤ × Bool × Bool) : Fin 6 :=
  if p.1 % 2 = 0 then (if p.2.1 then (if p.2.2 then 1 else 0) else (if p.2.2 then 4 else 3))
  else (if p.2.1 then 2 else 5)

private noncomputable def ex2QuotEEquiv : Fin 6 ≃ ex2Graph.QuotE where
  toFun i := match i with
    | 0 => ex2E1 | 1 => ex2E2 | 2 => ex2E3
    | 3 => ex2Graph.quotRev ex2E1 | 4 => ex2Graph.quotRev ex2E2 | 5 => ex2Graph.quotRev ex2E3
  invFun := Quotient.lift (fun e : ex2Graph.toSerreGraph.E => ex2EdgeCode e.1) fun a b ⟨m, hm⟩ => by
    have h1 : a.1.1 + 2 * m 0 = b.1.1 := congrArg (fun x => x.1.1) hm
    have h2 : a.1.2.1 = b.1.2.1 := congrArg (fun x => x.1.2.1) hm
    have h3 : a.1.2.2 = b.1.2.2 := congrArg (fun x => x.1.2.2) hm
    have hmod : (a.1.1 % 2 = 0) ↔ (b.1.1 % 2 = 0) := by omega
    simp only [ex2EdgeCode, hmod, h2, h3]
  left_inv i := by fin_cases i <;> rfl
  right_inv e := by
    induction e using Quotient.inductionOn with
    | h e₀ =>
      rcases e₀ with ⟨⟨n, dir, copy⟩, hp⟩
      change (match ex2EdgeCode (n, dir, copy) with
        | 0 => ex2E1 | 1 => ex2E2 | 2 => ex2E3
        | 3 => ex2Graph.quotRev ex2E1 | 4 => ex2Graph.quotRev ex2E2
        | 5 => ex2Graph.quotRev ex2E3) = ex2MkE n dir copy hp
      have hsh : ∀ (r : ℤ) (hr : copy = false ∨ Even r), n % 2 = r % 2 →
          ex2MkE n dir copy hp = ex2MkE r dir copy hr :=
        fun r hr hmod => Quotient.sound ⟨fun _ => (r - n) / 2, Subtype.ext (by
          change (n + 2 * ((r - n) / 2), dir, copy) = (r, dir, copy)
          exact Prod.ext (by omega) rfl)⟩
      by_cases hmod : n % 2 = 0
      · rw [hsh 0 (Or.inr ⟨0, rfl⟩) (by omega)]
        simp only [ex2EdgeCode, hmod, ↓reduceIte]; cases dir <;> cases copy <;> rfl
      · have hc : copy = false := hp.resolve_right (fun ⟨k, hk⟩ => by omega)
        subst hc; rw [hsh 1 (Or.inl rfl) (by omega)]
        simp only [ex2EdgeCode, hmod, ↓reduceIte]; cases dir <;> rfl

private lemma ex2_edge_endpoints :
    (ex2Graph.quotSrc ex2E1 = ex2V0 ∧ ex2Graph.quotTgt ex2E1 = ex2V1) ∧
    (ex2Graph.quotSrc ex2E2 = ex2V0 ∧ ex2Graph.quotTgt ex2E2 = ex2V1) ∧
    (ex2Graph.quotSrc ex2E3 = ex2V1 ∧ ex2Graph.quotTgt ex2E3 = ex2V0) ∧
    (ex2Graph.quotSrc (ex2Graph.quotRev ex2E1) = ex2V1 ∧
      ex2Graph.quotTgt (ex2Graph.quotRev ex2E1) = ex2V0) ∧
    (ex2Graph.quotSrc (ex2Graph.quotRev ex2E2) = ex2V1 ∧
      ex2Graph.quotTgt (ex2Graph.quotRev ex2E2) = ex2V0) ∧
    (ex2Graph.quotSrc (ex2Graph.quotRev ex2E3) = ex2V0 ∧
      ex2Graph.quotTgt (ex2Graph.quotRev ex2E3) = ex2V1) := by
  have h2 : ex2Graph.toQuotV (2 : ℤ) = ex2V0 := Quotient.sound ⟨fun _ => -1, rfl⟩
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, h2⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨h2, rfl⟩⟩

private lemma ex2_idx_toQuotE (e : ex2Graph.toSerreGraph.E) :
    ex2Graph.quotEdgeIndex (ex2Graph.toQuotE e) =
      let p : ℤ × Bool × Bool :=
        (show { p : ℤ × Bool × Bool // p.2.2 = false ∨ Even p.1 } from e).1
      if p.2.1 then (if p.1 % 2 = 0 then 0 else 1) else (if p.1 % 2 = 0 then 0 else -1) := by
  rw [ex2Graph.quotEdgeIndex_toQuotE, ex2Graph.edgeIndex_def,
    ex2Graph.vertexLatticeCoord_def, ex2Graph.vertexLatticeCoord_def]
  ext s; fin_cases s; simp only [Fin.zero_eta]
  have hrepr : ∀ z : ex2Graph.toSerreGraph.V,
      ex2Graph.basis.repr (ex2Graph.pos z) 0 = ((show ℤ from z) : ℝ) * 2⁻¹ := by
    intro z; let z' : ℤ := z
    have hvec : ex2Graph.pos z = ((z' : ℝ) * 2⁻¹) • ex2Graph.basis 0 := by
      ext i; fin_cases i; simp [ex2Graph, Module.Basis.unitsSMul_apply, Units.smul_def, z']
    rw [hvec, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp [Finsupp.single_eq_same, z']
  have hfloor : ∀ z : ℤ, ⌊(z : ℝ) * 2⁻¹⌋ = z / 2 := by
    intro z; rw [Int.floor_eq_iff]
    have hmod_z : 0 ≤ z % 2 ∧ z % 2 < 2 := by omega
    have hdiv_z : z = 2 * (z / 2) + z % 2 := by omega
    have hmod : (0 : ℝ) ≤ ((z % 2 : ℤ) : ℝ) ∧ ((z % 2 : ℤ) : ℝ) < 2 := by exact_mod_cast hmod_z
    have hdiv : (z : ℝ) = 2 * ((z / 2 : ℤ) : ℝ) + ((z % 2 : ℤ) : ℝ) := by exact_mod_cast hdiv_z
    constructor <;> linarith
  rcases e with ⟨⟨n, dir, copy⟩, hp⟩
  let vTgt : ex2Graph.toSerreGraph.V := if (!dir) then n else n + 1
  let vSrc : ex2Graph.toSerreGraph.V := if dir then n else n + 1
  have h_tgt :
      ex2Graph.toSerreGraph.tgt (⟨(n, dir, copy), hp⟩ : ex2Graph.toSerreGraph.E) = vTgt := by
    cases dir <;> rfl
  have h_src :
      ex2Graph.toSerreGraph.src (⟨(n, dir, copy), hp⟩ : ex2Graph.toSerreGraph.E) = vSrc := by
    cases dir <;> rfl
  simp only [Pi.sub_apply]; rw [h_tgt, h_src, hrepr vTgt, hrepr vSrc]
  change ⌊((if (!dir) then n else n + 1 : ℤ) : ℝ) * 2⁻¹⌋ -
      ⌊((if dir then n else n + 1 : ℤ) : ℝ) * 2⁻¹⌋ =
    (if dir then (if n % 2 = 0 then (0 : Fin 1 → ℤ) else 1)
     else (if n % 2 = 0 then 0 else -1)) 0
  have h1 := hfloor n; have h2 := hfloor (n + 1)
  cases dir <;>
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
    split_ifs <;> simp only [h1, h2, Pi.zero_apply, Pi.one_apply, Pi.neg_apply] <;> omega

private lemma ex2_mag_toQuotE (α₀ : ℝ) (e : ex2Graph.toSerreGraph.E) :
    (ex2MagneticPotential α₀).quotVal (ex2Graph.toQuotE e) =
      let p : ℤ × Bool × Bool :=
        (show { p : ℤ × Bool × Bool // p.2.2 = false ∨ Even p.1 } from e).1
      (if p.2.1 then 1 else -1) *
        (if Even p.1 then (if p.2.2 then Real.pi + α₀ else α₀) else 0) := by
  rw [(ex2MagneticPotential α₀).quotVal_toQuotE]; rfl

/-- Orientation and index witness for the quotient edge $\mathbf{e}_3 = [(1,2)_1]_*$ and its
reverse $\underline{\mathbf{e}_3} = [(2,1)_1]_*$ on `ex2Graph` (Fig. 1b, `main.tex:828–843`):
$\mathbf{e}_3$ runs $v_1 \to v_0$ with edge index $1$, while $\underline{\mathbf{e}_3}$ runs
$v_0 \to v_1$ with edge index $-1$. -/
theorem ex2_e3_orientation :
    ∃ e₃ : ex2Graph.toSerreGraph.E,
      let qe₃ := ex2Graph.toQuotE e₃
      (ex2Graph.quotSrc qe₃ = ex2V1 ∧ ex2Graph.quotTgt qe₃ = ex2V0 ∧
          ex2Graph.quotEdgeIndex qe₃ = 1) ∧
        (ex2Graph.quotSrc (ex2Graph.quotRev qe₃) = ex2V0 ∧
          ex2Graph.quotTgt (ex2Graph.quotRev qe₃) = ex2V1 ∧
          ex2Graph.quotEdgeIndex (ex2Graph.quotRev qe₃) = -1) := by
  let e₃ : ex2Graph.toSerreGraph.E := ⟨(1, true, false), Or.inl rfl⟩
  refine ⟨e₃, ?_⟩
  dsimp only
  have hqe₃ : ex2Graph.toQuotE e₃ = ex2E3 := rfl
  have hi3 : ex2Graph.quotEdgeIndex ex2E3 = 1 := by
    rw [← hqe₃, ex2_idx_toQuotE]; simp [e₃]
  rw [hqe₃]
  refine ⟨⟨ex2_edge_endpoints.2.2.1.1, ex2_edge_endpoints.2.2.1.2, hi3⟩,
    ⟨ex2_edge_endpoints.2.2.2.2.2.1, ex2_edge_endpoints.2.2.2.2.2.2, ?_⟩⟩
  rw [ex2Graph.quotEdgeIndex_quotRev, hi3]

/-- Explicit matrix entries of `ex2Graph.fiberMatrix` (`\er{fado}`). -/
theorem ex2_fiberMatrix_eq (α₀ q₁ : ℝ) (k : Torus 1) :
    let M := ex2Graph.fiberMatrix (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k
    M ex2V0 ex2V0 = 3 ∧ M ex2V0 ex2V1 = -torusChar 1 k ∧
      M ex2V1 ex2V0 = -torusChar (-1) k ∧ M ex2V1 ex2V1 = 3 + (q₁ : ℂ) := by
  dsimp only; have hep := ex2_edge_endpoints
  have hdeg : ∀ v, ex2Graph.quotDegree v = 3 := by
    intro v
    rw [ex2Graph.quotDegree_def, Fintype.card_subtype, Finset.card_filter,
      ← Fintype.sum_equiv ex2QuotEEquiv _ _ fun _ => rfl, Fin.sum_univ_six]
    have hv := ex2QuotVEquiv.apply_symm_apply v
    rcases Fin.exists_fin_two.mp ⟨ex2QuotVEquiv.symm v, rfl⟩ with h0 | h1
    · rw [← hv, h0]; dsimp only [ex2QuotVEquiv, ex2QuotEEquiv]
      simp [hep, ex2V0_ne_ex2V1.symm]
    · rw [← hv, h1]; dsimp only [ex2QuotVEquiv, ex2QuotEEquiv]
      simp [hep, ex2V0_ne_ex2V1]
  let v₀ : ex2Graph.toSerreGraph.V := (0 : ℤ); let v₁ : ex2Graph.toSerreGraph.V := (1 : ℤ)
  have hq0 : (ex2ElectricPotential q₁).quotVal ex2V0 = 0 := by
    change (ex2ElectricPotential q₁).quotVal (ex2Graph.toQuotV v₀) = 0
    rw [(ex2ElectricPotential q₁).quotVal_toQuotV]; rfl
  have hq1 : (ex2ElectricPotential q₁).quotVal ex2V1 = q₁ := by
    change (ex2ElectricPotential q₁).quotVal (ex2Graph.toQuotV v₁) = q₁
    rw [(ex2ElectricPotential q₁).quotVal_toQuotV]; rfl
  have hexp_cancel : Complex.exp (Complex.I * (α₀ : ℂ)) +
      Complex.exp (Complex.I * ((Real.pi + α₀ : ℝ) : ℂ)) = 0 := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]; ring
  let e₁ : ex2Graph.toSerreGraph.E := ⟨(0, true, false), Or.inl rfl⟩
  let e₂ : ex2Graph.toSerreGraph.E := ⟨(0, true, true), Or.inr ⟨0, rfl⟩⟩
  let e₃ : ex2Graph.toSerreGraph.E := ⟨(1, true, false), Or.inl rfl⟩
  have he1 : ex2E1 = ex2Graph.toQuotE e₁ := rfl
  have he2 : ex2E2 = ex2Graph.toQuotE e₂ := rfl
  have he3 : ex2E3 = ex2Graph.toQuotE e₃ := rfl
  have hi1 : ex2Graph.quotEdgeIndex ex2E1 = 0 := by rw [he1, ex2_idx_toQuotE]; simp [e₁]
  have hi2 : ex2Graph.quotEdgeIndex ex2E2 = 0 := by rw [he2, ex2_idx_toQuotE]; simp [e₂]
  have hi3 : ex2Graph.quotEdgeIndex ex2E3 = 1 := by rw [he3, ex2_idx_toQuotE]; simp [e₃]
  have ha1 : (ex2MagneticPotential α₀).quotVal ex2E1 = α₀ := by
    rw [he1, ex2_mag_toQuotE]; simp [e₁]
  have ha2 : (ex2MagneticPotential α₀).quotVal ex2E2 = Real.pi + α₀ := by
    rw [he2, ex2_mag_toQuotE]; simp [e₂]
  have ha3 : (ex2MagneticPotential α₀).quotVal ex2E3 = 0 := by
    rw [he3, ex2_mag_toQuotE]; simp [e₃]
  have hsum_all : ∀ u w : ex2Graph.QuotV,
      (∑ e : {e' : ex2Graph.QuotE // ex2Graph.quotSrc e' = u ∧ ex2Graph.quotTgt e' = w},
        Complex.exp (Complex.I * ((ex2MagneticPotential α₀).quotVal e.1 : ℂ)) *
          torusChar (-ex2Graph.quotEdgeIndex e.1) k) =
      ∑ i : Fin 6,
        if ex2Graph.quotSrc (ex2QuotEEquiv i) = u ∧ ex2Graph.quotTgt (ex2QuotEEquiv i) = w
        then Complex.exp (Complex.I * ((ex2MagneticPotential α₀).quotVal (ex2QuotEEquiv i) : ℂ)) *
          torusChar (-ex2Graph.quotEdgeIndex (ex2QuotEEquiv i)) k else 0 := by
    intro u w
    let g : ex2Graph.QuotE → ℂ := fun e =>
      if ex2Graph.quotSrc e = u ∧ ex2Graph.quotTgt e = w then
        Complex.exp (Complex.I * ((ex2MagneticPotential α₀).quotVal e : ℂ)) *
          torusChar (-ex2Graph.quotEdgeIndex e) k
      else 0
    have hlhs : (∑ e : {e' : ex2Graph.QuotE // ex2Graph.quotSrc e' = u ∧ ex2Graph.quotTgt e' = w},
        Complex.exp (Complex.I * ((ex2MagneticPotential α₀).quotVal e.1 : ℂ)) *
          torusChar (-ex2Graph.quotEdgeIndex e.1) k) = ∑ e : ex2Graph.QuotE, g e := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun e : ex2Graph.QuotE =>
          ex2Graph.quotSrc e = u ∧ ex2Graph.quotTgt e = w) (fun _ => by simp)
        (fun e => Complex.exp (Complex.I * ((ex2MagneticPotential α₀).quotVal e : ℂ)) *
          torusChar (-ex2Graph.quotEdgeIndex e) k), ← Finset.sum_filter]
    rw [hlhs]
    exact (Fintype.sum_equiv ex2QuotEEquiv (fun i => g (ex2QuotEEquiv i)) g fun _ => rfl).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex2Graph.fiberMatrix_apply, ex2Graph.diagPotential_def, hdeg, hq0, hsum_all,
      Fin.sum_univ_six]
    dsimp only [ex2QuotEEquiv]; simp [hep, ex2V0_ne_ex2V1.symm]
  · rw [ex2Graph.fiberMatrix_apply, hsum_all, Fin.sum_univ_six]
    simp only [ex2V0_ne_ex2V1, ↓reduceIte, zero_sub, neg_inj, ex2QuotEEquiv, Equiv.coe_fn_mk, hep,
      ex2V0_ne_ex2V1.symm, and_self, ha1, ha2, ha3, hi1, hi2, hi3,
      ex2Graph.quotEdgeIndex_quotRev, (ex2MagneticPotential α₀).quotVal_quotRev, neg_zero, neg_neg,
      torusChar_zero, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero]
    rw [hexp_cancel, zero_add]
  · rw [ex2Graph.fiberMatrix_apply, hsum_all, Fin.sum_univ_six]
    simp only [ex2V0_ne_ex2V1, ex2V0_ne_ex2V1.symm, and_false, and_true, ↓reduceIte, zero_sub,
      neg_inj, ex2QuotEEquiv, Equiv.coe_fn_mk, hep, ha1, ha2, ha3, hi1, hi2, hi3,
      ex2Graph.quotEdgeIndex_quotRev, (ex2MagneticPotential α₀).quotVal_quotRev, neg_zero,
      torusChar_zero, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_neg, mul_neg, zero_add, add_zero]
    have hneg_cancel : Complex.exp (-(Complex.I * (α₀ : ℂ))) +
        Complex.exp (-(Complex.I * ((Real.pi + α₀ : ℝ) : ℂ))) = 0 := by
      simpa [← Complex.exp_conj, Complex.conj_I] using congrArg (starRingEnd ℂ) hexp_cancel
    rw [add_assoc, hneg_cancel, add_zero]
  · rw [ex2Graph.fiberMatrix_apply, ex2Graph.diagPotential_def, hdeg, hq1, hsum_all,
      Fin.sum_univ_six]
    dsimp only [ex2QuotEEquiv]; simp [hep, ex2V0_ne_ex2V1]

/-- Explicit matrix entries of `ex2Graph.conjFiberMatrix` (`\er{mrSo}`–`\er{mrmL}`). -/
theorem ex2_conjFiberMatrix_eq (α₀ q₁ : ℝ) (k : Torus 1) :
    let M := ex2Graph.conjFiberMatrix (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k
    M ex2V0 ex2V0 = 3 ∧ M ex2V0 ex2V1 = -torusChar (-1) k ∧
      M ex2V1 ex2V0 = -torusChar 1 k ∧ M ex2V1 ex2V1 = 3 + (q₁ : ℂ) := by
  have hm := ex2_fiberMatrix_eq α₀ q₁ k
  simp only [ex2Graph.conjFiberMatrix_eq_transpose, Matrix.transpose_apply]
  exact ⟨hm.1, hm.2.2.1, hm.2.1, hm.2.2.2⟩

/-- The fiber operator $H_\alpha(k)$ of Example `Ex2` depends non-trivially on
$k \in \mathbb{T}^1$. -/
theorem ex2_fiberMatrix_not_const (α₀ q₁ : ℝ) :
    ∃ k₁ k₂ : Torus 1,
      ex2Graph.fiberMatrix (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k₁ ≠
        ex2Graph.fiberMatrix (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k₂ := by
  let k₂ : Torus 1 := fun _ => ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
  refine ⟨0, k₂, fun h => ?_⟩
  have hv := congrArg (fun M => M ex2V0 ex2V1) h
  rw [(ex2_fiberMatrix_eq α₀ q₁ 0).2.1, (ex2_fiberMatrix_eq α₀ q₁ k₂).2.1] at hv
  have htc2 : torusChar (1 : Fin 1 → ℤ) k₂ = -1 := by
    rw [torusChar_def, Fin.prod_univ_one]; simp only [Pi.one_apply, k₂, fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) * (Real.pi : ℂ) /
        (2 * (Real.pi : ℂ)) = -(Real.pi * Complex.I) := by field_simp [hpi]
    push_cast; rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [torusChar_apply_zero, htc2] at hv; norm_num at hv

/-- Sign-convention witness comparing `\er{fado}` (`fiberMatrix`) and `\er{mrSo}`–`\er{mrmL}`
(`conjFiberMatrix`) at $k = \pi / 2$. -/
theorem ex2_fado_vs_mrmL_sign_ne :
    let k : Torus 1 := fun _ => ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
    (ex2Graph.fiberMatrix (ex2MagneticPotential 0) (ex2ElectricPotential 0) k) ex2V0 ex2V1 ≠
      (ex2Graph.conjFiberMatrix (ex2MagneticPotential 0) (ex2ElectricPotential 0) k)
        ex2V0 ex2V1 := by
  dsimp only; let k : Torus 1 := fun _ => ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
  rw [(ex2_fiberMatrix_eq 0 0 k).2.1, (ex2_conjFiberMatrix_eq 0 0 k).2.1]
  have htc : torusChar (1 : Fin 1 → ℤ) k = -Complex.I := by
    rw [torusChar_def, Fin.prod_univ_one]; simp only [Pi.one_apply, k, fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) *
        ((Real.pi : ℂ) / 2) / (2 * (Real.pi : ℂ)) = -(Real.pi / 2 * Complex.I) := by
      field_simp [hpi]
    push_cast; rw [hexp, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have htc_neg : torusChar (-1 : Fin 1 → ℤ) k = Complex.I := by rw [torusChar_neg, htc]; simp
  rw [htc, htc_neg, neg_neg]
  intro h; have him := congrArg Complex.im h; simp at him; linarith

private lemma ex2_spectrum_eq (α₀ q₁ : ℝ) (k : Torus 1) :
    spectrum ℝ (ex2Graph.fiberMatrix (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k) =
      ({3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)),
        3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4))} : Set ℝ) := by
  set M := ex2Graph.fiberMatrix (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k
  have hm := ex2_fiberMatrix_eq α₀ q₁ k
  have hzz : torusChar (-1 : Fin 1 → ℤ) k * torusChar 1 k = 1 := by
    rw [← torusChar_add, neg_add_cancel, torusChar_zero]
  set l₁ := 3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4))
  set l₂ := 3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4))
  have hsq : Real.sqrt (q₁ ^ 2 + 4) ^ 2 = q₁ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  ext l; set B := algebraMap ℝ (Matrix ex2Graph.QuotV ex2Graph.QuotV ℂ) l - M
  have hdet : B.det = (((l - l₁) * (l - l₂) : ℝ) : ℂ) := by
    rw [← Matrix.det_reindex_self ex2QuotVEquiv.symm B, Matrix.det_fin_two]
    dsimp only [B, M, ex2QuotVEquiv]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.sub_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, one_ne_zero,
      ↓reduceIte, ex2V0_ne_ex2V1, ex2V0_ne_ex2V1.symm, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    have hquad : ((l : ℂ) - 3) * ((l : ℂ) - (3 + (q₁ : ℂ))) - 1 =
        (((l - l₁) * (l - l₂) : ℝ) : ℂ) := by
      have hr : (l - 3) * (l - (3 + q₁)) - 1 = (l - l₁) * (l - l₂) := by
        dsimp only [l₁, l₂]; nlinarith [hsq]
      exact_mod_cast hr
    calc ((l : ℂ) - 3) * ((l : ℂ) - (3 + (q₁ : ℂ))) -
          (0 - -torusChar 1 k) * (0 - -torusChar (-1) k) =
        ((l : ℂ) - 3) * ((l : ℂ) - (3 + (q₁ : ℂ))) - torusChar (-1) k * torusChar 1 k := by ring
      _ = (((l - l₁) * (l - l₂) : ℝ) : ℂ) := by rw [hzz, hquad]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
  simp only [ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, sub_eq_zero, not_not,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The a.c. spectrum of the magnetic Schrödinger operator in Example `Ex2` is empty
(`\lb{Ex2}`). -/
theorem ex2_acSpectrum_eq_empty (α₀ q₁ : ℝ) :
    ex2Graph.acSpectrum (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) = ∅ := by
  rw [ex2Graph.acSpectrum_eq_empty_iff]; intro j; rw [ex2Graph.isFlatBand_iff]; intro k₁ k₂
  have hcard : Fintype.card ex2Graph.QuotV = 2 := by
    rw [← Fintype.card_congr ex2QuotVEquiv, Fintype.card_fin]
  let l₁ := 3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4))
  let l₂ := 3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4))
  have hlt : l₁ < l₂ := by
    have hpos : 0 < Real.sqrt (q₁ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [l₁, l₂]; linarith
  have hband_eq : ∀ k,
      ex2Graph.bandFun (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) ⟨0, by omega⟩ k = l₁ ∧
      ex2Graph.bandFun (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) ⟨1, by omega⟩ k =
        l₂ := by
    intro k
    have hHerm :=
      ex2Graph.isHermitian_fiberMatrix (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k
    have hsp := ex2_spectrum_eq α₀ q₁ k; rw [hHerm.spectrum_real_eq_range_eigenvalues] at hsp
    have hmem : ∀ j', ex2Graph.bandFun (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) j' k ∈
        ({l₁, l₂} : Set ℝ) := by
      intro j'; rw [← hsp]
      refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ex2Graph.QuotV))) j'.rev, ?_⟩
      simp [Matrix.IsHermitian.eigenvalues, ex2Graph.bandFun_def]
    have hsurj : ∀ r ∈ ({l₁, l₂} : Set ℝ), ∃ jw,
        ex2Graph.bandFun (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) jw k = r := by
      intro r hr; rw [← hsp] at hr; obtain ⟨w, rfl⟩ := hr
      let jw : Fin (Fintype.card ex2Graph.QuotV) :=
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ex2Graph.QuotV))).symm w).rev
      exact ⟨jw, by simp [Matrix.IsHermitian.eigenvalues, ex2Graph.bandFun_def, jw]⟩
    obtain ⟨j1, hj1⟩ := hsurj l₁ (Or.inl rfl); obtain ⟨j2, hj2⟩ := hsurj l₂ (Or.inr rfl)
    have hle1 : ex2Graph.bandFun (ex2MagneticPotential α₀) (ex2ElectricPotential q₁)
        ⟨0, by omega⟩ k ≤ l₁ := by rw [← hj1]; exact ex2Graph.bandFun_monotone _ _ k (Fin.zero_le _)
    have hj2_lt : j2.val < 2 := by rw [← hcard]; exact Fin.isLt j2
    have hge2 : l₂ ≤ ex2Graph.bandFun (ex2MagneticPotential α₀) (ex2ElectricPotential q₁)
        ⟨1, by omega⟩ k := by
      rw [← hj2]; exact ex2Graph.bandFun_monotone _ _ k (by simp only [Fin.le_def]; omega)
    refine ⟨?_, ?_⟩
    · rcases hmem ⟨0, by omega⟩ with h0 | h0
      · exact h0
      · rw [Set.mem_singleton_iff] at h0; linarith
    · rcases hmem ⟨1, by omega⟩ with h1 | h1
      · linarith
      · exact Set.mem_singleton_iff.mp h1
  have hj_bound : j.val < 2 := by rw [← hcard]; exact j.isLt
  interval_cases hjv : j.val
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hjv; rw [hj0, (hband_eq k₁).1, (hband_eq k₂).1]
  · have hj1 : j = ⟨1, by omega⟩ := Fin.ext hjv; rw [hj1, (hband_eq k₁).2, (hband_eq k₂).2]

/-- The flat spectrum of the magnetic Schrödinger operator in Example `Ex2` equals
$\{3 + \frac{1}{2}(q_1 \pm \sqrt{q_1^2 + 4})\}$ (`\er{fsE1}`). -/
theorem ex2_flatSpectrum_eq (α₀ q₁ : ℝ) :
    ex2Graph.flatSpectrum (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) =
      {3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)),
       3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4))} := by
  rw [ex2Graph.flatSpectrum_eq_iUnion_of_acSpectrum_eq_empty
    (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) (ex2_acSpectrum_eq_empty α₀ q₁)]
  simp_rw [ex2_spectrum_eq α₀ q₁]; exact Set.iUnion_const _

/-- The full spectrum of the magnetic Schrödinger operator $H_\alpha$ in Example `Ex2` equals
$\{3 + \frac{1}{2}(q_1 \pm \sqrt{q_1^2 + 4})\}$ (`\er{fsE1}`, `\er{spec}`). -/
theorem ex2_spectrum_magSchrodingerOp_eq (α₀ q₁ : ℝ) :
    spectrum ℂ (ex2Graph.magSchrodingerOp (ex2MagneticPotential α₀) (ex2ElectricPotential q₁)) =
      ((↑) : ℝ → ℂ) ''
        {3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)),
         3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4))} := by
  rw [ex2Graph.spectrum_magSchrodingerOp_eq (ex2MagneticPotential α₀) (ex2ElectricPotential q₁)]
  simp_rw [ex2_spectrum_eq α₀ q₁]
  rw [Set.iUnion_const]

/-- Both eigenvalues $\lambda_1, \lambda_2$ in Example `Ex2` have infinite multiplicity for
$H_\alpha$ on $\ell^2(\mathcal{V})$ and are eigenvalues of every fiber operator $H_\alpha(k)$,
instantiating `flatSpectrum_eq_infiniteMultiplicity_eigenvalues` and `lemma_Lfbs` (`1 ≤ 1`) on
`ex2Graph`. -/
theorem ex2_infiniteMultiplicity_witness (α₀ q₁ : ℝ) :
    ¬ FiniteDimensional ℂ
        (Module.End.eigenspace
          (ex2Graph.magSchrodingerOp (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) :
            Module.End ℂ ex2Graph.L2Vertex)
          ((3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)) : ℝ) : ℂ)) ∧
      ¬ FiniteDimensional ℂ
        (Module.End.eigenspace
          (ex2Graph.magSchrodingerOp (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) :
            Module.End ℂ ex2Graph.L2Vertex)
          ((3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4)) : ℝ) : ℂ)) ∧
      (∀ k : Torus 1, ∃ v : ex2Graph.FiberSpace, v ≠ 0 ∧
        ex2Graph.fiberOp (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k v =
          ((3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)) : ℝ) : ℂ) • v) ∧
      (∀ k : Torus 1, ∃ v : ex2Graph.FiberSpace, v ≠ 0 ∧
        ex2Graph.fiberOp (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) k v =
          ((3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4)) : ℝ) : ℂ) • v) := by
  have hflat :
      ex2Graph.flatSpectrum (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) =
        {lam : ℝ |
          ¬ FiniteDimensional ℂ
            (Module.End.eigenspace
              (ex2Graph.magSchrodingerOp (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) :
                Module.End ℂ ex2Graph.L2Vertex) (lam : ℂ))} :=
    ex2Graph.flatSpectrum_eq_infiniteMultiplicity_eigenvalues le_rfl
      (ex2MagneticPotential α₀) (ex2ElectricPotential q₁)
  rw [ex2_flatSpectrum_eq α₀ q₁] at hflat
  have hl₁ :
      ¬ FiniteDimensional ℂ
        (Module.End.eigenspace
          (ex2Graph.magSchrodingerOp (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) :
            Module.End ℂ ex2Graph.L2Vertex)
          ((3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)) : ℝ) : ℂ)) := by
    have hmem : 3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)) ∈
        ({3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)),
          3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4))} : Set ℝ) :=
      Or.inl rfl
    rwa [hflat, Set.mem_ofPred_eq] at hmem
  have hl₂ :
      ¬ FiniteDimensional ℂ
        (Module.End.eigenspace
          (ex2Graph.magSchrodingerOp (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) :
            Module.End ℂ ex2Graph.L2Vertex)
          ((3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4)) : ℝ) : ℂ)) := by
    have hmem : 3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4)) ∈
        ({3 + (1 / 2 : ℝ) * (q₁ - Real.sqrt (q₁ ^ 2 + 4)),
          3 + (1 / 2 : ℝ) * (q₁ + Real.sqrt (q₁ ^ 2 + 4))} : Set ℝ) :=
      Or.inr rfl
    rwa [hflat, Set.mem_ofPred_eq] at hmem
  exact ⟨hl₁, hl₂,
    (ex2Graph.lemma_Lfbs le_rfl (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) _).mp hl₁,
    (ex2Graph.lemma_Lfbs le_rfl (ex2MagneticPotential α₀) (ex2ElectricPotential q₁) _).mp hl₂⟩

/-- Non-degenerate joint-hypothesis witness on `ex2Graph` (`d = 1`, `#\mathcal{V}_* = 2`,
nonzero electric and magnetic potentials), instantiating `first_band_nondegenerate_zero_magnetic`,
`acSpectrum_zero_magnetic_nonempty`, and `theorem_Tfmp`. -/
theorem ex2_joint_witness :
    1 ≤ (1 : ℕ) ∧ Fintype.card ex2Graph.QuotV = 2 ∧
      ¬ ex2Graph.IsFlatBand 0 (ex2ElectricPotential 1) ⟨0, Fintype.card_pos⟩ ∧
      ex2Graph.acSpectrum 0 (ex2ElectricPotential 1) ≠ ∅ ∧
      {t ∈ Set.Icc (0 : ℝ) 1 |
        ex2Graph.acSpectrum (t • ex2MagneticPotential (Real.pi / 3))
          (ex2ElectricPotential 1) = ∅}.Finite :=
  ⟨le_rfl,
   by rw [← Fintype.card_congr ex2QuotVEquiv, Fintype.card_fin],
   ex2Graph.first_band_nondegenerate_zero_magnetic le_rfl (ex2ElectricPotential 1),
   ex2Graph.acSpectrum_zero_magnetic_nonempty le_rfl (ex2ElectricPotential 1),
   ex2Graph.theorem_Tfmp le_rfl (ex2MagneticPotential (Real.pi / 3)) (ex2ElectricPotential 1)⟩

end Example2

end Papers.arxiv_2101_05571
