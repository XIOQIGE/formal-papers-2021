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

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2101_05571.PeriodicGraph

/-!
# Magnetic Schrödinger Operators on Periodic Graphs and Fiber Operators

This module defines $\Gamma$-periodic magnetic vector potentials $\alpha$ and electric
potentials $Q$, the magnetic Schrödinger operator $H_\alpha = \Delta_\alpha + Q$ on
$\ell^2(\mathcal{V})$, the quasimomentum torus $\mathbb{T}^d = \mathbb{R}^d / (2\pi\mathbb{Z})^d$,
the fiber operators $H_\alpha(k)$ on $\ell^2(\mathcal{V}_*)$, their ordered band functions
$\lambda_{\alpha, 1}(k) \le \cdots \le \lambda_{\alpha, \nu}(k)$, and the spectral decomposition
$\sigma(H_\alpha) = \sigma_{\mathrm{ac}}(H_\alpha) \cup \sigma_{\mathrm{fb}}(H_\alpha)$.

## Main declarations

* `Papers.arxiv_2101_05571.MagneticPotential`: $\Gamma$-periodic magnetic vector potential
  $\alpha : \mathcal{A} \to \mathbb{R}$ with $\alpha(\underline{\mathbf{e}}) = -\alpha(\mathbf{e})$.
* `Papers.arxiv_2101_05571.ElectricPotential`: $\Gamma$-periodic real electric potential
  $Q : \mathcal{V} \to \mathbb{R}$.
* `Papers.arxiv_2101_05571.PeriodicGraph.magSchrodingerApply`: pointwise action of
  $H_\alpha = \Delta_\alpha + Q$ on $\mathcal{V} \to \mathbb{C}$.
* `Papers.arxiv_2101_05571.Torus`: quasimomentum torus $\mathbb{T}^d$.
* `Papers.arxiv_2101_05571.PeriodicGraph.fiberMatrix`: Hermitian fiber matrix $H_\alpha(k)$ on
  $\ell^2(\mathcal{V}_*)$.
* `Papers.arxiv_2101_05571.PeriodicGraph.bandFun`: non-decreasing band functions
  $\lambda_{\alpha, j}(k)$.
* `Papers.arxiv_2101_05571.PeriodicGraph.acSpectrum`: union of non-degenerate spectral bands
  $\sigma_{\mathrm{ac}}(H_\alpha)$.

## Source correspondence

* `main.tex`, Subsections 1.1–1.2 (`\er{SOH1}`–`\er{eq.3.1}`) and
  Subsection 2.3 (`\er{Hvt'}`–`\er{mrmL}`).

## Formalization notes

* In `main.tex`, `\er{fado}` writes $e^{+i(\alpha(\mathbf{e}) +
  \langle\tau(\mathbf{e}), k\rangle)}$ whereas `\er{mrSo}`–`\er{mrmL}` writes
  $e^{-i(\alpha(\mathbf{e}) + \langle\tau(\mathbf{e}), k\rangle)}$, which is the complex conjugate
  (transpose) Hermitian matrix sharing identical eigenvalues and power traces. Both
  `fiberMatrix` and `conjFiberMatrix` are formalized and proved isospectral.
-/

public section

namespace Papers.arxiv_2101_05571

universe u v

/-- A $\Gamma$-periodic magnetic vector potential $\alpha : \mathcal{A} \to \mathbb{R}$
satisfying $\alpha(\underline{\mathbf{e}}) = -\alpha(\mathbf{e})$. -/
@[ext]
structure MagneticPotential {d : ℕ} (G : PeriodicGraph.{u, v} d) where
  /-- Value $\alpha(\mathbf{e}) \in \mathbb{R}$ on each oriented edge. -/
  val : G.toSerreGraph.E → ℝ
  /-- Antisymmetry under edge reversal: $\alpha(\underline{\mathbf{e}}) = -\alpha(\mathbf{e})$. -/
  rev_neg : ∀ e, val (G.toSerreGraph.rev e) = -val e
  /-- Periodicity under lattice shifts: $\alpha(\mathbf{e} + a) = \alpha(\mathbf{e})$. -/
  eTrans_eq : ∀ m e, val (G.eTrans m e) = val e

namespace MagneticPotential

variable {d : ℕ} {G : PeriodicGraph.{u, v} d}

/-- The zero magnetic potential $\alpha = 0$. -/
def zero (G : PeriodicGraph.{u, v} d) : MagneticPotential G where
  val _ := 0
  rev_neg _ := neg_zero.symm
  eTrans_eq _ _ := rfl

instance : Zero (MagneticPotential G) := ⟨zero G⟩

@[simp]
theorem zero_val (e : G.toSerreGraph.E) : (0 : MagneticPotential G).val e = 0 := by
  change (zero G).val e = 0
  rfl

/-- Scalar multiple $t\alpha$ of a magnetic potential by a coupling constant $t \in \mathbb{R}$. -/
def smul (t : ℝ) (α : MagneticPotential G) : MagneticPotential G where
  val e := t * α.val e
  rev_neg e := by rw [α.rev_neg, mul_neg]
  eTrans_eq m e := by rw [α.eTrans_eq]

instance : SMul ℝ (MagneticPotential G) := ⟨smul⟩

@[simp]
theorem smul_val (t : ℝ) (α : MagneticPotential G) (e : G.toSerreGraph.E) :
    (t • α).val e = t * α.val e := by
  simp [HSMul.hSMul, SMul.smul, smul]

/-- Induced magnetic potential $\alpha(\mathbf{e}_*)$ on oriented edges of the fundamental
graph $\mathcal{G}_*$. -/
def quotVal (α : MagneticPotential G) : G.QuotE → ℝ :=
  Quotient.lift α.val fun _ _ ⟨m, hm⟩ => by
    rw [← hm, α.eTrans_eq]

@[simp]
theorem quotVal_toQuotE (α : MagneticPotential G) (e : G.toSerreGraph.E) :
    α.quotVal (G.toQuotE e) = α.val e := by
  dsimp only [quotVal]
  exact Quotient.lift_mk _ _ e

@[simp]
theorem quotVal_quotRev (α : MagneticPotential G) (e : G.QuotE) :
    α.quotVal (G.quotRev e) = -α.quotVal e := by
  induction e using Quotient.inductionOn with
  | h e =>
    change α.quotVal (G.quotRev (G.toQuotE e)) = -α.quotVal (G.toQuotE e)
    rw [G.quotRev_toQuotE, quotVal_toQuotE, quotVal_toQuotE, α.rev_neg]

@[simp]
theorem zero_quotVal (e : G.QuotE) : (0 : MagneticPotential G).quotVal e = 0 := by
  induction e using Quotient.inductionOn with
  | h e =>
    change (0 : MagneticPotential G).quotVal (G.toQuotE e) = 0
    simp

@[simp]
theorem smul_quotVal (t : ℝ) (α : MagneticPotential G) (e : G.QuotE) :
    (t • α).quotVal e = t * α.quotVal e := by
  induction e using Quotient.inductionOn with
  | h e =>
    change (t • α).quotVal (G.toQuotE e) = t * α.quotVal (G.toQuotE e)
    simp

end MagneticPotential

/-- A $\Gamma$-periodic real electric potential $Q : \mathcal{V} \to \mathbb{R}$. -/
@[ext]
structure ElectricPotential {d : ℕ} (G : PeriodicGraph.{u, v} d) where
  /-- Value $Q(v) \in \mathbb{R}$ at each vertex. -/
  val : G.toSerreGraph.V → ℝ
  /-- Periodicity under lattice shifts: $Q(v + a) = Q(v)$. -/
  vTrans_eq : ∀ m w, val (G.vTrans m w) = val w

namespace ElectricPotential

variable {d : ℕ} {G : PeriodicGraph.{u, v} d}

/-- Induced electric potential $Q(v_*)$ on vertices of the fundamental graph $\mathcal{G}_*$. -/
def quotVal (Q : ElectricPotential G) : G.QuotV → ℝ :=
  Quotient.lift Q.val fun _ _ ⟨m, hm⟩ => by
    rw [← hm, Q.vTrans_eq]

@[simp]
theorem quotVal_toQuotV (Q : ElectricPotential G) (w : G.toSerreGraph.V) :
    Q.quotVal (G.toQuotV w) = Q.val w := by
  dsimp only [quotVal]
  exact Quotient.lift_mk _ _ w

end ElectricPotential

/-- Positivity witness for the period $2\pi$ of the quasimomentum circle. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The quasimomentum torus $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$. -/
abbrev Torus (d : ℕ) : Type := Fin d → AddCircle (2 * Real.pi)

/-- Normalized Haar probability measure $\frac{dk}{(2\pi)^d}$ on $\mathbb{T}^d$. -/
noncomputable def torusMeasure (d : ℕ) : MeasureTheory.Measure (Torus d) :=
  MeasureTheory.Measure.pi fun _ => AddCircle.haarAddCircle

theorem torusMeasure_def (d : ℕ) :
    torusMeasure d = MeasureTheory.Measure.pi fun _ : Fin d => AddCircle.haarAddCircle := by
  rw [torusMeasure]

instance instIsProbabilityMeasureTorus (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (torusMeasure d) := by
  unfold torusMeasure
  infer_instance

/-- Fourier character $e^{-i\langle m, k \rangle}$ on $\mathbb{T}^d$ for $m \in \mathbb{Z}^d$. -/
noncomputable def torusChar {d : ℕ} (m : Fin d → ℤ) (k : Torus d) : ℂ :=
  ∏ s : Fin d, @fourier (2 * Real.pi) (-m s) (k s)

theorem torusChar_def {d : ℕ} (m : Fin d → ℤ) (k : Torus d) :
    torusChar m k = ∏ s : Fin d, @fourier (2 * Real.pi) (-m s) (k s) := by
  rw [torusChar]

@[simp]
theorem torusChar_zero {d : ℕ} (k : Torus d) : torusChar 0 k = 1 := by
  simp [torusChar]

theorem torusChar_add {d : ℕ} (m n : Fin d → ℤ) (k : Torus d) :
    torusChar (m + n) k = torusChar m k * torusChar n k := by
  simp only [torusChar, Pi.add_apply, neg_add, fourier_add, Finset.prod_mul_distrib]

theorem torusChar_neg {d : ℕ} (m : Fin d → ℤ) (k : Torus d) :
    torusChar (-m) k = starRingEnd ℂ (torusChar m k) := by
  simp only [torusChar, Pi.neg_apply, neg_neg, ← fourier_neg, map_prod]

theorem continuous_torusChar {d : ℕ} (m : Fin d → ℤ) : Continuous (torusChar m) := by
  unfold torusChar
  fun_prop

theorem norm_torusChar {d : ℕ} (m : Fin d → ℤ) (k : Torus d) : ‖torusChar m k‖ = 1 := by
  simp [torusChar, fourier_apply]

namespace PeriodicGraph

variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

/-- The Hilbert space $\ell^2(\mathcal{V})$ of square-summable functions
$\mathcal{V} \to \mathbb{C}$. -/
abbrev L2Vertex : Type u := lp (fun _ : G.toSerreGraph.V => ℂ) 2

/-- The finite-dimensional fiber Hilbert space $\ell^2(\mathcal{V}_*) \cong \mathbb{C}^\nu$. -/
abbrev FiberSpace : Type u := EuclideanSpace ℂ G.QuotV

/-- Pointwise action of the magnetic Schrödinger operator $H_\alpha = \Delta_\alpha + Q$ on
functions $f : \mathcal{V} \to \mathbb{C}$. -/
noncomputable def magSchrodingerApply (α : MagneticPotential G) (Q : ElectricPotential G)
    (f : G.toSerreGraph.V → ℂ) (w : G.toSerreGraph.V) : ℂ :=
  let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
  (∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
      (f w - Complex.exp (Complex.I * (α.val d₀.1 : ℂ)) * f (G.toSerreGraph.tgt d₀.1))) +
    (Q.val w : ℂ) * f w

theorem magSchrodingerApply_def (α : MagneticPotential G) (Q : ElectricPotential G)
    (f : G.toSerreGraph.V → ℂ) (w : G.toSerreGraph.V) :
    G.magSchrodingerApply α Q f w =
      (let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
       ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
         (f w - Complex.exp (Complex.I * (α.val d₀.1 : ℂ)) * f (G.toSerreGraph.tgt d₀.1))) +
      (Q.val w : ℂ) * f w := by
  rw [magSchrodingerApply]

/-- Effective diagonal potential $q_v = \kappa_v + Q(v)$ on the fundamental graph
$\mathcal{G}_*$. -/
noncomputable def diagPotential (Q : ElectricPotential G) (w : QuotV G) : ℝ :=
  (G.quotDegree w : ℝ) + Q.quotVal w

theorem diagPotential_def (Q : ElectricPotential G) (w : QuotV G) :
    G.diagPotential Q w = (G.quotDegree w : ℝ) + Q.quotVal w := by
  rw [diagPotential]

/-- Matrix of the fiber magnetic Schrödinger operator $H_\alpha(k) = \Delta_\alpha(k) + Q$ in the
standard orthonormal basis of $\ell^2(\mathcal{V}_*)$, matching `\er{Hvt'}`–`\er{fado}`. -/
noncomputable def fiberMatrix (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) : Matrix G.QuotV G.QuotV ℂ :=
  fun u w =>
    (if u = w then (G.diagPotential Q u : ℂ) else 0) -
      ∑ e : {e' : QuotE G // G.quotSrc e' = u ∧ G.quotTgt e' = w},
        Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (-G.quotEdgeIndex e.1) k

theorem fiberMatrix_apply (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) (u w : QuotV G) :
    G.fiberMatrix α Q k u w =
      (if u = w then (G.diagPotential Q u : ℂ) else 0) -
        ∑ e : {e' : QuotE G // G.quotSrc e' = u ∧ G.quotTgt e' = w},
          Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (-G.quotEdgeIndex e.1) k := by
  rw [fiberMatrix]

/-- Conjugate/transpose fiber matrix $q - A_\alpha(k)$ written in `\er{mrSo}`–`\er{mrmL}` with
$e^{-i(\alpha(\mathbf{e}) + \langle \tau(\mathbf{e}), k \rangle)}$. -/
noncomputable def conjFiberMatrix (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) : Matrix G.QuotV G.QuotV ℂ :=
  fun u w =>
    (if u = w then (G.diagPotential Q u : ℂ) else 0) -
      ∑ e : {e' : QuotE G // G.quotSrc e' = u ∧ G.quotTgt e' = w},
        Complex.exp (-Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (G.quotEdgeIndex e.1) k

theorem conjFiberMatrix_apply (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) (u w : QuotV G) :
    G.conjFiberMatrix α Q k u w =
      (if u = w then (G.diagPotential Q u : ℂ) else 0) -
        ∑ e : {e' : QuotE G // G.quotSrc e' = u ∧ G.quotTgt e' = w},
          Complex.exp (-Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (G.quotEdgeIndex e.1) k := by
  rw [conjFiberMatrix]

private theorem quotSrc_quotRev_eq {e : QuotE G} {w : QuotV G} (htgt : G.quotTgt e = w) :
    G.quotSrc (G.quotRev e) = w := by
  induction e using Quotient.inductionOn with
  | h e₀ =>
    change G.quotSrc (G.quotRev (G.toQuotE e₀)) = w
    rw [G.quotRev_toQuotE, G.quotSrc_toQuotE, TauCeti.SerreGraph.src_rev]
    exact htgt

private theorem quotTgt_quotRev_eq {e : QuotE G} {u : QuotV G} (hsrc : G.quotSrc e = u) :
    G.quotTgt (G.quotRev e) = u := by
  induction e using Quotient.inductionOn with
  | h e₀ =>
    change G.quotTgt (G.quotRev (G.toQuotE e₀)) = u
    rw [G.quotRev_toQuotE, G.quotTgt_toQuotE, TauCeti.SerreGraph.tgt_rev]
    exact hsrc

/-- Equivalence reversing oriented edges between $u$ and $w$ in $\mathcal{G}_*$. -/
def quotEdgeBetweenEquiv (u w : QuotV G) :
    {e' : QuotE G // G.quotSrc e' = u ∧ G.quotTgt e' = w} ≃
      {e' : QuotE G // G.quotSrc e' = w ∧ G.quotTgt e' = u} where
  toFun e := ⟨G.quotRev e.1, ⟨quotSrc_quotRev_eq G e.2.2, quotTgt_quotRev_eq G e.2.1⟩⟩
  invFun e := ⟨G.quotRev e.1, ⟨quotSrc_quotRev_eq G e.2.2, quotTgt_quotRev_eq G e.2.1⟩⟩
  left_inv e := Subtype.ext (G.quotRev_quotRev e.1)
  right_inv e := Subtype.ext (G.quotRev_quotRev e.1)

@[simp]
theorem quotEdgeBetweenEquiv_apply_val (u w : QuotV G)
    (e : {e' : QuotE G // G.quotSrc e' = u ∧ G.quotTgt e' = w}) :
    (G.quotEdgeBetweenEquiv u w e).1 = G.quotRev e.1 := by
  simp [quotEdgeBetweenEquiv]

theorem conjFiberMatrix_eq_transpose (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) :
    G.conjFiberMatrix α Q k = Matrix.transpose (G.fiberMatrix α Q k) := by
  ext u w
  simp only [conjFiberMatrix, fiberMatrix, Matrix.transpose_apply]
  congr 1
  · split_ifs with h1 h2 h2
    · subst h1
      rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  · refine Fintype.sum_equiv (G.quotEdgeBetweenEquiv u w) _ _ fun e => ?_
    simp only [quotEdgeBetweenEquiv_apply_val, α.quotVal_quotRev, G.quotEdgeIndex_quotRev,
      neg_neg, Complex.ofReal_neg, mul_neg, neg_mul]

/-- The fiber matrix $H_\alpha(k)$ is Hermitian for every quasimomentum $k \in \mathbb{T}^d$. -/
theorem isHermitian_fiberMatrix (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) :
    (G.fiberMatrix α Q k).IsHermitian := by
  ext u w
  simp only [Matrix.conjTranspose_apply, fiberMatrix, star_sub]
  congr 1
  · split_ifs with h1 h2 h2
    · subst h1
      simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  · rw [star_sum]
    refine Fintype.sum_equiv (G.quotEdgeBetweenEquiv w u) _ _ fun e => ?_
    simp only [quotEdgeBetweenEquiv_apply_val, α.quotVal_quotRev, G.quotEdgeIndex_quotRev,
      Complex.ofReal_neg, mul_neg, torusChar_neg, Complex.star_def, map_mul, ← Complex.exp_conj,
      Complex.conj_I, neg_mul, Complex.conj_ofReal]

theorem isHermitian_conjFiberMatrix (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) :
    (G.conjFiberMatrix α Q k).IsHermitian := by
  rw [G.conjFiberMatrix_eq_transpose]
  exact (G.isHermitian_fiberMatrix α Q k).transpose

theorem conjFiberMatrix_charpoly (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) :
    (G.conjFiberMatrix α Q k).charpoly = (G.fiberMatrix α Q k).charpoly := by
  rw [G.conjFiberMatrix_eq_transpose, Matrix.charpoly_transpose]

theorem conjFiberMatrix_trace_pow (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) (n : ℕ) :
    ((G.conjFiberMatrix α Q k) ^ n).trace = ((G.fiberMatrix α Q k) ^ n).trace := by
  rw [G.conjFiberMatrix_eq_transpose, ← Matrix.transpose_pow, Matrix.trace_transpose]

/-- The fiber operator $H_\alpha(k) : \ell^2(\mathcal{V}_*) \to \ell^2(\mathcal{V}_*)$ as a
continuous linear map. -/
noncomputable def fiberOp (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) : FiberSpace G →L[ℂ] FiberSpace G :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (G.fiberMatrix α Q k))

@[simp]
theorem fiberOp_apply (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) (f : FiberSpace G) :
    G.fiberOp α Q k f = Matrix.toEuclideanLin (G.fiberMatrix α Q k) f := by
  rw [fiberOp]
  rfl

/-- Total magnetic flux $\alpha(\mathbf{p}) = \sum_{\mathbf{e} \in \mathbf{p}} \alpha(\mathbf{e})$
of a walk in the fundamental graph $\mathcal{G}_*$. -/
def quotWalkFlux (α : MagneticPotential G) (es : List (QuotE G)) : ℝ :=
  (es.map α.quotVal).sum

theorem quotWalkFlux_def (α : MagneticPotential G) (es : List (QuotE G)) :
    G.quotWalkFlux α es = (es.map α.quotVal).sum := by
  rw [quotWalkFlux]

@[simp]
theorem quotWalkFlux_nil (α : MagneticPotential G) : G.quotWalkFlux α [] = 0 := by
  simp [quotWalkFlux]

@[simp]
theorem quotWalkFlux_cons (α : MagneticPotential G) (e : QuotE G) (es : List (QuotE G)) :
    G.quotWalkFlux α (e :: es) = α.quotVal e + G.quotWalkFlux α es := by
  simp [quotWalkFlux]

@[simp]
theorem quotWalkFlux_append (α : MagneticPotential G) (es₁ es₂ : List (QuotE G)) :
    G.quotWalkFlux α (es₁ ++ es₂) = G.quotWalkFlux α es₁ + G.quotWalkFlux α es₂ := by
  simp [quotWalkFlux]

/-- Reversing a walk negates its magnetic flux: $\alpha(\underline{\mathbf{p}}) =
-\alpha(\mathbf{p})$. -/
@[simp]
theorem quotWalkFlux_rev (α : MagneticPotential G) (es : List (QuotE G)) :
    G.quotWalkFlux α (G.quotWalkRev es) = -G.quotWalkFlux α es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [G.quotWalkRev_cons, quotWalkFlux_append, ih, quotWalkFlux_cons, quotWalkFlux_cons,
      quotWalkFlux_nil, add_zero, α.quotVal_quotRev]
    ring

/-- Non-decreasing band functions $\lambda_{\alpha, 1}(k) \le \lambda_{\alpha, 2}(k) \le \cdots \le
\lambda_{\alpha, \nu}(k)$ of the fiber operator $H_\alpha(k)$ (`\er{eq.3}`). -/
noncomputable def bandFun (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) (k : Torus d) : ℝ :=
  (G.isHermitian_fiberMatrix α Q k).eigenvalues₀ j.rev

theorem bandFun_def (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) (k : Torus d) :
    G.bandFun α Q j k = (G.isHermitian_fiberMatrix α Q k).eigenvalues₀ j.rev := by
  rw [bandFun]

theorem bandFun_monotone (α : MagneticPotential G) (Q : ElectricPotential G) (k : Torus d) :
    Monotone (fun j => G.bandFun α Q j k) := by
  intro i j hij
  exact (G.isHermitian_fiberMatrix α Q k).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- The $j$-th spectral band $\sigma_j(H_\alpha) = \lambda_{\alpha, j}(\mathbb{T}^d)$
(`\er{ban.1}`). -/
noncomputable def spectralBand (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) : Set ℝ :=
  Set.range (G.bandFun α Q j)

theorem spectralBand_def (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) :
    G.spectralBand α Q j = Set.range (G.bandFun α Q j) := by
  rw [spectralBand]

/-- A spectral band $\sigma_j(H_\alpha)$ is *flat* (degenerate) if $\lambda_{\alpha, j}(k)$ is
constant on $\mathbb{T}^d$. -/
def IsFlatBand (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) : Prop :=
  ∀ k₁ k₂ : Torus d, G.bandFun α Q j k₁ = G.bandFun α Q j k₂

theorem isFlatBand_iff (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) :
    G.IsFlatBand α Q j ↔ ∀ k₁ k₂ : Torus d, G.bandFun α Q j k₁ = G.bandFun α Q j k₂ :=
  Iff.rfl

/-- The eigenvalue multiset of the fiber operator $H_\alpha(k)$ counted with multiplicity. -/
noncomputable def eigMultiset (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) : Multiset ℝ :=
  Finset.univ.val.map (G.isHermitian_fiberMatrix α Q k).eigenvalues

theorem eigMultiset_def (α : MagneticPotential G) (Q : ElectricPotential G) (k : Torus d) :
    G.eigMultiset α Q k =
      Finset.univ.val.map (G.isHermitian_fiberMatrix α Q k).eigenvalues := by
  rw [eigMultiset]

theorem card_eigMultiset (α : MagneticPotential G) (Q : ElectricPotential G) (k : Torus d) :
    (G.eigMultiset α Q k).card = Fintype.card G.QuotV := by
  simp [eigMultiset]

theorem mem_eigMultiset_iff (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) (lam : ℝ) :
    lam ∈ G.eigMultiset α Q k ↔ lam ∈ spectrum ℝ (G.fiberMatrix α Q k) := by
  rw [(G.isHermitian_fiberMatrix α Q k).spectrum_real_eq_range_eigenvalues]
  simp [eigMultiset]

/-- The flat-band multiplicity of $\lambda \in \mathbb{R}$, defined as the minimum multiplicity
of $\lambda$ as an eigenvalue of $H_\alpha(k)$ over $k \in \mathbb{T}^d$. -/
noncomputable def flatEigMult (α : MagneticPotential G) (Q : ElectricPotential G)
    (lam : ℝ) : ℕ :=
  sInf (Set.range fun k : Torus d => Multiset.count lam (G.eigMultiset α Q k))

theorem flatEigMult_le (α : MagneticPotential G) (Q : ElectricPotential G)
    (lam : ℝ) (k : Torus d) :
    G.flatEigMult α Q lam ≤ Multiset.count lam (G.eigMultiset α Q k) :=
  Nat.sInf_le ⟨k, rfl⟩

theorem exists_count_eigMultiset_eq_flatEigMult (α : MagneticPotential G)
    (Q : ElectricPotential G) (lam : ℝ) :
    ∃ k : Torus d, Multiset.count lam (G.eigMultiset α Q k) = G.flatEigMult α Q lam :=
  Nat.sInf_mem (Set.range_nonempty _)

/-- The multiset of flat-band eigenvalues of $H_\alpha$, counted with their flat-band
multiplicities. -/
noncomputable def flatEigMultiset (α : MagneticPotential G) (Q : ElectricPotential G) :
    Multiset ℝ :=
  Finset.sum (G.eigMultiset α Q 0).toFinset fun lam =>
    Multiset.replicate (G.flatEigMult α Q lam) lam

theorem count_flatEigMultiset (α : MagneticPotential G) (Q : ElectricPotential G) (lam : ℝ) :
    Multiset.count lam (G.flatEigMultiset α Q) = G.flatEigMult α Q lam := by
  unfold flatEigMultiset
  rw [Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Multiset.mem_toFinset] at hmem
    have h0 : Multiset.count lam (G.eigMultiset α Q 0) = 0 := Multiset.count_eq_zero.mpr hmem
    have hle := G.flatEigMult_le α Q lam 0
    omega

theorem flatEigMultiset_le_eigMultiset (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) :
    G.flatEigMultiset α Q ≤ G.eigMultiset α Q k := by
  rw [Multiset.le_iff_count]
  intro lam
  rw [G.count_flatEigMultiset]
  exact G.flatEigMult_le α Q lam k

theorem mem_flatEigMultiset_iff (α : MagneticPotential G) (Q : ElectricPotential G) (lam : ℝ) :
    lam ∈ G.flatEigMultiset α Q ↔ ∀ k : Torus d, lam ∈ spectrum ℝ (G.fiberMatrix α Q k) := by
  rw [← Multiset.count_pos, G.count_flatEigMultiset]
  constructor
  · intro hpos k
    rw [← G.mem_eigMultiset_iff, ← Multiset.count_pos]
    exact lt_of_lt_of_le hpos (G.flatEigMult_le α Q lam k)
  · intro hall
    obtain ⟨k, hk⟩ := G.exists_count_eigMultiset_eq_flatEigMult α Q lam
    rw [← hk, Multiset.count_pos, G.mem_eigMultiset_iff]
    exact hall k

/-- The total multiplicity of all flat-band eigenvalues of $H_\alpha$. -/
noncomputable def flatEigCard (α : MagneticPotential G) (Q : ElectricPotential G) : ℕ :=
  (G.flatEigMultiset α Q).card

theorem flatEigCard_def (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.flatEigCard α Q = (G.flatEigMultiset α Q).card := by
  rw [flatEigCard]

theorem flatEigCard_le (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.flatEigCard α Q ≤ Fintype.card G.QuotV := by
  calc
    G.flatEigCard α Q = (G.flatEigMultiset α Q).card := by rw [flatEigCard]
    _ ≤ (G.eigMultiset α Q 0).card :=
      Multiset.card_le_card (G.flatEigMultiset_le_eigMultiset α Q 0)
    _ = Fintype.card G.QuotV := G.card_eigMultiset α Q 0

/-- The multiset of non-degenerate eigenvalues of $H_\alpha(k)$ obtained by removing the
flat-band eigenvalues with their flat-band multiplicities. -/
noncomputable def nonDegEigMultiset (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) : Multiset ℝ :=
  G.eigMultiset α Q k - G.flatEigMultiset α Q

theorem nonDegEigMultiset_def (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) :
    G.nonDegEigMultiset α Q k = G.eigMultiset α Q k - G.flatEigMultiset α Q := by
  rw [nonDegEigMultiset]

theorem card_nonDegEigMultiset (α : MagneticPotential G) (Q : ElectricPotential G) (k : Torus d) :
    (G.nonDegEigMultiset α Q k).card = Fintype.card G.QuotV - G.flatEigCard α Q := by
  rw [nonDegEigMultiset, Multiset.card_sub (G.flatEigMultiset_le_eigMultiset α Q k),
    G.card_eigMultiset, flatEigCard]

theorem flatEigMultiset_add_nonDegEigMultiset (α : MagneticPotential G)
    (Q : ElectricPotential G) (k : Torus d) :
    G.flatEigMultiset α Q + G.nonDegEigMultiset α Q k = G.eigMultiset α Q k :=
  add_tsub_cancel_of_le (G.flatEigMultiset_le_eigMultiset α Q k)

/-- Ordered flat-band eigenvalues of $H_\alpha$, repeated according to their flat-band
multiplicities. -/
noncomputable def flatBandVal (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (G.flatEigCard α Q)) : ℝ :=
  ((G.flatEigMultiset α Q).sort (· ≤ ·)).get (j.cast (by simp [flatEigCard]))

theorem flatBandVal_def (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (G.flatEigCard α Q)) :
    G.flatBandVal α Q j =
      ((G.flatEigMultiset α Q).sort (· ≤ ·)).get (j.cast (by simp [flatEigCard])) := by
  rw [flatBandVal]

theorem flatBandVal_monotone (α : MagneticPotential G) (Q : ElectricPotential G) :
    Monotone (G.flatBandVal α Q) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hpair : List.Pairwise (· ≤ ·) ((G.flatEigMultiset α Q).sort (· ≤ ·)) :=
      Multiset.pairwise_sort _ _
    exact (List.pairwise_iff_get.mp hpair) _ _ hlt

/-- Ordered non-degenerate band functions of $H_\alpha(k)$ obtained by sorting the remaining
eigenvalues after removing all flat bands. -/
noncomputable def nonDegBandFun (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) (k : Torus d) : ℝ :=
  ((G.nonDegEigMultiset α Q k).sort (· ≤ ·)).get (j.cast (by simp [card_nonDegEigMultiset]))

theorem nonDegBandFun_def (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) (k : Torus d) :
    G.nonDegBandFun α Q j k =
      ((G.nonDegEigMultiset α Q k).sort (· ≤ ·)).get
        (j.cast (by simp [card_nonDegEigMultiset])) := by
  rw [nonDegBandFun]

theorem nonDegBandFun_monotone (α : MagneticPotential G) (Q : ElectricPotential G) (k : Torus d) :
    Monotone (fun j => G.nonDegBandFun α Q j k) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hpair : List.Pairwise (· ≤ ·) ((G.nonDegEigMultiset α Q k).sort (· ≤ ·)) :=
      Multiset.pairwise_sort _ _
    exact (List.pairwise_iff_get.mp hpair) _ _ hlt

/-- The $j$-th non-degenerate spectral band of $H_\alpha$. -/
noncomputable def nonDegSpectralBand (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) : Set ℝ :=
  Set.range (G.nonDegBandFun α Q j)

theorem nonDegSpectralBand_def (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) :
    G.nonDegSpectralBand α Q j = Set.range (G.nonDegBandFun α Q j) := by
  rw [nonDegSpectralBand]

/-- Every non-degenerate band function is genuinely non-constant on $\mathbb{T}^d$. -/
theorem nonDegBandFun_not_const (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) :
    ∃ k₁ k₂ : Torus d, G.nonDegBandFun α Q j k₁ ≠ G.nonDegBandFun α Q j k₂ := by
  by_contra h
  push Not at h
  set c : ℝ := G.nonDegBandFun α Q j 0
  have hc_mem : ∀ k : Torus d, c ∈ G.nonDegEigMultiset α Q k := by
    intro k
    have hmem : G.nonDegBandFun α Q j k ∈ (G.nonDegEigMultiset α Q k).sort (· ≤ ·) :=
      List.get_mem _ _
    rw [Multiset.mem_sort] at hmem
    rwa [h k 0] at hmem
  obtain ⟨k₀, hk₀⟩ := G.exists_count_eigMultiset_eq_flatEigMult α Q c
  have hcount_pos : 1 ≤ Multiset.count c (G.nonDegEigMultiset α Q k₀) :=
    Multiset.count_pos.mpr (hc_mem k₀)
  have hsum := congrArg (Multiset.count c) (G.flatEigMultiset_add_nonDegEigMultiset α Q k₀)
  rw [Multiset.count_add, G.count_flatEigMultiset, hk₀] at hsum
  omega

/-- The *flat spectrum* $\sigma_{\mathrm{fb}}(H_\alpha)$ is the set of flat-band eigenvalues
present in $\sigma(H_\alpha(k))$ for every $k \in \mathbb{T}^d$. -/
def flatSpectrum (α : MagneticPotential G) (Q : ElectricPotential G) : Set ℝ :=
  {lam : ℝ | ∀ k : Torus d, lam ∈ spectrum ℝ (G.fiberMatrix α Q k)}

theorem flatSpectrum_def (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.flatSpectrum α Q = {lam : ℝ | ∀ k : Torus d, lam ∈ spectrum ℝ (G.fiberMatrix α Q k)} := by
  rw [flatSpectrum]

theorem mem_flatSpectrum_iff (α : MagneticPotential G) (Q : ElectricPotential G) (lam : ℝ) :
    lam ∈ G.flatSpectrum α Q ↔ ∀ k : Torus d, lam ∈ spectrum ℝ (G.fiberMatrix α Q k) :=
  Iff.rfl

theorem flatSpectrum_eq_range_flatBandVal (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.flatSpectrum α Q = Set.range (G.flatBandVal α Q) := by
  ext lam
  rw [G.mem_flatSpectrum_iff, ← G.mem_flatEigMultiset_iff, ← Multiset.mem_sort (· ≤ ·)]
  constructor
  · intro hmem
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    refine ⟨i.cast (by simp [flatEigCard]), ?_⟩
    rw [flatBandVal]
    exact hi
  · rintro ⟨j, rfl⟩
    exact List.get_mem _ _

/-- The *absolutely continuous spectrum* $\sigma_{\mathrm{ac}}(H_\alpha)$ is the union of all
non-degenerate spectral bands. -/
noncomputable def acSpectrum (α : MagneticPotential G) (Q : ElectricPotential G) : Set ℝ :=
  ⋃ j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q), G.nonDegSpectralBand α Q j

theorem acSpectrum_def (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.acSpectrum α Q =
      ⋃ j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q), G.nonDegSpectralBand α Q j := by
  rw [acSpectrum]

/-- The full spectrum $\sigma(H_\alpha) = \bigcup_{k \in \mathbb{T}^d} \sigma(H_\alpha(k))$
equals the union of all ordered spectral bands $\sigma_j(H_\alpha)$. -/
theorem spectrum_eq_iUnion_spectralBand (α : MagneticPotential G) (Q : ElectricPotential G) :
    (⋃ k : Torus d, spectrum ℝ (G.fiberMatrix α Q k)) = ⋃ j, G.spectralBand α Q j := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card G.QuotV))).symm
  ext x
  simp only [Set.mem_iUnion, spectralBand, Set.mem_range]
  constructor
  · rintro ⟨k, hk⟩
    rw [(G.isHermitian_fiberMatrix α Q k).spectrum_real_eq_range_eigenvalues] at hk
    obtain ⟨w, rfl⟩ := hk
    refine ⟨(e w).rev, k, ?_⟩
    simp [bandFun, Matrix.IsHermitian.eigenvalues, e]
  · rintro ⟨j, k, rfl⟩
    refine ⟨k, ?_⟩
    rw [(G.isHermitian_fiberMatrix α Q k).spectrum_real_eq_range_eigenvalues]
    refine ⟨e.symm j.rev, ?_⟩
    simp [bandFun, Matrix.IsHermitian.eigenvalues, e]

/-- The full spectrum $\sigma(H_\alpha) = \bigcup_{k \in \mathbb{T}^d} \sigma(H_\alpha(k))$
decomposes as $\sigma_{\mathrm{ac}}(H_\alpha) \cup \sigma_{\mathrm{fb}}(H_\alpha)$. -/
theorem spectrum_eq_acSpectrum_union_flatSpectrum (α : MagneticPotential G)
    (Q : ElectricPotential G) :
    (⋃ k : Torus d, spectrum ℝ (G.fiberMatrix α Q k)) =
      G.acSpectrum α Q ∪ G.flatSpectrum α Q := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, acSpectrum, nonDegSpectralBand, Set.mem_range,
    G.mem_flatSpectrum_iff]
  rw [← G.mem_flatEigMultiset_iff]
  simp only [← G.mem_eigMultiset_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [← G.flatEigMultiset_add_nonDegEigMultiset α Q k, Multiset.mem_add] at hk
    rcases hk with hflat | hnondeg
    · exact Or.inr hflat
    · rw [← Multiset.mem_sort (· ≤ ·)] at hnondeg
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hnondeg
      refine Or.inl ⟨i.cast (by simp [card_nonDegEigMultiset]), k, ?_⟩
      rw [nonDegBandFun]
      exact hi
  · rintro (⟨j, k, rfl⟩ | hflat)
    · refine ⟨k, ?_⟩
      rw [← G.flatEigMultiset_add_nonDegEigMultiset α Q k, Multiset.mem_add]
      right
      rw [← Multiset.mem_sort (· ≤ ·)]
      exact List.get_mem _ _
    · refine ⟨0, ?_⟩
      rw [← G.flatEigMultiset_add_nonDegEigMultiset α Q 0, Multiset.mem_add]
      exact Or.inl hflat

/-- The multiset of ordered band functions at $k \in \mathbb{T}^d$ equals `eigMultiset α Q k`. -/
theorem coe_ofFn_bandFun (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) :
    ((List.ofFn fun j => G.bandFun α Q j k : List ℝ) : Multiset ℝ) = G.eigMultiset α Q k := by
  let e : G.QuotV ≃ Fin (Fintype.card G.QuotV) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card G.QuotV))).symm
  let σ : G.QuotV ≃ Fin (Fintype.card G.QuotV) := e.trans Fin.revPerm
  have hfin : ((List.finRange (Fintype.card G.QuotV) : List _) : Multiset _) =
      (Finset.univ : Finset (Fin (Fintype.card G.QuotV))).val := by
    rfl
  rw [List.ofFn_eq_map, ← Multiset.map_coe, hfin, ← Finset.univ_map_equiv_to_embedding σ]
  simp only [Finset.map_val, Multiset.map_map, Function.comp_def]
  rw [eigMultiset]
  congr 1
  ext w
  simp [bandFun, Matrix.IsHermitian.eigenvalues, σ, e]

/-- The spectrum of $H_\alpha$ is purely flat (equivalently, $\sigma_{\mathrm{ac}}(H_\alpha) =
\emptyset$) if and only if every band function $\lambda_{\alpha, j}$ is constant on
$\mathbb{T}^d$. -/
theorem acSpectrum_eq_empty_iff (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.acSpectrum α Q = ∅ ↔ ∀ j, G.IsFlatBand α Q j := by
  constructor
  · intro h j k₁ k₂
    have hempty : IsEmpty (Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) := by
      refine ⟨fun i => ?_⟩
      have hmem : G.nonDegBandFun α Q i 0 ∈ G.acSpectrum α Q := by
        rw [acSpectrum]
        exact Set.mem_iUnion.mpr ⟨i, ⟨0, rfl⟩⟩
      rw [h] at hmem
      exact hmem
    have hsub0 : Fintype.card G.QuotV - G.flatEigCard α Q = 0 := by
      by_contra hne
      exact hempty.elim ⟨0, Nat.pos_of_ne_zero hne⟩
    have heq_mult : ∀ k : Torus d, G.eigMultiset α Q k = G.flatEigMultiset α Q := by
      intro k
      have hcard0 : (G.nonDegEigMultiset α Q k).card = 0 := by
        rw [G.card_nonDegEigMultiset, hsub0]
      have hzero : G.nonDegEigMultiset α Q k = 0 := Multiset.card_eq_zero.mp hcard0
      have hadd := G.flatEigMultiset_add_nonDegEigMultiset α Q k
      rw [hzero, add_zero] at hadd
      exact hadd.symm
    have hperm :
        (List.ofFn fun i => G.bandFun α Q i k₁).Perm
          (List.ofFn fun i => G.bandFun α Q i k₂) := by
      rw [← Multiset.coe_eq_coe, coe_ofFn_bandFun, coe_ofFn_bandFun, heq_mult k₁, heq_mult k₂]
    have hp1 : List.Pairwise (· ≤ ·) (List.ofFn fun i => G.bandFun α Q i k₁) :=
      List.pairwise_ofFn.mpr fun _ _ hlt => G.bandFun_monotone α Q k₁ (le_of_lt hlt)
    have hp2 : List.Pairwise (· ≤ ·) (List.ofFn fun i => G.bandFun α Q i k₂) :=
      List.pairwise_ofFn.mpr fun _ _ hlt => G.bandFun_monotone α Q k₂ (le_of_lt hlt)
    have hlist := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hp1 hp2
    have hget := congrArg (fun l : List ℝ => l[j.1]?) hlist
    simpa using hget
  · intro hall
    have heq_mult : ∀ k : Torus d, G.eigMultiset α Q k = G.eigMultiset α Q 0 := by
      intro k
      rw [← coe_ofFn_bandFun, ← coe_ofFn_bandFun]
      congr 2
      ext j
      exact hall j k 0
    have hflat_eq : G.flatEigMultiset α Q = G.eigMultiset α Q 0 := by
      rw [Multiset.ext]
      intro lam
      rw [G.count_flatEigMultiset]
      obtain ⟨k, hk⟩ := G.exists_count_eigMultiset_eq_flatEigMult α Q lam
      rw [← hk, heq_mult k]
    have hcard : G.flatEigCard α Q = Fintype.card G.QuotV := by
      rw [flatEigCard, hflat_eq, G.card_eigMultiset]
    ext x
    simp only [acSpectrum, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro j
    exact Fin.elim0 (j.cast (by omega))

/-- When the absolutely continuous spectrum is empty, the flat spectrum coincides with the full
spectrum $\bigcup_{k \in \mathbb{T}^d} \sigma(H_\alpha(k))$. -/
theorem flatSpectrum_eq_iUnion_of_acSpectrum_eq_empty (α : MagneticPotential G)
    (Q : ElectricPotential G) (h : G.acSpectrum α Q = ∅) :
    G.flatSpectrum α Q = ⋃ k : Torus d, spectrum ℝ (G.fiberMatrix α Q k) := by
  rw [G.spectrum_eq_acSpectrum_union_flatSpectrum α Q, h, Set.empty_union]

end PeriodicGraph

end Papers.arxiv_2101_05571
