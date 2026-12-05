module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Belief Propagation as
   Diffusion", arXiv:2107.12230v1, https://arxiv.org/abs/2107.12230, DOI:
   https://doi.org/10.1007/978-3-030-80209-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12230.Algorithms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The $2$-Horn Benchmark: Bethe Numbers, Graphical Models, and Linearized Eigenvalues

The $2$-horn simplicial complex $\Lambda^2$ on four vertices (`Fin 4`, joining three triangles at
a shared center vertex `{2}`) from Section 4 and Figure 1 of *Belief Propagation as Diffusion*
(`arXiv:2107.12230v1`, Olivier Peltre): exact Bethe numbers, non-degenerate graphical-model
witnesses (including the three-triangle factorized product $p_{ijkl} = Z^{-1} f_{ijk} f_{ikl}
f_{jkl}$), and exact linearized divergence derivatives at $u = 0$ along an energy-conserving
perturbation $v \in \ker \zeta_\Omega$ comparing `betheFlux` (`-3`), `betheFluxBaseFixed` (`-1`),
`algBFlux` (`+1`), and `gbpFlux` (`6` at center `{2}`).

## Main declarations

- `Papers.arxiv_2107_12230.horn2`, `horn2_isSimplicialComplex`, `horn2_isInterClosed`,
  `horn2_betheNumber`: the $2$-horn $\Lambda^2$ and its exact Bethe numbers (`1` on maximal
  triangles and center `{2}`, `-1` on shared edges `{0,2}, {1,2}, {2,3}`, `0` elsewhere).
- `Papers.arxiv_2107_12230.horn2_isGraphicalModel_ising`,
  `horn2_isGraphicalModel_threeTriangles`: non-degenerate pairwise and three-triangle factorized
  graphical models on $\Lambda^2$.
- `Papers.arxiv_2107_12230.horn2Dir`, `zetaOmega_horn2Dir`, `gbpLinear`,
  `gbpFlux_smul_hasDerivAt`: energy-conserving perturbation $v \in \ker \zeta_\Omega(\Lambda^2)$
  and linearization of normalized `gbpFlux` at $u = 0$.
- `Papers.arxiv_2107_12230.horn2_div1_betheFlux_hasDerivAt`,
  `horn2_div1_betheFluxBaseFixed_hasDerivAt`, `horn2_div1_algBFlux_hasDerivAt`,
  `horn2_div1_gbpFlux_hasDerivAt_center`, `horn2_algBFlux_ne_betheFlux`,
  `horn2_algBFlux_ne_betheFluxBaseFixed`: linearized divergence derivatives and separation of
  $c_\alpha$-scaled `algBFlux` from degree-$1$ Möbius-inverted Bethe fluxes.

## Source correspondence

- Section 4 (`main.tex`, lines 519–524, 575–607) and Figure 1
  (`img/figure.tex`, lines 9–19): `horn2`,
  `horn2_isSimplicialComplex`, `horn2_isInterClosed`, `horn2_betheNumber`,
  `horn2_isGraphicalModel_ising`, `horn2_isGraphicalModel_threeTriangles`,
  `horn2_div1_betheFlux_hasDerivAt`, `horn2_div1_betheFluxBaseFixed_hasDerivAt`,
  `horn2_div1_gbpFlux_hasDerivAt_center`.
- Algorithm B (`algorithms.tex`, lines 74–80):
  `horn2_div1_algBFlux_hasDerivAt`, `horn2_algBFlux_ne_betheFlux`,
  `horn2_algBFlux_ne_betheFluxBaseFixed`.

## Formalization Notes

See `README.md#formalization-notes` for discussion of the separation between $c_\alpha$-scaled
`algBFlux` (`+1` unstable eigenvalue along `horn2Dir`) and degree-$1$ Möbius-inverted Bethe fluxes
(`-3` and `-1` stable eigenvalues) on $\Lambda^2$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_12230

/-! ### 1. The $2$-Horn $\Lambda^2$, Bethe Numbers, and Graphical Models -/

section Horn2Benchmark

/-- The $2$-horn $\Lambda^2$ on `Fin 4`: downward closure of the three triangles `{0,1,2}`,
`{0,2,3}`, and `{1,2,3}` meeting at the common vertex `{2}`. -/
def horn2 : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Finset (Fin 4))).filter fun α ↦
    α ⊆ {0, 1, 2} ∨ α ⊆ {0, 2, 3} ∨ α ⊆ {1, 2, 3}

/-- `horn2` is a simplicial complex. -/
lemma horn2_isSimplicialComplex : IsSimplicialComplex horn2 := by
  rw [isSimplicialComplex_iff]
  intro α β hα hβα
  rw [horn2, Finset.mem_filter] at hα ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hα.2 with h | h | h
  · exact Or.inl (hβα.trans h)
  · exact Or.inr (Or.inl (hβα.trans h))
  · exact Or.inr (Or.inr (hβα.trans h))

/-- `horn2` is intersection-closed. -/
lemma horn2_isInterClosed : IsInterClosed horn2 :=
  horn2_isSimplicialComplex.isInterClosed

private def horn2ExpectedBethe (α : horn2) : ℤ :=
  if α.1 = {0, 1, 2} ∨ α.1 = {0, 2, 3} ∨ α.1 = {1, 2, 3} ∨ α.1 = {2} then 1
  else if α.1 = {0, 2} ∨ α.1 = {1, 2} ∨ α.1 = {2, 3} then -1
  else 0

/-- Exact Bethe numbers on $\Lambda^2$ (`horn2`): `1` on maximal triangles and the shared center
vertex `{2}`, `-1` on the three shared edges `{0,2}, {1,2}, {2,3}`, and `0` elsewhere. -/
theorem horn2_betheNumber (α : horn2) :
    betheNumber horn2 α =
      if α.1 = {0, 1, 2} ∨ α.1 = {0, 2, 3} ∨ α.1 = {1, 2, 3} ∨ α.1 = {2} then 1
      else if α.1 = {0, 2} ∨ α.1 = {1, 2} ∨ α.1 = {2, 3} then -1
      else 0 := by
  have hsum : ∀ β : horn2, (∑ α : horn2, if β.1 ⊆ α.1 then horn2ExpectedBethe α else 0) = 1 := by
    decide
  exact (betheNumber_unique horn2 hsum α).symm

/-- Non-degenerate pairwise Ising graphical model on $\Lambda^2$ (`horn2`) with binary variables,
confirming joint consistency of the structural, graphical-model, and faithful-diffusion notions. -/
theorem horn2_isGraphicalModel_ising :
    ∃ h : Potential0 horn2 (fun _ : Fin 4 ↦ Bool),
      h ≠ 0 ∧ IsGraphicalModel horn2 (fun _ : Fin 4 ↦ Bool)
        (gibbsDist (hamiltonian horn2 (fun _ : Fin 4 ↦ Bool) h)) ∧
      IsConsistentBelief horn2 (fun _ : Fin 4 ↦ Bool)
        (marginalFamilyGlobal horn2 (fun _ : Fin 4 ↦ Bool)
          (gibbsDist (hamiltonian horn2 (fun _ : Fin 4 ↦ Bool) h))) := by
  let h : Potential0 horn2 (fun _ : Fin 4 ↦ Bool) := fun α x ↦
    if hα : α.1 = {0, 2} then if x ⟨0, by rw [hα]; decide⟩ = x ⟨2, by rw [hα]; decide⟩ then 1 else 0
    else 0
  refine ⟨h, ?_, (isGraphicalModel_iff_exists_potential horn2 (fun _ : Fin 4 ↦ Bool)).mpr ⟨h, rfl⟩,
    marginalFamilyGlobal_isConsistent horn2 (fun _ : Fin 4 ↦ Bool) (isProbDist_gibbsDist _)⟩
  intro hz
  let e : horn2 := ⟨{0, 2}, by decide⟩
  have h1 := congrFun (congrFun hz e) (fun _ ↦ false)
  simp [h, e] at h1

/-- Three-triangle factorized graphical model on $\Lambda^2$ (`horn2`): any strictly positive
triangle factors `f012`, `f023`, `f123` on `{0,1,2}`, `{0,2,3}`, and `{1,2,3}` define a
distribution proportional to
$p(x) = Z^{-1} f_{012}(x_{012}) f_{023}(x_{023}) f_{123}(x_{123})$ belonging to
`IsGraphicalModel horn2 E`. -/
theorem horn2_isGraphicalModel_threeTriangles {E : Fin 4 → Type*} [∀ i, Fintype (E i)]
    [∀ i, Nonempty (E i)]
    (f012 : Observable E ({0, 1, 2} : Finset (Fin 4)))
    (f023 : Observable E ({0, 2, 3} : Finset (Fin 4)))
    (f123 : Observable E ({1, 2, 3} : Finset (Fin 4)))
    (h012 : ∀ x, 0 < f012 x) (h023 : ∀ x, 0 < f023 x) (h123 : ∀ x, 0 < f123 x) :
    ∃ p : GlobalObservable E,
      ProbabilityTheory.IsProbDist p ∧
      IsGraphicalModel horn2 E p ∧
      ∃ Z : ℝ, 0 < Z ∧ ∀ x : GlobalMicrostate E,
        p x = Z⁻¹ * (f012 (restrictGlobal {0, 1, 2} x) *
          f023 (restrictGlobal {0, 2, 3} x) * f123 (restrictGlobal {1, 2, 3} x)) := by
  let t012 : horn2 := ⟨{0, 1, 2}, by decide⟩
  let t023 : horn2 := ⟨{0, 2, 3}, by decide⟩
  let t123 : horn2 := ⟨{1, 2, 3}, by decide⟩
  let h : Potential0 horn2 E := fun α x ↦
    if h1 : α.1 = {0, 1, 2} then -Real.log (f012 (h1 ▸ x))
    else if h2 : α.1 = {0, 2, 3} then -Real.log (f023 (h2 ▸ x))
    else if h3 : α.1 = {1, 2, 3} then -Real.log (f123 (h3 ▸ x))
    else 0
  let H := hamiltonian horn2 E h
  have hne12 : t023 ≠ t012 := by decide
  have hne13 : t123 ≠ t012 := by decide
  have hne23 : t123 ≠ t023 := by decide
  have hH : ∀ x : GlobalMicrostate E,
      Real.exp (-H x) =
        f012 (restrictGlobal {0, 1, 2} x) *
        f023 (restrictGlobal {0, 2, 3} x) *
        f123 (restrictGlobal {1, 2, 3} x) := by
    intro x
    have hsum : H x =
        -Real.log (f012 (restrictGlobal {0, 1, 2} x)) +
        (-Real.log (f023 (restrictGlobal {0, 2, 3} x))) +
        (-Real.log (f123 (restrictGlobal {1, 2, 3} x))) := by
      dsimp only [H]
      rw [hamiltonian_apply]
      have hsub : (∑ α : horn2, h α (restrictGlobal α.1 x)) =
          ∑ α ∈ ({t012, t023, t123} : Finset horn2), h α (restrictGlobal α.1 x) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun α _ hα ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
        have h1 : α.1 ≠ {0, 1, 2} := fun heq ↦ hα.1 (Subtype.ext heq)
        have h2 : α.1 ≠ {0, 2, 3} := fun heq ↦ hα.2.1 (Subtype.ext heq)
        have h3 : α.1 ≠ {1, 2, 3} := fun heq ↦ hα.2.2 (Subtype.ext heq)
        simp [h, h1, h2, h3]
      rw [hsub, Finset.sum_insert (by simp [hne12.symm, hne13.symm]),
        Finset.sum_insert (by simp [hne23.symm]), Finset.sum_singleton]
      have hv12 : t023.1 ≠ {0, 1, 2} := by decide
      have hv13 : t123.1 ≠ {0, 1, 2} := by decide
      have hv23 : t123.1 ≠ {0, 2, 3} := by decide
      have ht1 : h t012 (restrictGlobal t012.1 x) =
          -Real.log (f012 (restrictGlobal {0, 1, 2} x)) := by
        dsimp only [h]; rw [dite_eq_left rfl]
      have ht2 : h t023 (restrictGlobal t023.1 x) =
          -Real.log (f023 (restrictGlobal {0, 2, 3} x)) := by
        dsimp only [h]; rw [dite_eq_right hv12, dite_eq_left rfl]
      have ht3 : h t123 (restrictGlobal t123.1 x) =
          -Real.log (f123 (restrictGlobal {1, 2, 3} x)) := by
        dsimp only [h]; rw [dite_eq_right hv13, dite_eq_right hv23, dite_eq_left rfl]
      rw [ht1, ht2, ht3]
      ring
    rw [hsum]
    have hneg : -(-Real.log (f012 (restrictGlobal {0, 1, 2} x)) +
        -Real.log (f023 (restrictGlobal {0, 2, 3} x)) +
        -Real.log (f123 (restrictGlobal {1, 2, 3} x))) =
        Real.log (f012 (restrictGlobal {0, 1, 2} x)) +
        Real.log (f023 (restrictGlobal {0, 2, 3} x)) +
        Real.log (f123 (restrictGlobal {1, 2, 3} x)) := by ring
    rw [hneg, Real.exp_add, Real.exp_add, Real.exp_log (h012 _), Real.exp_log (h023 _),
      Real.exp_log (h123 _)]
  refine ⟨gibbsDist H, isProbDist_gibbsDist H,
    (isGraphicalModel_iff_exists_potential horn2 E).mpr ⟨h, rfl⟩,
    partitionFn H, partitionFn_pos H, fun x ↦ ?_⟩
  rw [gibbsDist_apply, hH x]

/-! ### 2. Linearized Divergence Derivatives on $\Lambda^2$ -/

private def spin2Fn {α : Finset (Fin 4)} (x : Microstate (fun _ : Fin 4 ↦ Bool) α) : ℝ :=
  if h2 : (2 : Fin 4) ∈ α then if x ⟨2, h2⟩ then -1 else 1 else 0

private def horn2DirWeight (α : Finset (Fin 4)) : ℤ :=
  if α = {0, 2} ∨ α = {1, 2} ∨ α = {2, 3} then 1
  else if α = {0, 1, 2} ∨ α = {0, 2, 3} ∨ α = {1, 2, 3} then -1
  else 0

/-- Canonical energy-conserving perturbation $v \in \ker \zeta_\Omega(\Lambda^2)$ supported on the
three shared edges `{0,2}, {1,2}, {2,3}` (`+(-1)^{x_2}`) and the three maximal triangles
(`-(-1)^{x_2}`). -/
noncomputable def horn2Dir : Potential0 horn2 (fun _ : Fin 4 ↦ Bool) :=
  fun α x ↦ (horn2DirWeight α.1 : ℝ) * spin2Fn x

/-- `horn2Dir` preserves total energy: `zetaOmega horn2 _ horn2Dir = 0`
($v \in \ker \zeta_\Omega$). -/
theorem zetaOmega_horn2Dir :
    zetaOmega horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir = 0 := by
  ext x
  rw [zetaOmega_apply, Pi.zero_apply]
  have hterm : ∀ α : horn2, horn2Dir α (restrictGlobal α.1 x) =
      (horn2DirWeight α.1 : ℝ) * (if x 2 then -1 else 1) := by
    intro α
    rw [horn2Dir]
    by_cases h2 : (2 : Fin 4) ∈ α.1
    · simp only [spin2Fn, dite_eq_left h2, restrictGlobal_apply]
      rfl
    · have hw : horn2DirWeight α.1 = 0 := by
        have hmem : ∀ β : horn2, (2 : Fin 4) ∉ β.1 → horn2DirWeight β.1 = 0 := by decide
        exact hmem α h2
      simp [hw]
  simp_rw [hterm]
  have hsum : (∑ α : horn2, horn2DirWeight α.1) = 0 := by decide
  have hcast : ((∑ α : horn2, horn2DirWeight α.1 : ℤ) : ℝ) = (0 : ℤ) := congrArg Int.cast hsum
  push_cast at hcast
  rw [← Finset.sum_mul, hcast, zero_mul]

/-- Linearization of `gbpFlux` at $u = 0$ in direction $v \in A_0$:
$d(\mathrm{gbpFlux})/dt|_{t=0}(t v)_{\alpha\beta}(x_\beta) = (\mathbb{E}[V_\alpha \mid x_\beta] -
\mathbb{E}[V_\alpha]) - (V_\beta(x_\beta) - \mathbb{E}[V_\beta])$ where $V = \zeta_0(v)$. -/
noncomputable def gbpLinear {Ω : Type*} [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (v : Potential0 K E) (p : Chain1 K) (x : Microstate E p.1.2.1) : ℝ :=
  let V := zeta0 K E v
  (marginal p.2.subset (V p.1.1) x / (Fintype.card (Microstate E (p.1.1.1 \ p.1.2.1)) : ℝ) -
    (∑ y : Microstate E p.1.1.1, V p.1.1 y) / (Fintype.card (Microstate E p.1.1.1) : ℝ)) -
  (V p.1.2 x -
    (∑ y : Microstate E p.1.2.1, V p.1.2 y) / (Fintype.card (Microstate E p.1.2.1) : ℝ))

/-- Directional derivative of `gbpFlux K E (t • v) p x` at `t = 0` equals `gbpLinear K E v p x`. -/
lemma gbpFlux_smul_hasDerivAt {Ω : Type*} [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (v : Potential0 K E) (p : Chain1 K)
    (x : Microstate E p.1.2.1) :
    HasDerivAt (fun t : ℝ ↦ gbpFlux K E (t • v) p x) (gbpLinear K E v p x) 0 := by
  classical
  let _ : Fintype (Microstate E p.1.1.1) := Pi.instFintype
  let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
  let _ : Fintype (Microstate E (p.1.1.1 \ p.1.2.1)) := Pi.instFintype
  let V := zeta0 K E v
  have hval : (fun t : ℝ ↦ gbpFlux K E (t • v) p x) = fun t : ℝ ↦
      (effEnergy p.2.subset (0 + t • V p.1.1) x -
        localFreeEnergy p.1.1.1 (0 + t • V p.1.1)) -
      (t * V p.1.2 x - localFreeEnergy p.1.2.1 (0 + t • V p.1.2)) := by
    ext t
    have hzet : zeta0 K E (t • v) = t • V := map_smul _ t v
    have hnorm1 : normalizePotential K E (zeta0 K E (t • v)) p.1.1 =
        (0 + t • V p.1.1) + fun _ ↦ Real.log (localPartitionFn p.1.1.1 (0 + t • V p.1.1)) := by
      ext y
      rw [Pi.add_apply, normalizePotential_apply, hzet, zero_add, Pi.smul_apply]
    have hzet2 : zeta0 K E (t • v) p.1.2 = 0 + t • V p.1.2 := by rw [hzet, zero_add]; rfl
    rw [gbpFlux_apply, effGrad_apply, normalizePotential_apply, hnorm1, effEnergy_add_const,
      hzet2, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
      localFreeEnergy_def, localFreeEnergy_def]
    ring
  rw [hval]
  have h1 := effEnergy_hasDerivAt p.2.subset (0 : Observable E p.1.1.1) (V p.1.1) x
  have h1_simp :
      marginal p.2.subset (fun y ↦ Real.exp (-(0 : Observable E p.1.1.1) y) * V p.1.1 y) x /
        marginal p.2.subset (fun y ↦ Real.exp (-(0 : Observable E p.1.1.1) y)) x =
      marginal p.2.subset (V p.1.1) x /
        (Fintype.card (Microstate E (p.1.1.1 \ p.1.2.1)) : ℝ) := by
    have hnum :
        (fun y : Microstate E p.1.1.1 ↦ Real.exp (-(0 : Observable E p.1.1.1) y) * V p.1.1 y) =
        V p.1.1 := by ext y; simp
    have hden :
        marginal p.2.subset
          (fun y : Microstate E p.1.1.1 ↦ Real.exp (-(0 : Observable E p.1.1.1) y)) x =
        (Fintype.card (Microstate E (p.1.1.1 \ p.1.2.1)) : ℝ) := by
      rw [marginal_eq_sum_fiber]; simp
    rw [hnum, hden]
  have h2 := localFreeEnergy_hasDerivAt p.1.1.1 (0 : Observable E p.1.1.1) (V p.1.1)
  have h3 := localFreeEnergy_hasDerivAt p.1.2.1 (0 : Observable E p.1.2.1) (V p.1.2)
  have hbr : ∀ (α : Finset Ω) (f : Observable E α),
      localBracket α (localGibbsDist α 0) f =
        (∑ y : Microstate E α, f y) / (Fintype.card (Microstate E α) : ℝ) := by
    intro α f
    let _ : Fintype (Microstate E α) := Pi.instFintype
    have hZ : localPartitionFn α (0 : Observable E α) = (Fintype.card (Microstate E α) : ℝ) := by
      rw [localPartitionFn_def]; simp
    rw [localBracket_def]
    simp only [localGibbsDist_apply, Pi.zero_apply, neg_zero, Real.exp_zero, mul_one, hZ,
      inv_mul_eq_div]
    rw [← Finset.sum_div]
  have h4 : HasDerivAt (fun t : ℝ ↦ t * V p.1.2 x) (V p.1.2 x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (V p.1.2 x)
  rw [h1_simp] at h1
  rw [hbr] at h2 h3
  exact ((h1.sub h2).sub (h4.sub h3)).congr_deriv (by dsimp only [gbpLinear])

private lemma linearMap_hasDerivAt {K : Finset (Finset (Fin 4))}
    (L : Cochain1 K (fun _ : Fin 4 ↦ Bool) →ₗ[ℝ] Potential0 K (fun _ : Fin 4 ↦ Bool))
    (f : ℝ → Cochain1 K (fun _ : Fin 4 ↦ Bool)) (g : Cochain1 K (fun _ : Fin 4 ↦ Bool))
    (hf : ∀ p y, HasDerivAt (fun t ↦ f t p y) (g p y) 0)
    (β : K) (x : Microstate (fun _ : Fin 4 ↦ Bool) β.1) :
    HasDerivAt (fun t ↦ L (f t) β x) (L g β x) 0 := by
  let basis (p : Chain1 K) (y : Microstate (fun _ : Fin 4 ↦ Bool) p.1.2.1) :
      Cochain1 K (fun _ : Fin 4 ↦ Bool) :=
    fun q z ↦ if h : q = p then if z = h ▸ y then 1 else 0 else 0
  have hsum_eq : ∀ φ : Cochain1 K (fun _ : Fin 4 ↦ Bool),
      φ = ∑ p : Chain1 K, ∑ y : Microstate (fun _ : Fin 4 ↦ Bool) p.1.2.1, (φ p y) • basis p y := by
    intro φ
    ext q z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single z]
      · simp [basis]
      · intro y _ hy; simp [basis, hy.symm]
      · simp
    · intro p _ hp; exact Finset.sum_eq_zero fun y _ ↦ by simp [basis, hp.symm]
    · simp
  have hL : ∀ φ : Cochain1 K (fun _ : Fin 4 ↦ Bool), L φ β x =
      ∑ p : Chain1 K, ∑ y : Microstate (fun _ : Fin 4 ↦ Bool) p.1.2.1,
        (φ p y) * L (basis p y) β x := by
    intro φ
    have hm := congrArg (fun ψ : Potential0 K (fun _ : Fin 4 ↦ Bool) ↦ ψ β x)
      (by rw [← hsum_eq φ] : L φ = L (∑ p : Chain1 K,
        ∑ y : Microstate (fun _ : Fin 4 ↦ Bool) p.1.2.1, (φ p y) • basis p y))
    rw [map_sum, Finset.sum_apply, Finset.sum_apply] at hm
    rw [hm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  have hf_rew : (fun t : ℝ ↦ L (f t) β x) =
      fun t : ℝ ↦ ∑ p : Chain1 K, ∑ y : Microstate (fun _ : Fin 4 ↦ Bool) p.1.2.1,
        (f t p y) * L (basis p y) β x :=
    funext fun t ↦ hL (f t)
  rw [hf_rew, hL g]
  exact HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun y _ ↦
    (hf p y).mul_const (L (basis p y) β x)

private def horn2PhiWeight (p : Chain1 horn2) : ℤ :=
  if p.1.2.1 = {2} ∧
      (p.1.1.1 = {0, 1, 2} ∨ p.1.1.1 = {0, 2, 3} ∨ p.1.1.1 = {1, 2, 3} ∨
       p.1.1.1 = {0, 2} ∨ p.1.1.1 = {1, 2} ∨ p.1.1.1 = {2, 3}) then 1 else 0

private def horn2BaseWeight (p : Chain1 horn2) : ℤ :=
  if p.1.2.1 = {2} then
    if p.1.1.1 = {0, 2} ∨ p.1.1.1 = {1, 2} ∨ p.1.1.1 = {2, 3} then 1
    else if p.1.1.1 = {0, 1, 2} ∨ p.1.1.1 = {0, 2, 3} ∨ p.1.1.1 = {1, 2, 3} then -1 else 0
  else 0

private def horn2Moebius1Weight (p : Chain1 horn2) : ℤ :=
  horn2BaseWeight p +
    if (p.1.1.1 = {0, 1, 2} ∨ p.1.1.1 = {0, 2, 3} ∨ p.1.1.1 = {1, 2, 3}) ∧
        (p.1.2.1 = {0, 2} ∨ p.1.2.1 = {1, 2} ∨ p.1.2.1 = {2, 3}) then -1 else 0

private lemma horn2_zeta0_horn2Dir (α : horn2) (x : Microstate (fun _ : Fin 4 ↦ Bool) α.1) :
    zeta0 horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir α x =
      (if α.1 = {0, 1, 2} ∨ α.1 = {0, 2, 3} ∨ α.1 = {1, 2, 3} ∨
          α.1 = {0, 2} ∨ α.1 = {1, 2} ∨ α.1 = {2, 3} then (1 : ℝ) else 0) * spin2Fn x := by
  rw [zeta0_apply, Finset.sum_apply]
  have hterm : ∀ β : horn2,
      (if h : β.1 ⊆ α.1 then extend h (horn2Dir β) else 0) x =
        ((if β.1 ⊆ α.1 then horn2DirWeight β.1 else 0 : ℤ) : ℝ) * spin2Fn x := by
    intro β
    by_cases hβα : β.1 ⊆ α.1
    · rw [dite_eq_left hβα, ite_eq_left hβα, extend_apply, horn2Dir]
      by_cases h2 : (2 : Fin 4) ∈ β.1
      · have h2α : (2 : Fin 4) ∈ α.1 := hβα h2
        simp only [spin2Fn, dite_eq_left h2, dite_eq_left h2α, restrict_apply]
        rfl
      · have hw : horn2DirWeight β.1 = 0 := by
          have hmem : ∀ γ : horn2, (2 : Fin 4) ∉ γ.1 → horn2DirWeight γ.1 = 0 := by decide
          exact hmem β h2
        simp [hw]
    · rw [dite_eq_right hβα, ite_eq_right hβα, Pi.zero_apply, Int.cast_zero, zero_mul]
  simp_rw [hterm]
  have hsum : ∀ α : horn2, (∑ β : horn2, if β.1 ⊆ α.1 then horn2DirWeight β.1 else 0) =
      if α.1 = {0, 1, 2} ∨ α.1 = {0, 2, 3} ∨ α.1 = {1, 2, 3} ∨
         α.1 = {0, 2} ∨ α.1 = {1, 2} ∨ α.1 = {2, 3} then 1 else 0 := by decide
  have hz : (∑ β : horn2, ((if β.1 ⊆ α.1 then horn2DirWeight β.1 else 0 : ℤ) : ℝ)) =
      ((if α.1 = {0, 1, 2} ∨ α.1 = {0, 2, 3} ∨ α.1 = {1, 2, 3} ∨
         α.1 = {0, 2} ∨ α.1 = {1, 2} ∨ α.1 = {2, 3} then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    simpa only [Int.cast_sum] using congrArg (Int.cast (R := ℝ)) (hsum α)
  rw [← Finset.sum_mul, hz]
  split_ifs <;> simp

private lemma horn2_gbpLinear_eq :
    gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir =
      fun p x ↦ (horn2PhiWeight p : ℝ) * spin2Fn x := by
  ext p x
  let V := zeta0 horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir
  have hV_bool : ∀ α : horn2, ∀ y : Microstate (fun _ : Fin 4 ↦ Bool) α.1,
      V α y = (if α.1 = {0, 1, 2} ∨ α.1 = {0, 2, 3} ∨ α.1 = {1, 2, 3} ∨
          α.1 = {0, 2} ∨ α.1 = {1, 2} ∨ α.1 = {2, 3} then (1 : ℝ) else 0) * spin2Fn y :=
    horn2_zeta0_horn2Dir
  have havg : ∀ α : horn2, (∑ y : Microstate (fun _ : Fin 4 ↦ Bool) α.1, V α y) = 0 := by
    intro α
    by_cases h2 : (2 : Fin 4) ∈ α.1
    · let flip2 : Microstate (fun _ : Fin 4 ↦ Bool) α.1 ≃ Microstate (fun _ : Fin 4 ↦ Bool) α.1 :=
        { toFun := fun y i ↦ if i.1 = 2 then !(y i) else y i
          invFun := fun y i ↦ if i.1 = 2 then !(y i) else y i
          left_inv := fun y ↦ funext fun i ↦ by dsimp only; split_ifs <;> simp
          right_inv := fun y ↦ funext fun i ↦ by dsimp only; split_ifs <;> simp }
      have hspin : ∀ y, spin2Fn (flip2 y) = -spin2Fn y := fun y ↦ by
        have hfl : flip2 y ⟨2, h2⟩ = !(y ⟨2, h2⟩) := rfl
        simp only [spin2Fn, dite_eq_left h2, hfl]
        cases y ⟨2, h2⟩ <;> simp
      have hflip : (∑ y, V α y) = - ∑ y, V α y := by
        calc ∑ y, V α y = ∑ y, V α (flip2 y) := (Fintype.sum_equiv flip2 _ _ fun _ ↦ rfl).symm
          _ = - ∑ y, V α y := by
            simp_rw [hV_bool α, hspin, mul_neg, Finset.sum_neg_distrib]
      linarith
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hV_bool, spin2Fn, dite_eq_right h2, mul_zero]
  have hmarg : ∀ q : Chain1 horn2, ∀ z : Microstate (fun _ : Fin 4 ↦ Bool) q.1.2.1,
      marginal q.2.subset (V q.1.1) z =
        if (2 : Fin 4) ∈ q.1.2.1 then
          (Fintype.card (Microstate (fun _ : Fin 4 ↦ Bool) (q.1.1.1 \ q.1.2.1)) : ℝ) * V q.1.1
            (patchMicrostate q.2.subset z (fun _ ↦ false))
        else 0 := by
    intro q z
    rw [marginal_eq_sum_fiber]
    by_cases h2 : (2 : Fin 4) ∈ q.1.2.1
    · have hconst : ∀ w : Microstate (fun _ : Fin 4 ↦ Bool) (q.1.1.1 \ q.1.2.1),
          V q.1.1 (patchMicrostate q.2.subset z w) =
            V q.1.1 (patchMicrostate q.2.subset z (fun _ ↦ false)) := by
        intro w
        have h2p : (2 : Fin 4) ∈ q.1.1.1 := q.2.subset h2
        simp [hV_bool, spin2Fn, h2p, h2]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ite_eq_left h2]
    · by_cases h2a : (2 : Fin 4) ∈ q.1.1.1
      · have h2d : (2 : Fin 4) ∈ q.1.1.1 \ q.1.2.1 := Finset.mem_sdiff.mpr ⟨h2a, h2⟩
        let flip2 : Microstate (fun _ : Fin 4 ↦ Bool) (q.1.1.1 \ q.1.2.1) ≃
            Microstate (fun _ : Fin 4 ↦ Bool) (q.1.1.1 \ q.1.2.1) :=
          { toFun := fun w i ↦ if i.1 = 2 then !(w i) else w i
            invFun := fun w i ↦ if i.1 = 2 then !(w i) else w i
            left_inv := fun w ↦ funext fun i ↦ by dsimp only; split_ifs <;> simp
            right_inv := fun w ↦ funext fun i ↦ by dsimp only; split_ifs <;> simp }
        have hspin : ∀ w, spin2Fn (patchMicrostate q.2.subset z (flip2 w)) =
            -spin2Fn (patchMicrostate q.2.subset z w) := fun w ↦ by
          have hfl : flip2 w ⟨2, h2d⟩ = !(w ⟨2, h2d⟩) := rfl
          rw [spin2Fn, dite_eq_left h2a, spin2Fn, dite_eq_left h2a,
            patchMicrostate_of_notMem _ _ _ h2, patchMicrostate_of_notMem _ _ _ h2]
          change (if flip2 w ⟨2, h2d⟩ = true then -1 else 1) =
            -(if w ⟨2, h2d⟩ = true then -1 else 1)
          rw [hfl]
          cases w ⟨2, h2d⟩ <;> simp
        have hflip : (∑ w, V q.1.1 (patchMicrostate q.2.subset z w)) =
            - ∑ w, V q.1.1 (patchMicrostate q.2.subset z w) := by
          calc ∑ w, V q.1.1 (patchMicrostate q.2.subset z w)
              = ∑ w, V q.1.1 (patchMicrostate q.2.subset z (flip2 w)) :=
                (Fintype.sum_equiv flip2 _ _ fun _ ↦ rfl).symm
            _ = - ∑ w, V q.1.1 (patchMicrostate q.2.subset z w) := by
              simp_rw [hV_bool, hspin, mul_neg, Finset.sum_neg_distrib]
        rw [ite_eq_right h2]; linarith
      · rw [ite_eq_right h2]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        rw [hV_bool, spin2Fn, dite_eq_right h2a, mul_zero]
  dsimp only [gbpLinear]
  rw [havg p.1.1, havg p.1.2, zero_div, zero_div, sub_zero, sub_zero, hmarg p x]
  by_cases h2 : (2 : Fin 4) ∈ p.1.2.1
  · have hpos : (Fintype.card (Microstate (fun _ : Fin 4 ↦ Bool) (p.1.1.1 \ p.1.2.1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h2p : (2 : Fin 4) ∈ p.1.1.1 := p.2.subset h2
    rw [ite_eq_left h2, mul_div_cancel_left₀ _ hpos, hV_bool p.1.1, horn2_zeta0_horn2Dir p.1.2,
      show spin2Fn (patchMicrostate p.2.subset x (fun _ ↦ false)) = spin2Fn x by
        simp [spin2Fn, h2, h2p]]
    have hcoeff : ∀ q : Chain1 horn2, (2 : Fin 4) ∈ q.1.2.1 →
        ((if q.1.1.1 = {0, 1, 2} ∨ q.1.1.1 = {0, 2, 3} ∨ q.1.1.1 = {1, 2, 3} ∨
            q.1.1.1 = {0, 2} ∨ q.1.1.1 = {1, 2} ∨ q.1.1.1 = {2, 3} then (1 : ℤ) else 0) -
         (if q.1.2.1 = {0, 1, 2} ∨ q.1.2.1 = {0, 2, 3} ∨ q.1.2.1 = {1, 2, 3} ∨
            q.1.2.1 = {0, 2} ∨ q.1.2.1 = {1, 2} ∨ q.1.2.1 = {2, 3} then 1 else 0)) =
        horn2PhiWeight q := by decide
    have hcoeff_r :
        ((if p.1.1.1 = {0, 1, 2} ∨ p.1.1.1 = {0, 2, 3} ∨ p.1.1.1 = {1, 2, 3} ∨
            p.1.1.1 = {0, 2} ∨ p.1.1.1 = {1, 2} ∨ p.1.1.1 = {2, 3} then (1 : ℝ) else 0) -
         (if p.1.2.1 = {0, 1, 2} ∨ p.1.2.1 = {0, 2, 3} ∨ p.1.2.1 = {1, 2, 3} ∨
            p.1.2.1 = {0, 2} ∨ p.1.2.1 = {1, 2} ∨ p.1.2.1 = {2, 3} then 1 else 0)) =
        (horn2PhiWeight p : ℝ) := by
      have hz := congrArg (Int.cast (R := ℝ)) (hcoeff p h2)
      simpa only [Int.cast_sub, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using hz
    rw [← sub_mul, hcoeff_r]
  · rw [ite_eq_right h2, zero_div, zero_sub, horn2_zeta0_horn2Dir p.1.2, spin2Fn,
      dite_eq_right h2, mul_zero, neg_zero]
    have hw : ∀ q : Chain1 horn2, (2 : Fin 4) ∉ q.1.2.1 → horn2PhiWeight q = 0 := by decide
    simp [hw p h2]

private lemma spin2_extend_eq {α β : Finset (Fin 4)} (h : α ⊆ β) (c : ℤ)
    (hc : c ≠ 0 → (2 : Fin 4) ∈ α) (x : Microstate (fun _ : Fin 4 ↦ Bool) β) :
    extend h (fun y ↦ (c : ℝ) * spin2Fn y) x = (c : ℝ) * spin2Fn x := by
  by_cases hz : c = 0
  · simp [hz]
  · have h2 : (2 : Fin 4) ∈ α := hc hz
    have h2p : (2 : Fin 4) ∈ β := h h2
    simp only [extend_apply, spin2Fn, dite_eq_left h2, dite_eq_left h2p, restrict_apply]
    rfl

private lemma horn2_div1_spin2_eval (w : Chain1 horn2 → ℤ)
    (hw : ∀ p : Chain1 horn2, w p ≠ 0 → (2 : Fin 4) ∈ p.1.2.1)
    (c : ℝ) (hc : ∀ β : horn2,
      ((∑ α : {α : horn2 // β.1 ⊂ α.1}, w ⟨(α.1, β), α.2⟩ : ℤ) : ℝ) -
        ((∑ γ : {γ : horn2 // γ.1 ⊂ β.1}, w ⟨(β, γ.1), γ.2⟩ : ℤ) : ℝ) =
        c * (horn2DirWeight β.1 : ℝ))
    (β : horn2) (x : Microstate (fun _ : Fin 4 ↦ Bool) β.1) :
    div1 horn2 (fun _ : Fin 4 ↦ Bool) (fun p y ↦ (w p : ℝ) * spin2Fn y) β x =
      c * horn2Dir β x := by
  rw [div1_apply, horn2Dir]
  have h2 : ∀ γ : {γ : horn2 // γ.1 ⊂ β.1},
      extend γ.2.subset (fun y ↦ (w ⟨(β, γ.1), γ.2⟩ : ℝ) * spin2Fn y) x =
        (w ⟨(β, γ.1), γ.2⟩ : ℝ) * spin2Fn x :=
    fun γ ↦ spin2_extend_eq γ.2.subset (w ⟨(β, γ.1), γ.2⟩) (hw _) x
  simp_rw [h2]
  have hsum : (∑ α : {α : horn2 // β.1 ⊂ α.1}, (w ⟨(α.1, β), α.2⟩ : ℝ) * spin2Fn x) -
      (∑ γ : {γ : horn2 // γ.1 ⊂ β.1}, (w ⟨(β, γ.1), γ.2⟩ : ℝ) * spin2Fn x) =
      (((∑ α : {α : horn2 // β.1 ⊂ α.1}, w ⟨(α.1, β), α.2⟩ : ℤ) : ℝ) -
        ((∑ γ : {γ : horn2 // γ.1 ⊂ β.1}, w ⟨(β, γ.1), γ.2⟩ : ℤ) : ℝ)) * spin2Fn x := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, Int.cast_sum, Int.cast_sum, ← sub_mul]
  rw [hsum, hc β]
  ring

/-- On $\Lambda^2$, full Bethe diffusion `betheFlux` has stable eigenvalue `-3` along `horn2Dir` at
$u = 0$: $\frac{d}{dt}\big|_{t=0} \delta(\mathrm{betheFlux}(t \cdot v)) = -3 v$. -/
theorem horn2_div1_betheFlux_hasDerivAt (β : horn2)
    (x : Microstate (fun _ : Fin 4 ↦ Bool) β.1) :
    HasDerivAt (fun t : ℝ ↦
      div1 horn2 (fun _ : Fin 4 ↦ Bool) (betheFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x)
      (-3 * horn2Dir β x) 0 := by
  have hw2 : ∀ p : Chain1 horn2, horn2Moebius1Weight p ≠ 0 → (2 : Fin 4) ∈ p.1.2.1 := by decide
  have hzeta : zeta1 horn2 (fun _ : Fin 4 ↦ Bool)
      (fun p y ↦ (horn2Moebius1Weight p : ℝ) * spin2Fn y) =
      gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir := by
    rw [horn2_gbpLinear_eq]
    ext p x
    rw [zeta1_apply, Finset.sum_apply]
    have hterm : ∀ p' : Chain1 horn2,
        (if h : p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1 then
          extend h.2 (fun y ↦ (horn2Moebius1Weight p' : ℝ) * spin2Fn y) else 0) x =
          ((if p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1 then horn2Moebius1Weight p'
            else 0 : ℤ) : ℝ) * spin2Fn x := by
      intro p'
      by_cases h : p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1
      · rw [dite_eq_left h, ite_eq_left h, spin2_extend_eq h.2 (horn2Moebius1Weight p') (hw2 _) x]
      · rw [dite_eq_right h, ite_eq_right h, Pi.zero_apply, Int.cast_zero, zero_mul]
    simp_rw [hterm]
    have hsum : ∀ p : Chain1 horn2,
        (∑ p' : Chain1 horn2, if p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1 then
          horn2Moebius1Weight p' else 0) = horn2PhiWeight p := by decide
    have hz : (∑ p' : Chain1 horn2,
        ((if p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1 then
          horn2Moebius1Weight p' else 0 : ℤ) : ℝ)) = (horn2PhiWeight p : ℝ) := by
      simpa only [Int.cast_sum] using congrArg (Int.cast (R := ℝ)) (hsum p)
    rw [← Finset.sum_mul, hz]
  have hmoeb :
      moebius1 horn2 (fun _ : Fin 4 ↦ Bool) (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir) =
        fun p y ↦ (horn2Moebius1Weight p : ℝ) * spin2Fn y := by
    rw [← hzeta, moebius1_zeta1]
  have hdiv : div1 horn2 (fun _ : Fin 4 ↦ Bool)
      (moebius1 horn2 (fun _ : Fin 4 ↦ Bool)
        (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir)) β x =
      -3 * horn2Dir β x := by
    rw [hmoeb]
    refine horn2_div1_spin2_eval horn2Moebius1Weight hw2 (-3) (fun γ ↦ ?_) β x
    have hsum : ∀ δ : horn2,
        ((∑ α : {α : horn2 // δ.1 ⊂ α.1}, horn2Moebius1Weight ⟨(α.1, δ), α.2⟩) -
          ∑ γ' : {γ' : horn2 // γ'.1 ⊂ δ.1}, horn2Moebius1Weight ⟨(δ, γ'.1), γ'.2⟩ : ℤ) =
          -3 * horn2DirWeight δ.1 := by decide
    exact_mod_cast hsum γ
  have hL := linearMap_hasDerivAt
    ((div1 horn2 (fun _ : Fin 4 ↦ Bool)).comp (moebius1 horn2 (fun _ : Fin 4 ↦ Bool)))
    (fun t ↦ gbpFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir))
    (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir)
    (fun p y ↦ gbpFlux_smul_hasDerivAt horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir p y) β x
  simpa [betheFlux_apply, hdiv] using hL

/-- On $\Lambda^2$, base-fixed Bethe diffusion `betheFluxBaseFixed` has stable eigenvalue `-1` along
`horn2Dir` at $u = 0$: $\frac{d}{dt}\big|_{t=0} \delta(\phi^{\mathrm{base}}(t \cdot v)) = -v$. -/
theorem horn2_div1_betheFluxBaseFixed_hasDerivAt (β : horn2)
    (x : Microstate (fun _ : Fin 4 ↦ Bool) β.1) :
    HasDerivAt (fun t : ℝ ↦
      div1 horn2 (fun _ : Fin 4 ↦ Bool)
        (betheFluxBaseFixed horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x)
      (-horn2Dir β x) 0 := by
  have hw2 : ∀ p : Chain1 horn2, horn2BaseWeight p ≠ 0 → (2 : Fin 4) ∈ p.1.2.1 := by decide
  have hzeta : zeta1BaseFixed horn2 (fun _ : Fin 4 ↦ Bool)
      (fun p y ↦ (horn2BaseWeight p : ℝ) * spin2Fn y) =
      gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir := by
    rw [horn2_gbpLinear_eq]
    ext p x
    rw [zeta1BaseFixed_apply, Finset.sum_apply]
    have hterm : ∀ α' : {α' : horn2 // p.1.2.1 ⊂ α'.1},
        (if α'.1.1 ⊆ p.1.1.1 then (fun y ↦ (horn2BaseWeight ⟨(α'.1, p.1.2), α'.2⟩ : ℝ) * spin2Fn y)
          else 0) x =
          ((if α'.1.1 ⊆ p.1.1.1 then horn2BaseWeight ⟨(α'.1, p.1.2), α'.2⟩ else 0 : ℤ) : ℝ) *
            spin2Fn x := by
      intro α'; split_ifs <;> simp
    simp_rw [hterm]
    have hsum : ∀ p : Chain1 horn2,
        (∑ α' : {α' : horn2 // p.1.2.1 ⊂ α'.1},
          if α'.1.1 ⊆ p.1.1.1 then horn2BaseWeight ⟨(α'.1, p.1.2), α'.2⟩ else 0) =
          horn2PhiWeight p := by decide
    have hz : (∑ α' : {α' : horn2 // p.1.2.1 ⊂ α'.1},
        ((if α'.1.1 ⊆ p.1.1.1 then
          horn2BaseWeight ⟨(α'.1, p.1.2), α'.2⟩ else 0 : ℤ) : ℝ)) =
        (horn2PhiWeight p : ℝ) := by
      simpa only [Int.cast_sum] using congrArg (Int.cast (R := ℝ)) (hsum p)
    rw [← Finset.sum_mul, hz]
  have hmoeb : moebius1BaseFixed horn2 (fun _ : Fin 4 ↦ Bool)
      (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir) =
      fun p y ↦ (horn2BaseWeight p : ℝ) * spin2Fn y := by
    rw [← hzeta, moebius1BaseFixed_zeta1BaseFixed]
  have hdiv : div1 horn2 (fun _ : Fin 4 ↦ Bool)
      (moebius1BaseFixed horn2 (fun _ : Fin 4 ↦ Bool)
        (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir)) β x =
      -horn2Dir β x := by
    rw [hmoeb]
    have h1 := horn2_div1_spin2_eval horn2BaseWeight hw2 (-1) (fun γ ↦ by
      have hsum : ∀ δ : horn2, ((∑ α : {α : horn2 // δ.1 ⊂ α.1}, horn2BaseWeight ⟨(α.1, δ), α.2⟩) -
          ∑ γ' : {γ' : horn2 // γ'.1 ⊂ δ.1}, horn2BaseWeight ⟨(δ, γ'.1), γ'.2⟩ : ℤ) =
          -1 * horn2DirWeight δ.1 := by decide
      exact_mod_cast hsum γ) β x
    linarith
  have hL := linearMap_hasDerivAt
    ((div1 horn2 (fun _ : Fin 4 ↦ Bool)).comp (moebius1BaseFixed horn2 (fun _ : Fin 4 ↦ Bool)))
    (fun t ↦ gbpFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir))
    (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir)
    (fun p y ↦ gbpFlux_smul_hasDerivAt horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir p y) β x
  simpa [betheFluxBaseFixed_apply, hdiv] using hL

/-- On $\Lambda^2$, Bethe-number-scaled `algBFlux` ($c_\alpha \cdot \Phi_{\alpha\beta}$) has
unstable positive eigenvalue `+1` along `horn2Dir` at $u = 0$:
$\frac{d}{dt}\big|_{t=0} \delta(\mathrm{algBFlux}(t \cdot v)) = +v$. -/
theorem horn2_div1_algBFlux_hasDerivAt (β : horn2)
    (x : Microstate (fun _ : Fin 4 ↦ Bool) β.1) :
    HasDerivAt (fun t : ℝ ↦
      div1 horn2 (fun _ : Fin 4 ↦ Bool) (algBFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x)
      (horn2Dir β x) 0 := by
  let scaleMap : Cochain1 horn2 (fun _ : Fin 4 ↦ Bool) →ₗ[ℝ]
      Cochain1 horn2 (fun _ : Fin 4 ↦ Bool) :=
    { toFun := fun φ p ↦ (betheNumber horn2 p.1.1 : ℝ) • φ p
      map_add' := fun _ _ ↦ by ext p y; simp [mul_add]
      map_smul' := fun r φ ↦ by ext p y; simp; ring }
  let wAlgB (p : Chain1 horn2) : ℤ := horn2ExpectedBethe p.1.1 * horn2PhiWeight p
  have hw2 : ∀ p : Chain1 horn2, wAlgB p ≠ 0 → (2 : Fin 4) ∈ p.1.2.1 := by decide
  have hscale : scaleMap (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir) =
      fun p y ↦ (wAlgB p : ℝ) * spin2Fn y := by
    rw [horn2_gbpLinear_eq]
    ext p y
    change (betheNumber horn2 p.1.1 : ℝ) * ((horn2PhiWeight p : ℝ) * spin2Fn y) = _
    rw [horn2_betheNumber p.1.1]
    simp only [wAlgB, horn2ExpectedBethe, Int.cast_mul, mul_assoc]
  have hdiv : div1 horn2 (fun _ : Fin 4 ↦ Bool)
      (scaleMap (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir)) β x = horn2Dir β x := by
    rw [hscale]
    have h1 := horn2_div1_spin2_eval wAlgB hw2 1 (fun γ ↦ by
      have hsum : ∀ δ : horn2, ((∑ α : {α : horn2 // δ.1 ⊂ α.1}, wAlgB ⟨(α.1, δ), α.2⟩) -
          ∑ γ' : {γ' : horn2 // γ'.1 ⊂ δ.1}, wAlgB ⟨(δ, γ'.1), γ'.2⟩ : ℤ) =
          1 * horn2DirWeight δ.1 := by decide
      exact_mod_cast hsum γ) β x
    linarith
  have hL := linearMap_hasDerivAt ((div1 horn2 (fun _ : Fin 4 ↦ Bool)).comp scaleMap)
    (fun t ↦ gbpFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir))
    (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir)
    (fun p y ↦ gbpFlux_smul_hasDerivAt horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir p y) β x
  have hfun : (fun t : ℝ ↦ ((div1 horn2 (fun _ : Fin 4 ↦ Bool)).comp scaleMap)
      (gbpFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x) =
      fun t ↦ div1 horn2 (fun _ : Fin 4 ↦ Bool)
        (algBFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x := by
    ext t
    rw [LinearMap.comp_apply]
    congr 2
  rw [LinearMap.comp_apply, hdiv] at hL
  rw [← hfun]
  exact hL

/-- On $\Lambda^2$, unregularized `gbpFlux` has non-zero linearized divergence `6 * (-1)^{x_2}` at
the center vertex `{2}` even though `horn2Dir {2} = 0`. -/
theorem horn2_div1_gbpFlux_hasDerivAt_center
    (x : Microstate (fun _ : Fin 4 ↦ Bool) ({2} : Finset (Fin 4))) :
    HasDerivAt (fun t : ℝ ↦
      div1 horn2 (fun _ : Fin 4 ↦ Bool) (gbpFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir))
        ⟨{2}, by decide⟩ x)
      (6 * (if x ⟨2, by decide⟩ then -1 else 1)) 0 := by
  have hw2 : ∀ p : Chain1 horn2, horn2PhiWeight p ≠ 0 → (2 : Fin 4) ∈ p.1.2.1 := by decide
  have hdiv : div1 horn2 (fun _ : Fin 4 ↦ Bool)
      (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir) ⟨{2}, by decide⟩ x =
      6 * (if x ⟨2, by decide⟩ then -1 else 1) := by
    rw [horn2_gbpLinear_eq, div1_apply]
    have h2 : ∀ γ : {γ : horn2 // γ.1 ⊂ ({2} : Finset (Fin 4))},
        extend γ.2.subset
          (fun y ↦ (horn2PhiWeight ⟨(⟨{2}, by decide⟩, γ.1), γ.2⟩ : ℝ) * spin2Fn y) x =
          (horn2PhiWeight ⟨(⟨{2}, by decide⟩, γ.1), γ.2⟩ : ℝ) * spin2Fn x :=
      fun γ ↦ spin2_extend_eq γ.2.subset _ (hw2 _) x
    simp_rw [h2]
    have hsum_int : ((∑ α : {α : horn2 // ({2} : Finset (Fin 4)) ⊂ α.1},
          horn2PhiWeight ⟨(α.1, ⟨{2}, by decide⟩), α.2⟩) -
        ∑ γ : {γ : horn2 // γ.1 ⊂ ({2} : Finset (Fin 4))},
          horn2PhiWeight ⟨(⟨{2}, by decide⟩, γ.1), γ.2⟩ : ℤ) = 6 := by decide
    have hz : ((∑ α : {α : horn2 // ({2} : Finset (Fin 4)) ⊂ α.1},
          (horn2PhiWeight ⟨(α.1, ⟨{2}, by decide⟩), α.2⟩ : ℝ)) -
        ∑ γ : {γ : horn2 // γ.1 ⊂ ({2} : Finset (Fin 4))},
          (horn2PhiWeight ⟨(⟨{2}, by decide⟩, γ.1), γ.2⟩ : ℝ)) = 6 := by
      exact_mod_cast hsum_int
    have hspin : spin2Fn x = if x ⟨2, by decide⟩ then -1 else 1 := by
      simp [spin2Fn, show (2 : Fin 4) ∈ ({2} : Finset (Fin 4)) by decide]
    have hrew : (∑ α : {α : horn2 // ({2} : Finset (Fin 4)) ⊂ α.1},
          (horn2PhiWeight ⟨(α.1, ⟨{2}, by decide⟩), α.2⟩ : ℝ) * spin2Fn x) -
        (∑ γ : {γ : horn2 // γ.1 ⊂ ({2} : Finset (Fin 4))},
          (horn2PhiWeight ⟨(⟨{2}, by decide⟩, γ.1), γ.2⟩ : ℝ) * spin2Fn x) =
        6 * (if x ⟨2, by decide⟩ then -1 else 1) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, hz, hspin]
    exact hrew
  have hL := linearMap_hasDerivAt (div1 horn2 (fun _ : Fin 4 ↦ Bool))
    (fun t ↦ gbpFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir))
    (gbpLinear horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir)
    (fun p y ↦ gbpFlux_smul_hasDerivAt horn2 (fun _ : Fin 4 ↦ Bool) horn2Dir p y)
    ⟨{2}, by decide⟩ x
  simpa [hdiv] using hL

/-- On $\Lambda^2$, Bethe-number-scaled `algBFlux` does not coincide with `betheFlux`
(`moebius1`). -/
theorem horn2_algBFlux_ne_betheFlux :
    ∃ u : Potential0 horn2 (fun _ : Fin 4 ↦ Bool),
      algBFlux horn2 (fun _ : Fin 4 ↦ Bool) u ≠ betheFlux horn2 (fun _ : Fin 4 ↦ Bool) u := by
  by_contra h
  push Not at h
  let β : horn2 := ⟨{0, 2}, by decide⟩
  let x : Microstate (fun _ : Fin 4 ↦ Bool) β.1 := fun _ ↦ false
  have heq : (fun t : ℝ ↦ div1 horn2 (fun _ : Fin 4 ↦ Bool)
        (algBFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x) =
      fun t : ℝ ↦ div1 horn2 (fun _ : Fin 4 ↦ Bool)
        (betheFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x :=
    funext fun t ↦ by rw [h (t • horn2Dir)]
  have d1 := horn2_div1_algBFlux_hasDerivAt β x
  have d2 := horn2_div1_betheFlux_hasDerivAt β x
  rw [heq] at d1
  have hval : horn2Dir β x = -3 * horn2Dir β x := d1.unique d2
  have hnonzero : horn2Dir β x = 1 := by simp [horn2Dir, horn2DirWeight, spin2Fn, β]
  linarith

/-- On $\Lambda^2$, Bethe-number-scaled `algBFlux` does not coincide with `betheFluxBaseFixed`
(`moebius1BaseFixed`). -/
theorem horn2_algBFlux_ne_betheFluxBaseFixed :
    ∃ u : Potential0 horn2 (fun _ : Fin 4 ↦ Bool),
      algBFlux horn2 (fun _ : Fin 4 ↦ Bool) u ≠
        betheFluxBaseFixed horn2 (fun _ : Fin 4 ↦ Bool) u := by
  by_contra h
  push Not at h
  let β : horn2 := ⟨{0, 2}, by decide⟩
  let x : Microstate (fun _ : Fin 4 ↦ Bool) β.1 := fun _ ↦ false
  have heq : (fun t : ℝ ↦ div1 horn2 (fun _ : Fin 4 ↦ Bool)
        (algBFlux horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x) =
      fun t : ℝ ↦ div1 horn2 (fun _ : Fin 4 ↦ Bool)
        (betheFluxBaseFixed horn2 (fun _ : Fin 4 ↦ Bool) (t • horn2Dir)) β x :=
    funext fun t ↦ by rw [h (t • horn2Dir)]
  have d1 := horn2_div1_algBFlux_hasDerivAt β x
  have d2 := horn2_div1_betheFluxBaseFixed_hasDerivAt β x
  rw [heq] at d1
  have hval : horn2Dir β x = -horn2Dir β x := d1.unique d2
  have hnonzero : horn2Dir β x = 1 := by simp [horn2Dir, horn2DirWeight, spin2Fn, β]
  linarith

end Horn2Benchmark

end Papers.arxiv_2107_12230
