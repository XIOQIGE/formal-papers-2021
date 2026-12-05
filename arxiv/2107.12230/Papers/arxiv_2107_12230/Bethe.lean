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

public import Papers.arxiv_2107_12230.Diffusions

import Mathlib.Data.Finset.Card

/-!
# Bethe Numbers, Bethe Free Energy, and Higher-Degree Zeta/Möbius Automorphisms

Combinatorial Bethe numbers, Bethe entropy and Bethe free energy, and degree-$n$ and degree-$1$
zeta/Möbius automorphisms from Section 4 of *Belief Propagation as Diffusion* (`arXiv:2107.12230v1`,
Olivier Peltre).

## Main declarations

- `Papers.arxiv_2107_12230.betheNumber`, `sum_betheNumber_eq_one`, `betheNumber_unique`,
  `betheNumber_eq_one_of_isMax`, `betheNumber_graph_edge`, `betheNumber_graph_vertex`:
  combinatorial Bethe numbers $c_\alpha \in \mathbb{Z}$ uniquely satisfying
  $\sum_{\alpha \supseteq \beta} c_\alpha = 1$.
- `Papers.arxiv_2107_12230.localEntropy`, `betheEntropy`, `betheFreeEnergy`,
  `sum_betheNumber_extendGlobal_zeta0_eq_zetaOmega`, `betheFreeEnergy_gibbsBelief`: exact Bethe
  energy, entropy, and Bethe free energy identities.
- `Papers.arxiv_2107_12230.zetaCochain`, `moebiusCochain`, `zetaCochainLinearEquiv`,
  `zeta1`, `moebius1`, `zeta1LinearEquiv`: degree-$n$ and degree-$1$ zeta and Möbius automorphisms
  on `Cochain K E n` and `Cochain1 K E`.
- `Papers.arxiv_2107_12230.zeta1BaseFixed`, `moebius1BaseFixed`,
  `zeta1BaseFixedLinearEquiv`, `sum_incoming_moebius1BaseFixed`, `div1_moebius1BaseFixed_apply`:
  base-fixed degree-$1$ Möbius inversion whose incoming divergence coefficients equal the Bethe
  numbers $c_\alpha$.

## Source correspondence

- Section 4 (`main.tex`, lines 500–503, 519–530, 540–545, 612–613):
  - Bethe numbers & free energy (lines 522–530, 540–545, 612–613): `betheNumber`,
    `sum_betheNumber_eq_one`, `betheNumber_unique`, `betheNumber_eq_one_of_isMax`,
    `betheNumber_graph_edge`, `betheNumber_graph_vertex`, `localEntropy`, `betheEntropy`,
    `betheFreeEnergy`, `sum_betheNumber_extendGlobal_zeta0_eq_zetaOmega`,
    `betheFreeEnergy_gibbsBelief`.
  - Degree-$n$ & degree-$1$ Möbius automorphisms (lines 500–503, 519–524): `zetaCochain`,
    `moebiusCochain`, `zetaCochainLinearEquiv`, `zeta1`, `moebius1`, `zeta1LinearEquiv`,
    `zeta1BaseFixed`, `moebius1BaseFixed`, `zeta1BaseFixedLinearEquiv`,
    `sum_incoming_moebius1BaseFixed`, `div1_moebius1BaseFixed_apply`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2107_12230

/-! ### 1. Bethe Numbers, Bethe Entropy, and Bethe Free Energy -/

section BetheNumbers

variable {Ω : Type*}

/-- Combinatorial Bethe number $c_\alpha \in \mathbb{Z}$ on a finite hypergraph `K`, defined via
Rota's Möbius function as $c_\alpha = \sum_{\beta \in K} \mu_K(\alpha, \beta)$. -/
noncomputable def betheNumber [DecidableEq Ω] (K : Finset (Finset Ω)) (α : K) : ℤ :=
  ∑ β : K, IncidenceAlgebra.mu ℤ α β

/-- Definitional unfolding of `betheNumber`. -/
lemma betheNumber_def [DecidableEq Ω] (K : Finset (Finset Ω)) (α : K) :
    betheNumber K α = ∑ β : K, IncidenceAlgebra.mu ℤ α β := rfl

/-- Superset-restricted formula $c_\alpha = \sum_{\beta \supseteq \alpha} \mu_K(\alpha, \beta)$.
-/
lemma betheNumber_eq_sum_superset [DecidableEq Ω] (K : Finset (Finset Ω)) (α : K) :
    betheNumber K α =
      ∑ β : K, if α.1 ⊆ β.1 then IncidenceAlgebra.mu ℤ α β else 0 := by
  rw [betheNumber_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases h : α.1 ⊆ β.1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact IncidenceAlgebra.apply_eq_zero_of_not_le (show ¬ α ≤ β from h) (IncidenceAlgebra.mu ℤ)

private lemma sum_Ici_eq_sum_subset [DecidableEq Ω] (K : Finset (Finset Ω))
    [LocallyFiniteOrderTop K] (β : K) (f : K → ℤ) :
    (∑ α ∈ Finset.Ici β, f α) = ∑ α : K, if β.1 ⊆ α.1 then f α else 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici β))]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hle : β.1 ⊆ α.1 := (Finset.mem_Ici (α := K)).mp hα
    exact (ite_eq_left hle).symm
  · intro α _ hα
    have hnot : ¬ β.1 ⊆ α.1 := fun hsub ↦ hα ((Finset.mem_Ici (α := K)).mpr hsub)
    exact ite_eq_right hnot

/-- Defining Bethe-number identity: $\sum_{\alpha \in K,\, \beta \subseteq \alpha} c_\alpha = 1$
for all $\beta \in K$. -/
theorem sum_betheNumber_eq_one [DecidableEq Ω] (K : Finset (Finset Ω)) (β : K) :
    (∑ α : K, if β.1 ⊆ α.1 then betheNumber K α else 0) = 1 := by
  classical
  let _ : LocallyFiniteOrderTop K :=
    LocallyFiniteOrderTop.ofIci K (fun γ ↦ Finset.univ.filter fun δ : K ↦ γ ≤ δ)
      (by intro γ δ; simp)
  have hinv :
      ∀ α : K, betheNumber K α = ∑ γ ∈ Finset.Ici α, IncidenceAlgebra.mu ℤ α γ • (1 : ℤ) := by
    intro α
    rw [betheNumber_eq_sum_superset, ← sum_Ici_eq_sum_subset K α (IncidenceAlgebra.mu ℤ α)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_eq_mul, mul_one]
  have hsum := ((IncidenceAlgebra.moebius_inversion_top_iff (α := K) (M := ℤ)
    (f := betheNumber K) (g := fun _ ↦ (1 : ℤ))).mpr hinv) β
  rw [← sum_Ici_eq_sum_subset K β (betheNumber K), ← hsum]

/-- Uniqueness of Bethe numbers: any family $(c_\alpha) \in \mathbb{Z}^K$ satisfying
$\sum_{\alpha \supseteq \beta} c_\alpha = 1$ for all $\beta \in K$ coincides with
`betheNumber K`. -/
theorem betheNumber_unique [DecidableEq Ω] (K : Finset (Finset Ω)) {c : K → ℤ}
    (hc : ∀ β : K, (∑ α : K, if β.1 ⊆ α.1 then c α else 0) = 1) (α : K) :
    c α = betheNumber K α := by
  classical
  let _ : LocallyFiniteOrderTop K :=
    LocallyFiniteOrderTop.ofIci K (fun γ ↦ Finset.univ.filter fun δ : K ↦ γ ≤ δ)
      (by intro γ δ; simp)
  have hfwd : ∀ β : K, (1 : ℤ) = ∑ γ ∈ Finset.Ici β, c γ := fun β ↦ by
    rw [← hc β, sum_Ici_eq_sum_subset K β c]
  have hinv := (IncidenceAlgebra.moebius_inversion_top_iff (α := K) (M := ℤ)
    (f := c) (g := fun _ ↦ (1 : ℤ))).mp hfwd α
  rw [hinv, betheNumber_eq_sum_superset, ← sum_Ici_eq_sum_subset K α (IncidenceAlgebra.mu ℤ α)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [smul_eq_mul, mul_one]

/-- Every maximal face `α ∈ K` has Bethe number $c_\alpha = 1$. -/
lemma betheNumber_eq_one_of_isMax [DecidableEq Ω] (K : Finset (Finset Ω)) {α : K}
    (hmax : ∀ β : K, α.1 ⊆ β.1 → β = α) :
    betheNumber K α = 1 := by
  rw [betheNumber_eq_sum_superset, Finset.sum_eq_single α]
  · rw [ite_eq_left Finset.Subset.rfl, IncidenceAlgebra.mu_self]
  · intro β _ hβα
    have hnot : ¬ α.1 ⊆ β.1 := fun hsub ↦ hβα (hmax β hsub)
    rw [ite_eq_right hnot]
  · simp

/-- On a simple-graph complex (`α.card ≤ 2` for all `α ∈ K`), every edge (`α.1.card = 2`) has
Bethe number $c_\alpha = 1$. -/
lemma betheNumber_graph_edge [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) {α : K} (hcard : α.1.card = 2) :
    betheNumber K α = 1 := by
  refine betheNumber_eq_one_of_isMax K fun β hsub ↦ ?_
  have hle : β.1.card ≤ 2 := hK β.1 β.2
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- On a simple-graph complex, every vertex `v ∈ K` (`v.1.card = 1`) has Bethe number
$c_v = 1 - \deg(v)$, where $\deg(v)$ is the number of edges containing $v$. -/
lemma betheNumber_graph_vertex [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) {v : K} (hcard : v.1.card = 1) :
    betheNumber K v = 1 - ((Finset.univ.filter fun e : K ↦ v.1 ⊂ e.1).card : ℤ) := by
  classical
  have hsum := sum_betheNumber_eq_one K v
  let E_v : Finset K := Finset.univ.filter fun e : K ↦ v.1 ⊂ e.1
  have hsplit : (∑ α : K, if v.1 ⊆ α.1 then betheNumber K α else 0) =
      betheNumber K v + ∑ e ∈ E_v, betheNumber K e := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun α : K ↦ if v.1 ⊆ α.1 then betheNumber K α else 0) (Finset.mem_univ v),
      ite_eq_left Finset.Subset.rfl]
    congr 1
    rw [← Finset.sum_subset (s₁ := E_v) (s₂ := Finset.univ.erase v)]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      exact ite_eq_left (Finset.mem_filter.mp he).2.subset
    · intro e he
      have hss : v.1 ⊂ e.1 := (Finset.mem_filter.mp he).2
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hss.ne' (congrArg Subtype.val hEq), Finset.mem_univ e⟩
    · intro e he hnot
      have hne : e ≠ v := (Finset.mem_erase.mp he).1
      have hnot_sub : ¬ v.1 ⊆ e.1 := fun hsub ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hne (Subtype.ext hEq.symm)⟩⟩)
      exact ite_eq_right hnot_sub
  have hedges : (∑ e ∈ E_v, betheNumber K e) = (E_v.card : ℤ) := by
    calc ∑ e ∈ E_v, betheNumber K e
      _ = ∑ _e ∈ E_v, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hss : v.1 ⊂ e.1 := (Finset.mem_filter.mp he).2
          have hlt : v.1.card < e.1.card := Finset.card_lt_card hss
          have hle : e.1.card ≤ 2 := hK e.1 e.2
          exact betheNumber_graph_edge hK (by omega)
      _ = (E_v.card : ℤ) := by simp
  rw [hsplit, hedges] at hsum
  dsimp only [E_v] at hsum
  omega

/-- Exact Bethe energy conservation: $\sum_{\alpha \in K} c_\alpha \, j_{\Omega\alpha}
(\zeta_0(u)_\alpha) = \zeta_\Omega(u)$. -/
theorem sum_betheNumber_extendGlobal_zeta0_eq_zetaOmega [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) (u : Potential0 K E) :
    (∑ α : K, (betheNumber K α : ℝ) • extendGlobal α.1 (zeta0 K E u α)) = zetaOmega K E u := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extendGlobal_apply, zeta0_apply,
    zetaOmega_apply]
  have hrew :
      (∑ α : K, (betheNumber K α : ℝ) *
        ∑ β : K, (if h : β.1 ⊆ α.1 then extend h (u β) else 0) (restrictGlobal α.1 x)) =
      ∑ α : K, ∑ β : K,
        if β.1 ⊆ α.1 then (betheNumber K α : ℝ) * u β (restrictGlobal β.1 x) else 0 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases h : β.1 ⊆ α.1
    · rw [dite_eq_left h, ite_eq_left h, extend_apply]
      rfl
    · rw [dite_eq_right h, ite_eq_right h, Pi.zero_apply, mul_zero]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hfactor :
      (∑ α : K, if β.1 ⊆ α.1 then (betheNumber K α : ℝ) * u β (restrictGlobal β.1 x) else 0) =
      (∑ α : K, if β.1 ⊆ α.1 then (betheNumber K α : ℝ) else 0) * u β (restrictGlobal β.1 x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs <;> simp
  have hone : (∑ α : K, if β.1 ⊆ α.1 then (betheNumber K α : ℝ) else 0) = 1 := by
    have hz : ((∑ α : K, if β.1 ⊆ α.1 then betheNumber K α else 0 : ℤ) : ℝ) = (1 : ℤ) :=
      congrArg Int.cast (sum_betheNumber_eq_one K β)
    simpa [Int.cast_sum] using hz
  rw [hfactor, hone, one_mul]

/-- Local Shannon entropy $S_\alpha(q_\alpha) = -\sum_{x_\alpha} q_\alpha(x_\alpha) \ln
q_\alpha(x_\alpha)$. -/
noncomputable def localEntropy {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (qα : Observable E α) : ℝ := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  exact -∑ x : Microstate E α, qα x * Real.log (qα x)

/-- Definitional unfolding of `localEntropy`. -/
lemma localEntropy_def {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    [Fintype (Microstate E α)] (qα : Observable E α) :
    localEntropy α qα = -∑ x : Microstate E α, qα x * Real.log (qα x) := by
  classical
  dsimp [localEntropy]
  exact congrArg Neg.neg (@Fintype.sum_equiv _ _ ℝ Pi.instFintype ‹_› _
    (Equiv.refl (Microstate E α)) _ _ fun _ ↦ rfl)

/-- Bethe entropy approximation $\check{S}(q) = \sum_{\alpha \in K} c_\alpha S_\alpha(q_\alpha)$.
-/
noncomputable def betheEntropy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (q : Potential0 K E) : ℝ :=
  ∑ α : K, (betheNumber K α : ℝ) * localEntropy α.1 (q α)

/-- Bethe free energy $\check{\mathcal{F}}(u, q) = \sum_{\alpha \in K} c_\alpha
\langle q_\alpha, \zeta_0(u)_\alpha \rangle - \check{S}(q)$. -/
noncomputable def betheFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u q : Potential0 K E) : ℝ :=
  (∑ α : K, (betheNumber K α : ℝ) * localBracket α.1 (q α) (zeta0 K E u α)) -
    betheEntropy K E q

/-- Bethe average of effective local Hamiltonians equals the potential duality pairing $\langle q,
u \rangle$ whenever $q \in \ker d_0$ (in particular for consistent beliefs $q \in \Gamma$). -/
lemma sum_betheNumber_localBracket_zeta0_eq_bracket0 [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (u : Potential0 K E) {q : Potential0 K E}
    (hq : diff0 K E q = 0) :
    (∑ α : K, (betheNumber K α : ℝ) * localBracket α.1 (q α) (zeta0 K E u α)) =
      bracket0 K E q u := by
  classical
  have hcons := (diff0_eq_zero_iff K E).mp hq
  have hterm : ∀ α : K,
      (betheNumber K α : ℝ) * localBracket α.1 (q α) (zeta0 K E u α) =
        ∑ β : K, if β.1 ⊆ α.1 then
          (betheNumber K α : ℝ) * localBracket β.1 (q β) (u β) else 0 := by
    intro α
    rw [zeta0_apply]
    have hsum : localBracket α.1 (q α)
        (∑ β : K, if h : β.1 ⊆ α.1 then extend h (u β) else 0) =
        ∑ β : K, if β.1 ⊆ α.1 then localBracket β.1 (q β) (u β) else 0 := by
      let _ : Fintype (Microstate E α.1) := Pi.instFintype
      simp_rw [localBracket_def, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases h : β.1 ⊆ α.1
      · have hdu := (duality_marginal_extend h (q α) (u β)).symm
        rw [← hcons h] at hdu
        let _ : Fintype (Microstate E β.1) := Pi.instFintype
        rw [dite_eq_left h, ite_eq_left h]
        simpa [localBracket_def] using hdu
      · simp [h]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm, bracket0_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hfactor :
      (∑ α : K, if β.1 ⊆ α.1 then (betheNumber K α : ℝ) * localBracket β.1 (q β) (u β) else 0) =
      (∑ α : K, if β.1 ⊆ α.1 then (betheNumber K α : ℝ) else 0) * localBracket β.1 (q β) (u β) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs <;> simp
  have hone : (∑ α : K, if β.1 ⊆ α.1 then (betheNumber K α : ℝ) else 0) = 1 := by
    have hz : ((∑ α : K, if β.1 ⊆ α.1 then betheNumber K α else 0 : ℤ) : ℝ) = (1 : ℤ) :=
      congrArg Int.cast (sum_betheNumber_eq_one K β)
    simpa [Int.cast_sum] using hz
  rw [hfactor, hone, one_mul]

/-- Bethe free energy on consistent densities equals $\langle q, u \rangle - \check{S}(q)$. -/
lemma betheFreeEnergy_eq_bracket0_sub_betheEntropy [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (u : Potential0 K E) {q : Potential0 K E}
    (hq : diff0 K E q = 0) :
    betheFreeEnergy K E u q = bracket0 K E q u - betheEntropy K E q := by
  rw [betheFreeEnergy, sum_betheNumber_localBracket_zeta0_eq_bracket0 K E u hq]

/-- Bethe free energy evaluated at local Gibbs beliefs $q(u)$ equals the Bethe-weighted sum of
local free energies $\sum_{\alpha \in K} c_\alpha F_\alpha(\zeta_0(u)_\alpha)$. -/
theorem betheFreeEnergy_gibbsBelief [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) :
    betheFreeEnergy K E u (gibbsBelief K E u) =
      ∑ α : K, (betheNumber K α : ℝ) * localFreeEnergy α.1 (zeta0 K E u α) := by
  classical
  rw [betheFreeEnergy, betheEntropy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← mul_sub]
  congr 1
  let _ : Fintype (Microstate E α.1) := Pi.instFintype
  have hdist : ProbabilityTheory.IsProbDist (gibbsBelief K E u α) :=
    localGibbsDist_isProbDist α.1 (zeta0 K E u α)
  have hlog : ∀ x : Microstate E α.1,
      Real.log (gibbsBelief K E u α x) =
        localFreeEnergy α.1 (zeta0 K E u α) - zeta0 K E u α x := by
    intro x
    rw [gibbsBelief_apply, localGibbsDist_apply, localFreeEnergy_def,
      Real.log_mul (inv_pos.mpr (localPartitionFn_pos _ _)).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  rw [localBracket_def, localEntropy_def, sub_neg_eq_add, ← Finset.sum_add_distrib]
  have hsum_eq :
      (∑ x : Microstate E α.1,
        (gibbsBelief K E u α x * zeta0 K E u α x +
          gibbsBelief K E u α x * Real.log (gibbsBelief K E u α x))) =
      ∑ x : Microstate E α.1, gibbsBelief K E u α x * localFreeEnergy α.1 (zeta0 K E u α) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hlog x]
    ring
  rw [hsum_eq, ← Finset.sum_mul, hdist.sum_eq_one, one_mul]

end BetheNumbers

/-! ### 2. Degree-$n$ and Degree-$1$ Zeta and Möbius Automorphisms on Cochains -/

section ChainAutomorphisms

variable {Ω : Type*}

/-- Equality on `Chain K n` expressed componentwise. -/
lemma chain_ext_iff {K : Finset (Finset Ω)} {n : ℕ} {c₁ c₂ : Chain K n} :
    c₁ = c₂ ↔ ∀ i : Fin (n + 1), c₁.1 i = c₂.1 i :=
  ⟨fun h i ↦ congrArg (fun c : Chain K n ↦ c.1 i) h, Chain.ext⟩

/-- Decidable equality on `Chain K n` whenever `Ω` has decidable equality. -/
instance instDecidableEqChain [DecidableEq Ω] (K : Finset (Finset Ω)) (n : ℕ) :
    DecidableEq (Chain K n) :=
  fun _ _ ↦ decidable_of_iff _ chain_ext_iff.symm

/-- Componentwise inclusion partial order on `Chain K n`: $c_1 \le c_2 \iff \forall i,\,
(c_1)_i \subseteq (c_2)_i$. -/
instance instPartialOrderChain (K : Finset (Finset Ω)) (n : ℕ) : PartialOrder (Chain K n) :=
  PartialOrder.lift (fun c : Chain K n ↦ c.1) (fun _ _ h ↦ Chain.ext (congrFun h))

/-- Decidable order relation on `Chain K n`. -/
instance instDecidableLEChain [DecidableEq Ω] (K : Finset (Finset Ω)) (n : ℕ) :
    DecidableLE (Chain K n) :=
  fun c₁ c₂ ↦ inferInstanceAs (Decidable (∀ i : Fin (n + 1), (c₁.1 i).1 ⊆ (c₂.1 i).1))

/-- Locally finite order structure on `Chain K n` for finite hypergraphs `K`. -/
instance instLocallyFiniteOrderChain [DecidableEq Ω] (K : Finset (Finset Ω)) (n : ℕ) :
    LocallyFiniteOrder (Chain K n) :=
  LocallyFiniteOrder.ofIcc' (Chain K n)
    (fun a b ↦ Finset.univ.filter fun c : Chain K n ↦ a ≤ c ∧ c ≤ b)
    (by intro a b c; simp)

/-- Characterization of `c₁ ≤ c₂` in `Chain K n`. -/
lemma chain_le_iff {K : Finset (Finset Ω)} {n : ℕ} {c₁ c₂ : Chain K n} :
    c₁ ≤ c₂ ↔ ∀ i : Fin (n + 1), (c₁.1 i).1 ⊆ (c₂.1 i).1 := Iff.rfl

/-- Degree-$n$ zeta transform $\zeta_n : A_n \to A_n$ defined by
$\zeta_n(\varphi)_c = \sum_{c' \le c} j_{c_n, c'_n}(\varphi_{c'})$. -/
def zetaCochain [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ) :
    Cochain K E n →ₗ[ℝ] Cochain K E n where
  toFun φ c := ∑ c' : Chain K n, if h : c' ≤ c then extend (h (Fin.last n)) (φ c') else 0
  map_add' φ₁ φ₂ := by
    ext c x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    split_ifs <;> simp
  map_smul' r φ := by
    ext c x
    simp only [Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    split_ifs <;> simp

/-- Pointwise chain evaluation of `zetaCochain`. -/
lemma zetaCochain_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ)
    (φ : Cochain K E n) (c : Chain K n) :
    zetaCochain K E n φ c =
      ∑ c' : Chain K n, if h : c' ≤ c then extend (h (Fin.last n)) (φ c') else 0 := rfl

/-- Degree-$n$ Möbius transform $\mu_n : A_n \to A_n$ defined by
$\mu_n(\Phi)_c = \sum_{c' \le c} \mu_{\mathrm{Ch}_n(K)}(c', c) j_{c_n, c'_n}(\Phi_{c'})$. -/
noncomputable def moebiusCochain [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ) :
    Cochain K E n →ₗ[ℝ] Cochain K E n where
  toFun Φ c :=
    ∑ c' : Chain K n,
      if h : c' ≤ c then (IncidenceAlgebra.mu ℤ c' c : ℝ) • extend (h (Fin.last n)) (Φ c') else 0
  map_add' Φ₁ Φ₂ := by
    ext c x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    split_ifs <;> simp [mul_add]
  map_smul' r Φ := by
    ext c x
    simp only [Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, map_smul]; ring
    · simp

/-- Pointwise chain evaluation of `moebiusCochain`. -/
lemma moebiusCochain_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ)
    (Φ : Cochain K E n) (c : Chain K n) :
    moebiusCochain K E n Φ c =
      ∑ c' : Chain K n,
        if h : c' ≤ c then (IncidenceAlgebra.mu ℤ c' c : ℝ) • extend (h (Fin.last n)) (Φ c')
        else 0 := rfl

private lemma sum_Icc_collapse {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [Fintype α] [DecidableEq α] (c : α) (w : α → α → ℝ) (v : α → ℝ)
    (hw_sum : ∀ e : α, (∑ d ∈ Finset.Icc e c, w e d) = if e = c then 1 else 0)
    (hle : ∀ e d : α, w e d ≠ 0 → e ≤ d ∧ d ≤ c) :
    (∑ d : α, ∑ e : α, w e d * v e) = v c := by
  classical
  rw [Finset.sum_comm]
  have hinner : ∀ e : α, (∑ d : α, w e d * v e) =
      if e ≤ c then (∑ d ∈ Finset.Icc e c, w e d) * v e else 0 := by
    intro e
    by_cases hec : e ≤ c
    · have hsub : (∑ d : α, w e d * v e) = ∑ d ∈ Finset.Icc e c, w e d * v e := by
        refine (Finset.sum_subset (Finset.subset_univ (Finset.Icc e c)) ?_).symm
        intro d _ hd
        have hzero : w e d = 0 := by
          by_contra hne
          exact hd (Finset.mem_Icc.mpr (hle e d hne))
        rw [hzero, zero_mul]
      rw [ite_eq_left hec, Finset.sum_mul, hsub]
    · rw [ite_eq_right hec]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hzero : w e d = 0 := by
        by_contra hne
        have ⟨h1, h2⟩ := hle e d hne
        exact hec (h1.trans h2)
      rw [hzero, zero_mul]
  simp_rw [hinner, hw_sum]
  rw [Finset.sum_eq_single c]
  · rw [ite_eq_left le_rfl, ite_eq_left rfl, one_mul]
  · intro e _ hec
    split_ifs <;> simp
  · simp

/-- Left inverse identity $\mu_n(\zeta_n(\varphi)) = \varphi$ on $A_n$. -/
@[simp]
lemma moebiusCochain_zetaCochain [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ)
    (φ : Cochain K E n) :
    moebiusCochain K E n (zetaCochain K E n φ) = φ := by
  classical
  ext c x
  simp only [moebiusCochain_apply, zetaCochain_apply, Finset.sum_apply]
  have hrew :
      (∑ d : Chain K n, (if h : d ≤ c then
        (IncidenceAlgebra.mu ℤ d c : ℝ) • extend (h (Fin.last n))
          (∑ e : Chain K n, if he : e ≤ d then extend (he (Fin.last n)) (φ e) else 0) else 0) x) =
      ∑ d : Chain K n, ∑ e : Chain K n,
        (if e ≤ d ∧ d ≤ c then (IncidenceAlgebra.mu ℤ d c : ℝ) else 0) *
          (if h : e ≤ c then extend (h (Fin.last n)) (φ e) x else 0) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hdc : d ≤ c
    · rw [dite_eq_left hdc, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hed : e ≤ d
      · have hec : e ≤ c := hed.trans hdc
        rw [dite_eq_left hed, ite_eq_left ⟨hed, hdc⟩, dite_eq_left hec, extend_comp]
      · rw [dite_eq_right hed, ite_eq_right (fun h ↦ hed h.1), map_zero, Pi.zero_apply,
          mul_zero, zero_mul]
    · rw [dite_eq_right hdc, Pi.zero_apply]
      refine (Finset.sum_eq_zero fun e _ ↦ ?_).symm
      rw [ite_eq_right (fun h ↦ hdc h.2), zero_mul]
  rw [hrew]
  have hsum := sum_Icc_collapse c
    (fun e d ↦ if e ≤ d ∧ d ≤ c then (IncidenceAlgebra.mu ℤ d c : ℝ) else 0)
    (fun e ↦ if h : e ≤ c then extend (h (Fin.last n)) (φ e) x else 0)
    (fun e ↦ by
      have hsub : (∑ d ∈ Finset.Icc e c,
          if e ≤ d ∧ d ≤ c then (IncidenceAlgebra.mu ℤ d c : ℝ) else 0) =
          ∑ d ∈ Finset.Icc e c, (IncidenceAlgebra.mu ℤ d c : ℝ) :=
        Finset.sum_congr rfl fun d hd ↦ ite_eq_left (Finset.mem_Icc.mp hd)
      rw [hsub, ← Int.cast_sum, IncidenceAlgebra.sum_Icc_mu_left]
      split_ifs <;> simp)
    (fun e d hne ↦ by by_contra hnot; exact hne (ite_eq_right hnot))
  simpa [extend_self] using hsum

/-- Right inverse identity $\zeta_n(\mu_n(\Phi)) = \Phi$ on $A_n$. -/
@[simp]
lemma zetaCochain_moebiusCochain [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (n : ℕ)
    (Φ : Cochain K E n) :
    zetaCochain K E n (moebiusCochain K E n Φ) = Φ := by
  classical
  ext c x
  simp only [zetaCochain_apply, moebiusCochain_apply, Finset.sum_apply]
  have hrew :
      (∑ d : Chain K n, (if h : d ≤ c then extend (h (Fin.last n))
        (∑ e : Chain K n, if he : e ≤ d then
          (IncidenceAlgebra.mu ℤ e d : ℝ) • extend (he (Fin.last n)) (Φ e) else 0) else 0) x) =
      ∑ d : Chain K n, ∑ e : Chain K n,
        (if e ≤ d ∧ d ≤ c then (IncidenceAlgebra.mu ℤ e d : ℝ) else 0) *
          (if h : e ≤ c then extend (h (Fin.last n)) (Φ e) x else 0) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hdc : d ≤ c
    · rw [dite_eq_left hdc, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hed : e ≤ d
      · have hec : e ≤ c := hed.trans hdc
        rw [dite_eq_left hed, ite_eq_left ⟨hed, hdc⟩, dite_eq_left hec, map_smul, Pi.smul_apply,
          smul_eq_mul, extend_comp]
      · rw [dite_eq_right hed, ite_eq_right (fun h ↦ hed h.1), map_zero, Pi.zero_apply, zero_mul]
    · rw [dite_eq_right hdc, Pi.zero_apply]
      refine (Finset.sum_eq_zero fun e _ ↦ ?_).symm
      rw [ite_eq_right (fun h ↦ hdc h.2), zero_mul]
  rw [hrew]
  have hsum := sum_Icc_collapse c
    (fun e d ↦ if e ≤ d ∧ d ≤ c then (IncidenceAlgebra.mu ℤ e d : ℝ) else 0)
    (fun e ↦ if h : e ≤ c then extend (h (Fin.last n)) (Φ e) x else 0)
    (fun e ↦ by
      have hsub : (∑ d ∈ Finset.Icc e c,
          if e ≤ d ∧ d ≤ c then (IncidenceAlgebra.mu ℤ e d : ℝ) else 0) =
          ∑ d ∈ Finset.Icc e c, (IncidenceAlgebra.mu ℤ e d : ℝ) :=
        Finset.sum_congr rfl fun d hd ↦ ite_eq_left (Finset.mem_Icc.mp hd)
      rw [hsub, ← Int.cast_sum, IncidenceAlgebra.sum_Icc_mu_right]
      split_ifs <;> simp)
    (fun e d hne ↦ by by_contra hnot; exact hne (ite_eq_right hnot))
  simpa [extend_self] using hsum

/-- Bundled $\mathbb{R}$-linear automorphism $\zeta_n : A_n \simeq A_n$ with inverse $\mu_n$. -/
noncomputable def zetaCochainLinearEquiv [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (n : ℕ) : Cochain K E n ≃ₗ[ℝ] Cochain K E n where
  toFun := zetaCochain K E n
  invFun := moebiusCochain K E n
  left_inv := moebiusCochain_zetaCochain K E n
  right_inv := zetaCochain_moebiusCochain K E n
  map_add' := (zetaCochain K E n).map_add
  map_smul' := (zetaCochain K E n).map_smul

/-- Degree-$1$ zeta automorphism $\zeta_1 : A_1 \to A_1$ induced by `zetaCochain K E 1`. -/
def zeta1 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Cochain1 K E →ₗ[ℝ] Cochain1 K E :=
  (cochain1EquivCochain K E).symm.toLinearMap ∘ₗ
    zetaCochain K E 1 ∘ₗ (cochain1EquivCochain K E).toLinearMap

/-- Degree-$1$ Möbius automorphism $\mu_1 : A_1 \to A_1$ induced by `moebiusCochain K E 1`. -/
noncomputable def moebius1 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Cochain1 K E →ₗ[ℝ] Cochain1 K E :=
  (cochain1EquivCochain K E).symm.toLinearMap ∘ₗ
    moebiusCochain K E 1 ∘ₗ (cochain1EquivCochain K E).toLinearMap

/-- Bundled $\mathbb{R}$-linear automorphism $\zeta_1 : A_1 \simeq A_1$ with inverse $\mu_1$. -/
noncomputable def zeta1LinearEquiv [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Cochain1 K E ≃ₗ[ℝ] Cochain1 K E where
  toFun := zeta1 K E
  invFun := moebius1 K E
  left_inv φ := by
    dsimp only [moebius1, zeta1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [(cochain1EquivCochain K E).apply_symm_apply, moebiusCochain_zetaCochain,
      (cochain1EquivCochain K E).symm_apply_apply]
  right_inv Φ := by
    dsimp only [moebius1, zeta1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [(cochain1EquivCochain K E).apply_symm_apply, zetaCochain_moebiusCochain,
      (cochain1EquivCochain K E).symm_apply_apply]
  map_add' := (zeta1 K E).map_add
  map_smul' := (zeta1 K E).map_smul

/-- Left inverse identity $\mu_1(\zeta_1(\varphi)) = \varphi$. -/
@[simp]
lemma moebius1_zeta1 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) : moebius1 K E (zeta1 K E φ) = φ :=
  (zeta1LinearEquiv K E).left_inv φ

/-- Right inverse identity $\zeta_1(\mu_1(\Phi)) = \Phi$. -/
@[simp]
lemma zeta1_moebius1 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Cochain1 K E) : zeta1 K E (moebius1 K E Φ) = Φ :=
  (zeta1LinearEquiv K E).right_inv Φ

/-- Kernel-preserving property of `moebius1`: $\mu_1(\Phi) = 0 \iff \Phi = 0$. -/
lemma moebius1_eq_zero_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Cochain1 K E) : moebius1 K E Φ = 0 ↔ Φ = 0 :=
  map_eq_zero_iff (zeta1LinearEquiv K E).symm.toLinearMap (zeta1LinearEquiv K E).symm.injective

private lemma symm_chain1EquivChain_le_iff {K : Finset (Finset Ω)} (c' : Chain K 1)
    (p : Chain1 K) :
    c' ≤ chain1EquivChain K p ↔
      ((chain1EquivChain K).symm c').1.1.1 ⊆ p.1.1.1 ∧
      ((chain1EquivChain K).symm c').1.2.1 ⊆ p.1.2.1 := by
  rw [chain_le_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩

/-- Explicit sum formula for `zeta1` over componentwise subchains $(\alpha', \beta') \le (\alpha,
\beta)$. -/
lemma zeta1_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (φ : Cochain1 K E)
    (p : Chain1 K) :
    zeta1 K E φ p =
      ∑ p' : Chain1 K,
        if h : p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1 then extend h.2 (φ p') else 0 := by
  change zetaCochain K E 1 (cochain1EquivCochain K E φ) (chain1EquivChain K p) = _
  rw [zetaCochain_apply]
  refine Fintype.sum_equiv (chain1EquivChain K).symm _ _ fun c' ↦ ?_
  by_cases h1 : c' ≤ chain1EquivChain K p
  · rw [dite_eq_left h1, dite_eq_left ((symm_chain1EquivChain_le_iff c' p).mp h1)]; rfl
  · rw [dite_eq_right h1, dite_eq_right (fun hh ↦ h1 ((symm_chain1EquivChain_le_iff c' p).mpr hh))]
    rfl

/-- Explicit sum formula for `moebius1` over componentwise subchains $(\alpha', \beta') \le
(\alpha, \beta)$. -/
lemma moebius1_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (Φ : Cochain1 K E)
    (p : Chain1 K) :
    moebius1 K E Φ p =
      ∑ p' : Chain1 K,
        if h : p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1 then
          (IncidenceAlgebra.mu ℤ (chain1EquivChain K p') (chain1EquivChain K p) : ℝ) •
            extend h.2 (Φ p')
        else 0 := by
  change moebiusCochain K E 1 (cochain1EquivCochain K E Φ) (chain1EquivChain K p) = _
  rw [moebiusCochain_apply]
  refine Fintype.sum_equiv (chain1EquivChain K).symm _ _ fun c' ↦ ?_
  by_cases h1 : c' ≤ chain1EquivChain K p
  · rw [dite_eq_left h1, dite_eq_left ((symm_chain1EquivChain_le_iff c' p).mp h1),
      (chain1EquivChain K).apply_symm_apply c']
    rfl
  · rw [dite_eq_right h1, dite_eq_right (fun hh ↦ h1 ((symm_chain1EquivChain_le_iff c' p).mpr hh))]
    rfl

/-- Base-fixed degree-$1$ zeta transform $\zeta_1^{\mathrm{base}}(\varphi)_{\alpha\beta} =
\sum_{\beta \subset \alpha' \subseteq \alpha} \varphi_{\alpha'\beta}$. -/
def zeta1BaseFixed [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Cochain1 K E →ₗ[ℝ] Cochain1 K E where
  toFun φ p :=
    ∑ α' : {α' : K // p.1.2.1 ⊂ α'.1}, if α'.1.1 ⊆ p.1.1.1 then φ ⟨(α'.1, p.1.2), α'.2⟩ else 0
  map_add' φ₁ φ₂ := by
    ext p x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    split_ifs <;> simp
  map_smul' r φ := by
    ext p x
    simp only [Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    split_ifs <;> simp

/-- Pointwise evaluation of `zeta1BaseFixed`. -/
lemma zeta1BaseFixed_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) (p : Chain1 K) :
    zeta1BaseFixed K E φ p =
      ∑ α' : {α' : K // p.1.2.1 ⊂ α'.1},
        if α'.1.1 ⊆ p.1.1.1 then φ ⟨(α'.1, p.1.2), α'.2⟩ else 0 := rfl

/-- Base-fixed degree-$1$ Möbius transform $\mu_1^{\mathrm{base}}(\Phi)_{\alpha\beta} =
\sum_{\beta \subset \alpha' \subseteq \alpha} \mu_K(\alpha', \alpha) \Phi_{\alpha'\beta}$. -/
noncomputable def moebius1BaseFixed [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Cochain1 K E →ₗ[ℝ] Cochain1 K E where
  toFun Φ p :=
    ∑ α' : {α' : K // p.1.2.1 ⊂ α'.1},
      if α'.1.1 ⊆ p.1.1.1 then (IncidenceAlgebra.mu ℤ α'.1 p.1.1 : ℝ) • Φ ⟨(α'.1, p.1.2), α'.2⟩
      else 0
  map_add' Φ₁ Φ₂ := by
    ext p x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    split_ifs <;> simp [mul_add]
  map_smul' r Φ := by
    ext p x
    simp only [Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp

/-- Pointwise evaluation of `moebius1BaseFixed`. -/
lemma moebius1BaseFixed_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Cochain1 K E) (p : Chain1 K) :
    moebius1BaseFixed K E Φ p =
      ∑ α' : {α' : K // p.1.2.1 ⊂ α'.1},
        if α'.1.1 ⊆ p.1.1.1 then
          (IncidenceAlgebra.mu ℤ α'.1 p.1.1 : ℝ) • Φ ⟨(α'.1, p.1.2), α'.2⟩
        else 0 := rfl

private lemma sum_dite_ssubset [DecidableEq Ω] {K : Finset (Finset Ω)} (β : K)
    (g : ∀ α : K, β.1 ⊂ α.1 → ℝ) :
    (∑ α : {α : K // β.1 ⊂ α.1}, g α.1 α.2) =
      ∑ α : K, if h : β.1 ⊂ α.1 then g α h else 0 := by
  classical
  let s : Finset K := Finset.univ.filter fun α : K ↦ β.1 ⊂ α.1
  let e : {α : K // β.1 ⊂ α.1} ≃ s :=
    { toFun := fun α ↦ ⟨α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩⟩
      invFun := fun α ↦ ⟨α.1, (Finset.mem_filter.mp α.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun α ↦ g α.1 α.2)
    (fun α : s ↦ if h : β.1 ⊂ α.1.1 then g α.1 h else 0)
    (fun α ↦ (dite_eq_left α.2).symm),
    Finset.sum_coe_sort s (fun α : K ↦ if h : β.1 ⊂ α.1 then g α h else 0),
    Finset.sum_subset (Finset.subset_univ s)]
  intro α _ hnot
  exact dite_eq_right fun hss ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hss⟩)

private lemma sum_Icc_ssubset_collapse [DecidableEq Ω] {K : Finset (Finset Ω)} {α β : K}
    (hβα : β.1 ⊂ α.1) (w : K → K → ℝ) (f : ∀ δ : K, β.1 ⊂ δ.1 → ℝ)
    (hw : ∀ δ : K,
      (∑ γ ∈ Finset.Icc δ α, if δ.1 ⊆ γ.1 ∧ γ.1 ⊆ α.1 then w δ γ else 0) =
        if δ = α then 1 else 0) :
    (∑ γ : {γ : K // β.1 ⊂ γ.1},
      if γ.1.1 ⊆ α.1 then
        ∑ δ : {δ : K // β.1 ⊂ δ.1},
          if δ.1.1 ⊆ γ.1.1 then w δ.1 γ.1 * f δ.1 δ.2 else 0
      else 0) = f α hβα := by
  classical
  let W : K → K → ℝ := fun δ γ ↦ if δ.1 ⊆ γ.1 ∧ γ.1 ⊆ α.1 then w δ γ else 0
  let V : K → ℝ := fun δ ↦ if h : β.1 ⊂ δ.1 then if δ.1 ⊆ α.1 then f δ h else 0 else 0
  have houter :
      (∑ γ : {γ : K // β.1 ⊂ γ.1},
        if γ.1.1 ⊆ α.1 then
          ∑ δ : {δ : K // β.1 ⊂ δ.1},
            if δ.1.1 ⊆ γ.1.1 then w δ.1 γ.1 * f δ.1 δ.2 else 0
        else 0) =
      ∑ γ : K, ∑ δ : K, W δ γ * V δ := by
    have hinner : ∀ (γ : K) (_ : β.1 ⊂ γ.1),
        (if γ.1 ⊆ α.1 then
          ∑ δ : {δ : K // β.1 ⊂ δ.1},
            if δ.1.1 ⊆ γ.1 then w δ.1 γ * f δ.1 δ.2 else 0
        else 0) = ∑ δ : K, W δ γ * V δ := by
      intro γ _
      by_cases hγα : γ.1 ⊆ α.1
      · rw [ite_eq_left hγα, sum_dite_ssubset β
          (fun δ hβδ ↦ if δ.1 ⊆ γ.1 then w δ γ * f δ hβδ else 0)]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        by_cases hβδ : β.1 ⊂ δ.1
        · rw [dite_eq_left hβδ]
          by_cases hδγ : δ.1 ⊆ γ.1
          · have hW : W δ γ = w δ γ := ite_eq_left ⟨hδγ, hγα⟩
            have hV : V δ = f δ hβδ := by
              dsimp only [V]
              rw [dite_eq_left hβδ, ite_eq_left (hδγ.trans hγα)]
            rw [ite_eq_left hδγ, hW, hV]
          · have hzero : W δ γ = 0 := ite_eq_right fun h ↦ hδγ h.1
            rw [ite_eq_right hδγ, hzero, zero_mul]
        · have hzero : V δ = 0 := dite_eq_right hβδ
          rw [dite_eq_right hβδ, hzero, mul_zero]
      · rw [ite_eq_right hγα]
        refine (Finset.sum_eq_zero fun δ _ ↦ ?_).symm
        have hzero : W δ γ = 0 := ite_eq_right fun h ↦ hγα h.2
        rw [hzero, zero_mul]
    rw [sum_dite_ssubset β (fun γ _ ↦
      if γ.1 ⊆ α.1 then
        ∑ δ : {δ : K // β.1 ⊂ δ.1},
          if δ.1.1 ⊆ γ.1 then w δ.1 γ * f δ.1 δ.2 else 0
      else 0)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hβγ : β.1 ⊂ γ.1
    · rw [dite_eq_left hβγ]
      exact hinner γ hβγ
    · rw [dite_eq_right hβγ]
      refine (Finset.sum_eq_zero fun δ _ ↦ ?_).symm
      by_cases hβδ : β.1 ⊂ δ.1
      · have hzero : W δ γ = 0 := ite_eq_right fun h ↦ hβγ (lt_of_lt_of_le hβδ h.1)
        rw [hzero, zero_mul]
      · have hzero : V δ = 0 := dite_eq_right hβδ
        rw [hzero, mul_zero]
  rw [houter]
  have hcol := sum_Icc_collapse α W V hw (fun δ γ hne ↦ by
    by_contra hnot
    exact hne (ite_eq_right hnot))
  rw [hcol]
  dsimp only [V]
  rw [dite_eq_left hβα, ite_eq_left Finset.Subset.rfl]

/-- Left inverse identity $\mu_1^{\mathrm{base}}(\zeta_1^{\mathrm{base}}(\varphi)) = \varphi$. -/
@[simp]
lemma moebius1BaseFixed_zeta1BaseFixed [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) :
    moebius1BaseFixed K E (zeta1BaseFixed K E φ) = φ := by
  classical
  ext p x
  rcases p with ⟨⟨α, β⟩, hβα⟩
  simp only [moebius1BaseFixed_apply, zeta1BaseFixed_apply, Finset.sum_apply]
  have hrew :
      (∑ γ : {γ : K // β.1 ⊂ γ.1},
        (if γ.1.1 ⊆ α.1 then
          (IncidenceAlgebra.mu ℤ γ.1 α : ℝ) •
            ∑ δ : {δ : K // β.1 ⊂ δ.1},
              if δ.1.1 ⊆ γ.1.1 then φ ⟨(δ.1, β), δ.2⟩ else (0 : Observable E β.1)
        else (0 : Observable E β.1)) x) =
      ∑ γ : {γ : K // β.1 ⊂ γ.1},
        if γ.1.1 ⊆ α.1 then
          ∑ δ : {δ : K // β.1 ⊂ δ.1},
            if δ.1.1 ⊆ γ.1.1 then
              (IncidenceAlgebra.mu ℤ γ.1 α : ℝ) * φ ⟨(δ.1, β), δ.2⟩ x
            else 0
        else 0 := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγα : γ.1.1 ⊆ α.1
    · rw [ite_eq_left hγα, ite_eq_left hγα, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      split_ifs <;> simp
    · rw [ite_eq_right hγα, ite_eq_right hγα, Pi.zero_apply]
  rw [hrew]
  exact sum_Icc_ssubset_collapse hβα (fun _ γ ↦ (IncidenceAlgebra.mu ℤ γ α : ℝ))
    (fun δ hβδ ↦ φ ⟨(δ, β), hβδ⟩ x) fun δ ↦ by
      have hsub : (∑ γ ∈ Finset.Icc δ α,
          if δ.1 ⊆ γ.1 ∧ γ.1 ⊆ α.1 then (IncidenceAlgebra.mu ℤ γ α : ℝ) else 0) =
          ∑ γ ∈ Finset.Icc δ α, (IncidenceAlgebra.mu ℤ γ α : ℝ) :=
        Finset.sum_congr rfl fun γ hγ ↦ ite_eq_left (Finset.mem_Icc.mp hγ)
      rw [hsub, ← Int.cast_sum, IncidenceAlgebra.sum_Icc_mu_left]
      split_ifs <;> simp

/-- Right inverse identity $\zeta_1^{\mathrm{base}}(\mu_1^{\mathrm{base}}(\Phi)) = \Phi$. -/
@[simp]
lemma zeta1BaseFixed_moebius1BaseFixed [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Cochain1 K E) :
    zeta1BaseFixed K E (moebius1BaseFixed K E Φ) = Φ := by
  classical
  ext p x
  rcases p with ⟨⟨α, β⟩, hβα⟩
  simp only [zeta1BaseFixed_apply, moebius1BaseFixed_apply, Finset.sum_apply]
  have hrew :
      (∑ γ : {γ : K // β.1 ⊂ γ.1},
        (if γ.1.1 ⊆ α.1 then
          ∑ δ : {δ : K // β.1 ⊂ δ.1},
            if δ.1.1 ⊆ γ.1.1 then
              (IncidenceAlgebra.mu ℤ δ.1 γ.1 : ℝ) • Φ ⟨(δ.1, β), δ.2⟩
            else (0 : Observable E β.1)
        else (0 : Observable E β.1)) x) =
      ∑ γ : {γ : K // β.1 ⊂ γ.1},
        if γ.1.1 ⊆ α.1 then
          ∑ δ : {δ : K // β.1 ⊂ δ.1},
            if δ.1.1 ⊆ γ.1.1 then
              (IncidenceAlgebra.mu ℤ δ.1 γ.1 : ℝ) * Φ ⟨(δ.1, β), δ.2⟩ x
            else 0
        else 0 := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγα : γ.1.1 ⊆ α.1
    · rw [ite_eq_left hγα, ite_eq_left hγα, Finset.sum_apply]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      split_ifs <;> simp
    · rw [ite_eq_right hγα, ite_eq_right hγα, Pi.zero_apply]
  rw [hrew]
  exact sum_Icc_ssubset_collapse hβα (fun δ γ ↦ (IncidenceAlgebra.mu ℤ δ γ : ℝ))
    (fun δ hβδ ↦ Φ ⟨(δ, β), hβδ⟩ x) fun δ ↦ by
      have hsub : (∑ γ ∈ Finset.Icc δ α,
          if δ.1 ⊆ γ.1 ∧ γ.1 ⊆ α.1 then (IncidenceAlgebra.mu ℤ δ γ : ℝ) else 0) =
          ∑ γ ∈ Finset.Icc δ α, (IncidenceAlgebra.mu ℤ δ γ : ℝ) :=
        Finset.sum_congr rfl fun γ hγ ↦ ite_eq_left (Finset.mem_Icc.mp hγ)
      rw [hsub, ← Int.cast_sum, IncidenceAlgebra.sum_Icc_mu_right]
      split_ifs <;> simp

/-- Bundled $\mathbb{R}$-linear automorphism $\zeta_1^{\mathrm{base}} : A_1 \simeq A_1$ with
inverse $\mu_1^{\mathrm{base}}$. -/
noncomputable def zeta1BaseFixedLinearEquiv [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) : Cochain1 K E ≃ₗ[ℝ] Cochain1 K E where
  toFun := zeta1BaseFixed K E
  invFun := moebius1BaseFixed K E
  left_inv := moebius1BaseFixed_zeta1BaseFixed K E
  right_inv := zeta1BaseFixed_moebius1BaseFixed K E
  map_add' := (zeta1BaseFixed K E).map_add
  map_smul' := (zeta1BaseFixed K E).map_smul

/-- Kernel-preserving property of `moebius1BaseFixed`:
$\mu_1^{\mathrm{base}}(\Phi) = 0 \iff \Phi = 0$. -/
lemma moebius1BaseFixed_eq_zero_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Cochain1 K E) : moebius1BaseFixed K E Φ = 0 ↔ Φ = 0 :=
  map_eq_zero_iff (zeta1BaseFixedLinearEquiv K E).symm.toLinearMap
    (zeta1BaseFixedLinearEquiv K E).symm.injective

/-- Incoming sum identity for base-fixed degree-$1$ Möbius inversion:
$\sum_{\alpha \supset \beta} \mu_1^{\mathrm{base}}(\Phi)_{\alpha\beta} =
\sum_{\alpha' \supset \beta} c_{\alpha'} \Phi_{\alpha'\beta}$. -/
theorem sum_incoming_moebius1BaseFixed [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Cochain1 K E) (β : K) (x : Microstate E β.1) :
    (∑ α : {α : K // β.1 ⊂ α.1}, moebius1BaseFixed K E Φ ⟨(α.1, β), α.2⟩ x) =
      ∑ α' : {α' : K // β.1 ⊂ α'.1}, (betheNumber K α'.1 : ℝ) * Φ ⟨(α'.1, β), α'.2⟩ x := by
  have h1 :
      (∑ α : {α : K // β.1 ⊂ α.1}, moebius1BaseFixed K E Φ ⟨(α.1, β), α.2⟩ x) =
      ∑ α : {α : K // β.1 ⊂ α.1}, ∑ α' : {α' : K // β.1 ⊂ α'.1},
        if α'.1.1 ⊆ α.1.1 then
          (IncidenceAlgebra.mu ℤ α'.1 α.1 : ℝ) * Φ ⟨(α'.1, β), α'.2⟩ x
        else 0 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [moebius1BaseFixed_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  rw [sum_dite_ssubset β (fun α _ ↦
    if α'.1.1 ⊆ α.1 then (IncidenceAlgebra.mu ℤ α'.1 α : ℝ) * Φ ⟨(α'.1, β), α'.2⟩ x else 0)]
  have hrew :
      (∑ α : K, if h : β.1 ⊂ α.1 then
        if α'.1.1 ⊆ α.1 then (IncidenceAlgebra.mu ℤ α'.1 α : ℝ) * Φ ⟨(α'.1, β), α'.2⟩ x else 0
        else 0) =
      (∑ α : K, if α'.1.1 ⊆ α.1 then (IncidenceAlgebra.mu ℤ α'.1 α : ℝ) else 0) *
        Φ ⟨(α'.1, β), α'.2⟩ x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hsub : α'.1.1 ⊆ α.1
    · have hβ : β.1 ⊂ α.1 := lt_of_lt_of_le α'.2 hsub
      rw [dite_eq_left hβ, ite_eq_left hsub, ite_eq_left hsub]
    · by_cases hβ : β.1 ⊂ α.1
      · rw [dite_eq_left hβ, ite_eq_right hsub, ite_eq_right hsub, zero_mul]
      · rw [dite_eq_right hβ, ite_eq_right hsub, zero_mul]
  rw [hrew, betheNumber_eq_sum_superset, Int.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs <;> simp

/-- Divergence of `moebius1BaseFixed K E Φ`: incoming contributions carry Bethe numbers
$c_{\alpha'}$ while outgoing terms retain Möbius coefficients along subfaces. -/
theorem div1_moebius1BaseFixed_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Cochain1 K E) (β : K) (x : Microstate E β.1) :
    div1 K E (moebius1BaseFixed K E Φ) β x =
      (∑ α' : {α' : K // β.1 ⊂ α'.1}, (betheNumber K α'.1 : ℝ) * Φ ⟨(α'.1, β), α'.2⟩ x) -
        ∑ γ : {γ : K // γ.1 ⊂ β.1},
          extend γ.2.subset (moebius1BaseFixed K E Φ ⟨(β, γ.1), γ.2⟩) x := by
  rw [div1_apply, sum_incoming_moebius1BaseFixed]

end ChainAutomorphisms

end Papers.arxiv_2107_12230
