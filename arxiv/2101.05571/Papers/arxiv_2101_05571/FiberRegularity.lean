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

public import Papers.arxiv_2101_05571.DirectIntegral

import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Continuity and Interval Structure of Fiber Band Functions

This module establishes vertex-set infinitude for rank $d \ge 1$ periodic graphs, continuity of
the ordered band functions $\lambda_{\alpha, j}(k)$ on $\mathbb{T}^d$, compactness and
connectedness of the spectral bands $\sigma_j(H_\alpha) = [\lambda_{\alpha, j}^-,
\lambda_{\alpha, j}^+]$, and strict non-degeneracy of the endpoint intervals for non-degenerate
bands.

## Main declarations

* `Papers.arxiv_2101_05571.PeriodicGraph.infinite_V_iff_one_le_dim`: $\mathcal{V}$ is infinite
  if and only if $1 \le d$.
* `Papers.arxiv_2101_05571.PeriodicGraph.continuous_bandFun`: continuity of
  $k \mapsto \lambda_{\alpha, j}(k)$ on $\mathbb{T}^d$.
* `Papers.arxiv_2101_05571.PeriodicGraph.isCompact_spectralBand`,
  `Papers.arxiv_2101_05571.PeriodicGraph.isConnected_spectralBand`, and
  `Papers.arxiv_2101_05571.PeriodicGraph.spectralBand_eq_Icc`: each spectral band
  $\sigma_j(H_\alpha)$ is a compact closed interval $[\lambda_{\alpha, j}^-, \lambda_{\alpha,
  j}^+]$.
* `Papers.arxiv_2101_05571.PeriodicGraph.isFlatBand_iff_sInf_eq_sSup`: a spectral band is flat
  if and only if its endpoints coincide.
* `Papers.arxiv_2101_05571.PeriodicGraph.continuous_nonDegBandFun`: continuity of the
  non-degenerate band functions $k \mapsto \mu_j(k)$ on $\mathbb{T}^d$ (`\er{eq.3.1}`).
* `Papers.arxiv_2101_05571.PeriodicGraph.isCompact_nonDegSpectralBand`,
  `Papers.arxiv_2101_05571.PeriodicGraph.isConnected_nonDegSpectralBand`, and
  `Papers.arxiv_2101_05571.PeriodicGraph.nonDegSpectralBand_eq_Icc`: each non-degenerate
  spectral band $\Sigma_j(H_\alpha) = [\mu_j^-, \mu_j^+]$ is a compact closed interval.
* `Papers.arxiv_2101_05571.PeriodicGraph.sInf_nonDegSpectralBand_le_nonDegBandFun` and
  `Papers.arxiv_2101_05571.PeriodicGraph.nonDegBandFun_le_sSup_nonDegSpectralBand`: endpoint
  bounds $\mu_j^- \le \mu_j(k) \le \mu_j^+$ for every $k \in \mathbb{T}^d$.
* `Papers.arxiv_2101_05571.PeriodicGraph.sInf_nonDegSpectralBand_lt_sSup`: every non-degenerate
  spectral band has strictly separated infimum and supremum.

## Source correspondence

* `main.tex`, Subsection 1.1 (`\er{fuce}`) and Subsection 1.2
  (`\er{eq.3}`, `\er{ban.1}`, `\er{eq.3.1}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_05571

open scoped Papers.arxiv_2101_05571

universe u v

namespace PeriodicGraph

variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

/-- The vertex set $\mathcal{V}$ of a periodic graph $\mathcal{G}$ in $\mathbb{R}^d$ is
infinite if and only if $1 \le d$. -/
theorem infinite_V_iff_one_le_dim : Infinite G.toSerreGraph.V ↔ 1 ≤ d := by
  rw [G.vertexEquiv.symm.infinite_iff]
  constructor
  · intro hinf
    by_contra hd
    have hd0 : d = 0 := by omega
    subst hd0
    exact hinf.false
  · intro hd
    let s₀ : Fin d := ⟨0, hd⟩
    refine Infinite.of_injective
      (fun n : ℤ => (Classical.arbitrary (QuotV G), fun _ : Fin d => n)) ?_
    intro a b hab
    exact congrFun (congrArg Prod.snd hab) s₀

/-- Continuity of the $j$-th ordered band function $\lambda_{\alpha, j} : \mathbb{T}^d \to
\mathbb{R}$ (`\er{eq.3}`). -/
theorem continuous_bandFun (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) : Continuous (G.bandFun α Q j) := by
  have hfun : G.bandFun α Q j =
      fun k => (G.isHermitian_fiberMatrix α Q k).eigenvalues₀ j.rev :=
    funext (G.bandFun_def α Q j)
  rw [hfun]
  exact (continuous_apply j.rev).comp
    (Matrix.continuous_eigenvalues₀.comp
      ((G.continuous_fiberMatrix α Q).subtype_mk (G.isHermitian_fiberMatrix α Q)))

/-- Each spectral band $\sigma_j(H_\alpha) = \lambda_{\alpha, j}(\mathbb{T}^d)$ is compact. -/
theorem isCompact_spectralBand (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) : IsCompact (G.spectralBand α Q j) := by
  rw [G.spectralBand_def α Q j]
  exact isCompact_range (G.continuous_bandFun α Q j)

/-- Each spectral band $\sigma_j(H_\alpha) = \lambda_{\alpha, j}(\mathbb{T}^d)$ is connected. -/
theorem isConnected_spectralBand (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) : IsConnected (G.spectralBand α Q j) := by
  rw [G.spectralBand_def α Q j]
  exact isConnected_range (G.continuous_bandFun α Q j)

/-- Every spectral band $\sigma_j(H_\alpha)$ is a compact closed interval
$[\lambda_{\alpha, j}^-, \lambda_{\alpha, j}^+]$ (`\er{ban.1}`). -/
theorem spectralBand_eq_Icc (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) :
    G.spectralBand α Q j = Set.Icc (sInf (G.spectralBand α Q j)) (sSup (G.spectralBand α Q j)) := by
  have hcomp := G.isCompact_spectralBand α Q j
  have hconn := G.isConnected_spectralBand α Q j
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
  · exact hconn.isPreconnected.Icc_subset
      (hcomp.sInf_mem hconn.nonempty) (hcomp.sSup_mem hconn.nonempty)

/-- Lower bound $\lambda_{\alpha, j}^- \le \lambda_{\alpha, j}(k)$ for every
$k \in \mathbb{T}^d$. -/
theorem sInf_spectralBand_le_bandFun (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) (k : Torus d) :
    sInf (G.spectralBand α Q j) ≤ G.bandFun α Q j k :=
  csInf_le (G.isCompact_spectralBand α Q j).bddBelow
    (by rw [G.spectralBand_def]; exact ⟨k, rfl⟩)

/-- Upper bound $\lambda_{\alpha, j}(k) \le \lambda_{\alpha, j}^+$ for every
$k \in \mathbb{T}^d$. -/
theorem bandFun_le_sSup_spectralBand (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) (k : Torus d) :
    G.bandFun α Q j k ≤ sSup (G.spectralBand α Q j) :=
  le_csSup (G.isCompact_spectralBand α Q j).bddAbove
    (by rw [G.spectralBand_def]; exact ⟨k, rfl⟩)

/-- A spectral band $\sigma_j(H_\alpha)$ is flat if and only if its lower and upper endpoints
coincide: $\lambda_{\alpha, j}^- = \lambda_{\alpha, j}^+$. -/
theorem isFlatBand_iff_sInf_eq_sSup (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) :
    G.IsFlatBand α Q j ↔ sInf (G.spectralBand α Q j) = sSup (G.spectralBand α Q j) := by
  rw [G.isFlatBand_iff]
  constructor
  · intro hflat
    have hset : G.spectralBand α Q j = {G.bandFun α Q j 0} := by
      rw [G.spectralBand_def]
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨k, hk⟩ => hk ▸ hflat k 0, fun hx => ⟨0, hx.symm⟩⟩
    rw [hset, csInf_singleton, csSup_singleton]
  · intro heq k₁ k₂
    have hk₁_ge : sInf (G.spectralBand α Q j) ≤ G.bandFun α Q j k₁ :=
      G.sInf_spectralBand_le_bandFun α Q j k₁
    have hk₁_le : G.bandFun α Q j k₁ ≤ sSup (G.spectralBand α Q j) :=
      G.bandFun_le_sSup_spectralBand α Q j k₁
    have hk₂_ge : sInf (G.spectralBand α Q j) ≤ G.bandFun α Q j k₂ :=
      G.sInf_spectralBand_le_bandFun α Q j k₂
    have hk₂_le : G.bandFun α Q j k₂ ≤ sSup (G.spectralBand α Q j) :=
      G.bandFun_le_sSup_spectralBand α Q j k₂
    linarith

private lemma list_sort_eq_of_pairwise {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) :
    ((l : Multiset ℝ).sort (· ≤ ·)) = l := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Multiset.pairwise_sort _ _) hl ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]

private lemma erase_eq_sort_sub_singleton {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) (c : ℝ) :
    l.erase c = ((l : Multiset ℝ) - ({c} : Multiset ℝ)).sort (· ≤ ·) := by
  rw [Multiset.sub_singleton, Multiset.coe_erase]
  exact (list_sort_eq_of_pairwise (hl.erase c)).symm

private lemma getElem_idx_congr {l₁ l₂ : List ℝ} (heq : l₁ = l₂) (k : ℕ)
    (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) : l₁[k]'hk₁ = l₂[k]'hk₂ := by
  subst heq
  rfl

private lemma getElem_erase_of_pairwise {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) {c : ℝ}
    (hc : c ∈ l) {m : ℕ} (hlen : l.length = m + 1) (i : Fin m) :
    (l.erase c)[i.1]'(by rw [List.length_erase_of_mem hc, hlen]; simp) =
      (l[i.1]'(by omega) + l[i.1 + 1]'(by omega)) -
        max (l[i.1]'(by omega)) (min c (l[i.1 + 1]'(by omega))) := by
  classical
  set p : ℕ := List.idxOf c l
  have hp_lt : p < l.length := List.idxOf_lt_length_of_mem hc
  have hp_eq : l[p]'hp_lt = c := List.getElem_idxOf hp_lt
  have her : l.erase c = l.eraseIdx p := List.erase_eq_eraseIdx_of_idxOf rfl
  have hlen_idx : (l.eraseIdx p).length = m := by
    rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun h => (h hp_lt).elim), hlen]
    simp
  rw [getElem_idx_congr her i.1 _ (by omega)]
  by_cases hi : i.1 < p
  · rw [List.getElem_eraseIdx_of_lt (by omega) hi]
    have h1 : l[i.1]'(by omega) ≤ l[i.1 + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hl i.1 (i.1 + 1) (by omega) (by omega) (by omega)
    have h2 : l[i.1 + 1]'(by omega) ≤ c := by
      calc
        l[i.1 + 1]'(by omega) ≤ l[p]'hp_lt := by
          rcases eq_or_lt_of_le (by omega : i.1 + 1 ≤ p) with heq | hlt
          · simp [heq]
          · exact List.pairwise_iff_getElem.mp hl (i.1 + 1) p (by omega) hp_lt hlt
        _ = c := hp_eq
    rw [min_eq_right h2, max_eq_right h1]
    ring
  · have hle : p ≤ i.1 := Nat.not_lt.mp hi
    rw [List.getElem_eraseIdx_of_ge (by omega) hle]
    have h1 : c ≤ l[i.1]'(by omega) := by
      calc
        c = l[p]'hp_lt := hp_eq.symm
        _ ≤ l[i.1]'(by omega) := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · simp [heq]
          · exact List.pairwise_iff_getElem.mp hl p i.1 hp_lt (by omega) hlt
    have h2 : l[i.1]'(by omega) ≤ l[i.1 + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hl i.1 (i.1 + 1) (by omega) (by omega) (by omega)
    rw [min_eq_left (h1.trans h2), max_eq_left h1]
    ring

private lemma continuous_sort_sub_singleton {X : Type*} [TopologicalSpace X] (c : ℝ)
    {M : X → Multiset ℝ} {m : ℕ} (hcard : ∀ x, (M x).card = m + 1)
    (hmem : ∀ x, c ∈ M x)
    (hcont : ∀ i : Fin (m + 1), Continuous (fun x => ((M x).sort (· ≤ ·)).get
      (i.cast (by rw [Multiset.length_sort, hcard x]))))
    (j : Fin m) :
    Continuous (fun x => ((M x - ({c} : Multiset ℝ)).sort (· ≤ ·)).get
      (j.cast (by rw [Multiset.length_sort, Multiset.card_sub (Multiset.singleton_le.mpr (hmem x)),
        hcard x, Multiset.card_singleton]; simp))) := by
  have hfun : (fun x => ((M x - ({c} : Multiset ℝ)).sort (· ≤ ·)).get
      (j.cast (by rw [Multiset.length_sort, Multiset.card_sub (Multiset.singleton_le.mpr (hmem x)),
        hcard x, Multiset.card_singleton]; simp))) =
      fun x =>
        (((M x).sort (· ≤ ·)).get (⟨j.1, by rw [Multiset.length_sort, hcard x]; omega⟩) +
          ((M x).sort (· ≤ ·)).get
            (⟨j.1 + 1, by rw [Multiset.length_sort, hcard x]; omega⟩)) -
        max (((M x).sort (· ≤ ·)).get (⟨j.1, by rw [Multiset.length_sort, hcard x]; omega⟩))
          (min c (((M x).sort (· ≤ ·)).get
            (⟨j.1 + 1, by rw [Multiset.length_sort, hcard x]; omega⟩))) := by
    ext x
    have hc_sort : c ∈ (M x).sort (· ≤ ·) := (Multiset.mem_sort (· ≤ ·)).mpr (hmem x)
    have hlen_sort : ((M x).sort (· ≤ ·)).length = m + 1 := by
      rw [Multiset.length_sort, hcard x]
    have hsort_eq : (M x - ({c} : Multiset ℝ)).sort (· ≤ ·) =
        ((M x).sort (· ≤ ·)).erase c := by
      have h1 := erase_eq_sort_sub_singleton (Multiset.pairwise_sort (M x) (· ≤ ·)) c
      rw [Multiset.sort_eq] at h1
      exact h1.symm
    have hget := getElem_erase_of_pairwise (Multiset.pairwise_sort (M x) (· ≤ ·)) hc_sort
      hlen_sort j
    simp only [List.get_eq_getElem, Fin.val_cast]
    rw [getElem_idx_congr hsort_eq j.1 _
      (by rw [List.length_erase_of_mem hc_sort, hlen_sort]; simp)]
    exact hget
  rw [hfun]
  have h0 := hcont ⟨j.1, by omega⟩
  have h1 := hcont ⟨j.1 + 1, by omega⟩
  exact (h0.add h1).sub (h0.max (continuous_const.min h1))

private lemma continuous_sort_sub_list {X : Type*} [TopologicalSpace X] (cs : List ℝ) :
    ∀ {M : X → Multiset ℝ} {n : ℕ} (hcard : ∀ x, (M x).card = n)
      (hle : ∀ x, (cs : Multiset ℝ) ≤ M x),
      (∀ i : Fin n, Continuous (fun x => ((M x).sort (· ≤ ·)).get
        (i.cast (by rw [Multiset.length_sort, hcard x])))) →
      ∀ j : Fin (n - cs.length), Continuous (fun x =>
        ((M x - (cs : Multiset ℝ)).sort (· ≤ ·)).get
          (j.cast (by rw [Multiset.length_sort, Multiset.card_sub (hle x), hcard x,
            Multiset.coe_card]))) := by
  induction cs with
  | nil =>
    intro M n hcard _ hcont j
    have hsub : ∀ x, M x - (([] : List ℝ) : Multiset ℝ) = M x := fun x => by simp
    refine (hcont (j.cast (by simp))).congr fun x => ?_
    simp only [List.get_eq_getElem, Fin.val_cast]
    exact getElem_idx_congr (congrArg (fun t => t.sort (· ≤ ·)) (hsub x).symm) j.1 _ _
  | cons c cs ih =>
    intro M n hcard hle hcont j
    by_cases hX : IsEmpty X
    · exact continuous_of_discreteTopology
    · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
      have hcs_le : ∀ x, (cs : Multiset ℝ) ≤ M x := fun x =>
        (Multiset.le_add_left (cs : Multiset ℝ) ({c} : Multiset ℝ)).trans
          (by simpa [Multiset.singleton_add] using hle x)
      have hsub_card : ∀ x, (M x - (cs : Multiset ℝ)).card = n - cs.length := fun x => by
        rw [Multiset.card_sub (hcs_le x), hcard x, Multiset.coe_card]
      have hih := ih (M := M) (n := n) hcard hcs_le hcont
      have hlen_sub : n - cs.length = (n - (c :: cs).length) + 1 := by
        have hc_le : (c :: cs).length ≤ n := by
          simpa [Multiset.coe_card] using (Multiset.card_le_card (hle x₀)).trans_eq (hcard x₀)
        simp only [List.length_cons] at hc_le ⊢
        omega
      have hsub_card' : ∀ x, (M x - (cs : Multiset ℝ)).card = (n - (c :: cs).length) + 1 :=
        fun x => (hsub_card x).trans hlen_sub
      have hc_mem : ∀ x, c ∈ M x - (cs : Multiset ℝ) := fun x => by
        obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (hle x)
        have hs_eq : M x - (cs : Multiset ℝ) = ({c} : Multiset ℝ) + u := by
          rw [hu, ← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc,
            add_comm (cs : Multiset ℝ) u, ← add_assoc, add_tsub_cancel_right]
        rw [hs_eq, Multiset.mem_add]
        exact Or.inl (Multiset.mem_singleton_self c)
      have hcont' : ∀ i : Fin ((n - (c :: cs).length) + 1),
          Continuous (fun x => ((M x - (cs : Multiset ℝ)).sort (· ≤ ·)).get
            (i.cast (by rw [Multiset.length_sort, hsub_card' x]))) := fun i => by
        refine (hih (i.cast hlen_sub.symm)).congr fun x => ?_
        simp only [List.get_eq_getElem, Fin.val_cast]
      have hstep := continuous_sort_sub_singleton c hsub_card' hc_mem hcont' j
      have hsub_eq : ∀ x, M x - ((c :: cs : List ℝ) : Multiset ℝ) =
          (M x - (cs : Multiset ℝ)) - ({c} : Multiset ℝ) := fun x => by
        rw [← Multiset.cons_coe, ← Multiset.singleton_add, add_comm, tsub_add_eq_tsub_tsub]
      refine hstep.congr fun x => ?_
      simp only [List.get_eq_getElem, Fin.val_cast]
      exact getElem_idx_congr (congrArg (fun t => t.sort (· ≤ ·)) (hsub_eq x).symm) j.1 _ _

private lemma eigMultiset_sort_get (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) (k : Torus d) :
    ((G.eigMultiset α Q k).sort (· ≤ ·)).get
        (j.cast (by rw [Multiset.length_sort, G.card_eigMultiset])) =
      G.bandFun α Q j k := by
  have hpair : List.Pairwise (· ≤ ·) (List.ofFn fun i => G.bandFun α Q i k) :=
    List.pairwise_ofFn.mpr fun _ _ hlt => G.bandFun_monotone α Q k (le_of_lt hlt)
  have hsort : (G.eigMultiset α Q k).sort (· ≤ ·) = List.ofFn fun i => G.bandFun α Q i k := by
    rw [← G.coe_ofFn_bandFun α Q k]
    exact list_sort_eq_of_pairwise hpair
  simp only [List.get_eq_getElem, Fin.val_cast]
  rw [getElem_idx_congr hsort j.1 _ (by simp), List.getElem_ofFn]

/-- Continuity of the $j$-th non-degenerate band function $k \mapsto \mu_j(k)$ on
$\mathbb{T}^d$ (`\er{eq.3.1}`). -/
theorem continuous_nonDegBandFun (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) :
    Continuous (G.nonDegBandFun α Q j) := by
  let cs : List ℝ := (G.flatEigMultiset α Q).sort (· ≤ ·)
  have hcs_coe : (cs : Multiset ℝ) = G.flatEigMultiset α Q := Multiset.sort_eq _ _
  have hcs_len : cs.length = G.flatEigCard α Q := by
    rw [Multiset.length_sort, G.flatEigCard_def]
  have hle : ∀ k : Torus d, (cs : Multiset ℝ) ≤ G.eigMultiset α Q k := fun k => by
    rw [hcs_coe]
    exact G.flatEigMultiset_le_eigMultiset α Q k
  have hcont : ∀ i : Fin (Fintype.card G.QuotV), Continuous (fun k : Torus d =>
      ((G.eigMultiset α Q k).sort (· ≤ ·)).get
        (i.cast (by rw [Multiset.length_sort, G.card_eigMultiset]))) := by
    intro i
    simp_rw [G.eigMultiset_sort_get α Q i]
    exact G.continuous_bandFun α Q i
  have hres := continuous_sort_sub_list cs (G.card_eigMultiset α Q) hle hcont
    (j.cast (congrArg (Fintype.card G.QuotV - ·) hcs_len.symm))
  refine hres.congr fun k => ?_
  rw [G.nonDegBandFun_def α Q j k]
  simp only [List.get_eq_getElem, Fin.val_cast]
  have hms : G.eigMultiset α Q k - (cs : Multiset ℝ) = G.nonDegEigMultiset α Q k := by
    rw [hcs_coe, G.nonDegEigMultiset_def]
  exact getElem_idx_congr (congrArg (fun t => t.sort (· ≤ ·)) hms) j.1 _ _

/-- Each non-degenerate spectral band $\Sigma_j(H_\alpha) = \mu_j(\mathbb{T}^d)$ is compact
(`\er{eq.3.1}`). -/
theorem isCompact_nonDegSpectralBand (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) :
    IsCompact (G.nonDegSpectralBand α Q j) := by
  rw [G.nonDegSpectralBand_def α Q j]
  exact isCompact_range (G.continuous_nonDegBandFun α Q j)

/-- Each non-degenerate spectral band $\Sigma_j(H_\alpha) = \mu_j(\mathbb{T}^d)$ is connected
(`\er{eq.3.1}`). -/
theorem isConnected_nonDegSpectralBand (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) :
    IsConnected (G.nonDegSpectralBand α Q j) := by
  rw [G.nonDegSpectralBand_def α Q j]
  exact isConnected_range (G.continuous_nonDegBandFun α Q j)

/-- Every non-degenerate spectral band $\Sigma_j(H_\alpha)$ is a compact closed interval
$[\mu_j^-, \mu_j^+]$ (`\er{eq.3.1}`). -/
theorem nonDegSpectralBand_eq_Icc (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) :
    G.nonDegSpectralBand α Q j =
      Set.Icc (sInf (G.nonDegSpectralBand α Q j)) (sSup (G.nonDegSpectralBand α Q j)) := by
  have hcomp := G.isCompact_nonDegSpectralBand α Q j
  have hconn := G.isConnected_nonDegSpectralBand α Q j
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
  · exact hconn.isPreconnected.Icc_subset
      (hcomp.sInf_mem hconn.nonempty) (hcomp.sSup_mem hconn.nonempty)

/-- Lower bound $\mu_j^- \le \mu_j(k)$ for every $k \in \mathbb{T}^d$ (`\er{eq.3.1}`). -/
theorem sInf_nonDegSpectralBand_le_nonDegBandFun (α : MagneticPotential G)
    (Q : ElectricPotential G) (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q))
    (k : Torus d) :
    sInf (G.nonDegSpectralBand α Q j) ≤ G.nonDegBandFun α Q j k :=
  csInf_le (G.isCompact_nonDegSpectralBand α Q j).bddBelow
    (by rw [G.nonDegSpectralBand_def]; exact ⟨k, rfl⟩)

/-- Upper bound $\mu_j(k) \le \mu_j^+$ for every $k \in \mathbb{T}^d$ (`\er{eq.3.1}`). -/
theorem nonDegBandFun_le_sSup_nonDegSpectralBand (α : MagneticPotential G)
    (Q : ElectricPotential G) (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q))
    (k : Torus d) :
    G.nonDegBandFun α Q j k ≤ sSup (G.nonDegSpectralBand α Q j) :=
  le_csSup (G.isCompact_nonDegSpectralBand α Q j).bddAbove
    (by rw [G.nonDegSpectralBand_def]; exact ⟨k, rfl⟩)

/-- Every non-degenerate spectral band has strictly separated infimum and supremum. -/
theorem sInf_nonDegSpectralBand_lt_sSup (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV - G.flatEigCard α Q)) :
    sInf (G.nonDegSpectralBand α Q j) < sSup (G.nonDegSpectralBand α Q j) := by
  obtain ⟨k₁, k₂, hne⟩ := G.nonDegBandFun_not_const α Q j
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_of_le_of_lt (G.sInf_nonDegSpectralBand_le_nonDegBandFun α Q j k₁)
      (lt_of_lt_of_le hlt (G.nonDegBandFun_le_sSup_nonDegSpectralBand α Q j k₂))
  · exact lt_of_le_of_lt (G.sInf_nonDegSpectralBand_le_nonDegBandFun α Q j k₂)
      (lt_of_lt_of_le hgt (G.nonDegBandFun_le_sSup_nonDegSpectralBand α Q j k₁))

end PeriodicGraph

end Papers.arxiv_2101_05571
