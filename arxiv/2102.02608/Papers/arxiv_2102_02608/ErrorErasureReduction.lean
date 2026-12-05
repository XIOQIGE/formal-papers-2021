module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02608.ChromaticReduction

/-!
# Error-to-Erasure Reductions, Detection Duality, and Corollary 1 Repair

This module formalizes the error-to-erasure code equivalence (`\label{prop:errors}`), the
complement-coloring bound (`\label{prop:p-upper bound col}`) and its 6-cycle non-tightness
example, the error-hypergraph realization theorem (`\label{thm:errors}`), the valid chain and
ceiling repair of `\label{cor:p-upper bound col}` together with a counterexample to its floor
inequality, and the error-detection / edge-complement erasure duality (`\label{prop:era-detecting}`)
from Gonen, Langberg, and Sprintson, *Minimizing the alphabet size in codes with restricted error
sets*.

## Main declarations

* `Papers.«arxiv-2102.02608».isGoodErrorEncoder_iff_errorToErasure`,
  `Papers.«arxiv-2102.02608».errorMinAlphabet_eq_errorToErasure`,
  `Papers.«arxiv-2102.02608».linearErrorMinAlphabet_eq_errorToErasure`,
  `Papers.«arxiv-2102.02608».errorMinAlphabet_completeUniformFin`,
  `Papers.«arxiv-2102.02608».linearErrorMinAlphabet_completeUniformFin`,
  `Papers.«arxiv-2102.02608».errorMinAlphabet_completeUniformFin_half`,
  `Papers.«arxiv-2102.02608».linearErrorMinAlphabet_completeUniformFin_half`: equivalence between
  error codes on $G$ and erasure codes on $G^{\mathrm{era}}$ and specialization to $\kappa_{n,t}$
  and $\kappa_{n,(n-k)/2}$.
* `Papers.«arxiv-2102.02608».errorMinAlphabet_le_completeUniformFin_edgeComplement`,
  `Papers.«arxiv-2102.02608».errorMinAlphabet_le_completeUniformFin_edgeComplement_of_even`:
  upper bounds on $p_k(G)$ via $\chi(\bar{G})$.
* `Papers.«arxiv-2102.02608».cycleSixGraph`,
  `Papers.«arxiv-2102.02608».errorMinAlphabet_cycleSixGraph`,
  `Papers.«arxiv-2102.02608».strongChromaticNumber_edgeComplement_cycleSixGraph`,
  `Papers.«arxiv-2102.02608».five_le_errorMinAlphabet_completeUniformFin_six_two`: 6-cycle gap
  example $p_2(C_6) = 2 < 5 \le p_2(\kappa_{6,2})$.
* `Papers.«arxiv-2102.02608».exists_errorHypergraph_eq_erasureMinAlphabet`: lifting an erasure
  hypergraph $G_0^{\mathrm{era}}$ on $[n]$ to an error hypergraph $G^{\mathrm{err}}$ on $2n - k$
  vertices (`V(G_err) = Set.univ`, `V(G_err).ncard = 2 * n - k`) with
  $p_k(G^{\mathrm{err}}) = q_k(G_0^{\mathrm{era}})$ and
  $p_{k,\mathrm{lin}}(G^{\mathrm{err}}) = q_{k,\mathrm{lin}}(G_0^{\mathrm{era}})$.
* `Papers.«arxiv-2102.02608».corollaryOne_valid_chain`,
  `Papers.«arxiv-2102.02608».corollaryOne_ceil_repair`,
  `Papers.«arxiv-2102.02608».corollaryOne_ceil_repair_lt_top`,
  `Papers.«arxiv-2102.02608».corollaryOne_of_even`,
  `Papers.«arxiv-2102.02608».corollaryOne_second_ineq_counterexample`: valid chain, finite
  ceiling repair on $2\lceil(\chi - k)/2\rceil + k$ vertices, even-parity $\chi$-vertex bound,
  and odd-parity counterexample for `\label{cor:p-upper bound col}`.
* `Papers.«arxiv-2102.02608».detectMinAlphabet_eq_erasureMinAlphabet_edgeComplement`: equality
  $r_k(G) = q_k(\bar{G})$ between error detection and edge-complement erasure correction.

## Source correspondence

* `CodedCooperative31.tex`:
  line 546 following `\label{def:p_parameter}` (`errorMinAlphabet_completeUniformFin`,
  `linearErrorMinAlphabet_completeUniformFin`, `errorMinAlphabet_completeUniformFin_half`,
  `linearErrorMinAlphabet_completeUniformFin_half`),
  `\label{prop:p-upper bound col}` (`errorMinAlphabet_le_completeUniformFin_edgeComplement`,
  `errorMinAlphabet_le_completeUniformFin_edgeComplement_of_even`),
  6-cycle example (`cycleSixGraph`, `errorMinAlphabet_cycleSixGraph`,
  `strongChromaticNumber_edgeComplement_cycleSixGraph`,
  `five_le_errorMinAlphabet_completeUniformFin_six_two`),
  `\label{prop:errors}` (`isGoodErrorEncoder_iff_errorToErasure`,
  `errorMinAlphabet_eq_errorToErasure`, `linearErrorMinAlphabet_eq_errorToErasure`),
  `\label{cor:p-upper bound col}` (`corollaryOne_valid_chain`, `corollaryOne_ceil_repair`,
  `corollaryOne_ceil_repair_lt_top`, `corollaryOne_of_even`,
  `corollaryOne_second_ineq_counterexample`),
  `\label{thm:errors}` (`exists_errorHypergraph_eq_erasureMinAlphabet`),
  `\label{prop:era-detecting}` (`detectMinAlphabet_eq_erasureMinAlphabet_edgeComplement`).

## Formalization Notes

* In `\label{cor:p-upper bound col}`, the chain
  $p_k(G^{\mathrm{err}}) \le q_k(G^{\mathrm{era}}) \le q_k(\kappa_{\chi_k(G^{\mathrm{era}}),k})
  \le [\chi_k(G^{\mathrm{era}})-1]_{\mathrm{pp}}$
  is valid, whereas the deduced bound
  $p_k(G^{\mathrm{err}}) \le p_k(\kappa_{\chi,\lfloor(\chi-k)/2\rfloor})$ fails when $\chi - k$
  is odd: lifting $\kappa_{5,2}$ at $k = 2$ gives an 8-vertex hypergraph $G^{\mathrm{err}}$ with
  $p_2(G^{\mathrm{err}}) = 4$ and $\chi = \chi_2(G^{\mathrm{era}}) = 5$, while
  $p_2(\kappa_{5,\lfloor(5-2)/2\rfloor}) = p_2(\kappa_{5,1}) = q_2(\kappa_{5,3}) = 2 < 4$.
  Replacing the floor by $\lceil(\chi - k)/2\rceil = (\chi - k + 1)/2$ repairs the inequality,
  but keeping $\chi$ vertices with $\lceil(\chi - k)/2\rceil$ makes the RHS evaluate to $\top$ on
  odd $\chi - k$ with $k \ge 1$ (since $2\lceil(\chi - k)/2\rceil > \chi - k$ leaves fewer than
  $k$ uncorrupted vertices). Thus `corollaryOne_ceil_repair` uses
  $2\lceil(\chi - k)/2\rceil + k$ vertices (which is finite `< ⊤`, verified by
  `corollaryOne_ceil_repair_lt_top`), and `corollaryOne_of_even` recovers the exact $\chi$-vertex
  bound when `Even (χ - k)`.
* In `\label{prop:p-upper bound col}`, the authors assume $\chi - k$ is even in the proof; when
  $\chi - k$ is odd, the Fano plane hypergraph on 7 vertices at $k = 2$ has
  $p_2(G) \ge 6$ and $\chi(\bar{G}) = 7$, while
  $p_2(\kappa_{7,\lfloor(7-2)/2\rfloor}) = p_2(\kappa_{7,2}) = q_2(\kappa_{7,3}) \le 3$. Using
  $2\lceil(\chi - k)/2\rceil + k$ vertices with $\lceil(\chi - k)/2\rceil$ (or requiring
  `Even (χ - k)`) repairs the bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02608

open Hypergraph

section ErrorToErasure

variable {V : Type*}

/-- **Exact equivalence between good error encoders for $G$ and good erasure encoders for
$G^{\mathrm{era}}$**. -/
theorem isGoodErrorEncoder_iff_errorToErasure (G : Hypergraph V) {F : Type*} [Nonempty F]
    (k : ℕ) (C : (Fin k → F) → (V(G) → F)) :
    IsGoodErrorEncoder G k C ↔ IsGoodErasureEncoder (errorToErasure G) k C := by
  rw [isGoodErrorEncoder_iff_disjoint_overwrite G k C,
    isGoodErasureEncoder_iff_injective (errorToErasure G) k C]
  refine ⟨fun hdisj f hf m₁ m₂ hm ↦ ?_, fun hinj e₁ he₁ e₂ he₂ m₁ m₂ v₁ v₂ heq ↦ ?_⟩
  · obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := mem_errorToErasure_edgeSet.mp hf
    let y : V(G) → F :=
      fun i ↦ @ite _ ((i : V) ∈ e₂) (Classical.propDecidable _) (C m₁ i) (C m₂ i)
    have hy₁ : overwriteWord G e₁ (C m₁) y = y := by
      ext i; by_cases hi₁ : (i : V) ∈ e₁
      · rw [overwriteWord_of_mem _ _ hi₁]
      · rw [overwriteWord_of_notMem _ _ hi₁]; dsimp only [y]; split_ifs with hi₂
        · rfl
        · exact congrFun hm ⟨i, i.2, fun hmem ↦ hmem.elim hi₁ hi₂⟩
    have hy₂ : overwriteWord G e₂ (C m₂) y = y := by
      ext i; by_cases hi₂ : (i : V) ∈ e₂
      · rw [overwriteWord_of_mem _ _ hi₂]
      · rw [overwriteWord_of_notMem _ _ hi₂]; dsimp only [y]; simp [hi₂]
    exact hdisj e₁ he₁ e₂ he₂ m₁ m₂ y y (hy₁.trans hy₂.symm)
  · refine hinj (V(G) \ (e₁ ∪ e₂)) ⟨e₁, he₁, e₂, he₂, rfl⟩ (funext fun v ↦ ?_)
    have hv₁ : (v.1 : V) ∉ e₁ := fun h ↦ v.2.2 (Or.inl h)
    have hv₂ : (v.1 : V) ∉ e₂ := fun h ↦ v.2.2 (Or.inr h)
    have hcongr := congrFun heq v.1
    rwa [overwriteWord_of_notMem (G := G) _ _ hv₁,
      overwriteWord_of_notMem (G := G) _ _ hv₂] at hcongr

/-- **Equality $p_k(G) = q_k(G^{\mathrm{era}})$**. -/
theorem errorMinAlphabet_eq_errorToErasure (G : Hypergraph V) (k : ℕ) :
    errorMinAlphabet G k = erasureMinAlphabet (errorToErasure G) k := by
  rw [errorMinAlphabet_def, erasureMinAlphabet_def]
  congr 1 with q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun m ↦ and_congr (and_congr_right fun hm2 ↦ ?_) Iff.rfl
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact exists_congr fun C ↦ isGoodErrorEncoder_iff_errorToErasure G k C

/-- **Equality $p_{k,\mathrm{lin}}(G) = q_{k,\mathrm{lin}}(G^{\mathrm{era}})$**. -/
theorem linearErrorMinAlphabet_eq_errorToErasure (G : Hypergraph V) (k : ℕ) :
    linearErrorMinAlphabet G k = linearErasureMinAlphabet (errorToErasure G) k := by
  rw [linearErrorMinAlphabet_def, linearErasureMinAlphabet_def]
  congr 1 with q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun m ↦ and_congr ?_ Iff.rfl
  refine exists_congr fun F ↦ exists_congr fun hF ↦ exists_congr fun hFin ↦
    and_congr_right fun _ ↦ ?_
  have : Nonempty F := hF.toNontrivial.to_nonempty
  exact exists_congr fun C ↦ isGoodErrorEncoder_iff_errorToErasure G k C

/-- For `2 * t ≤ n`, good erasure encoders on `(completeUniformFin n t)ᵉʳᵃ` coincide with good
erasure encoders on `completeUniformFin n (n - 2 * t)`. -/
theorem isGoodErasureEncoder_errorToErasure_completeUniformFin_iff {n t k : ℕ} (htn : 2 * t ≤ n)
    {F : Type*} [Nonempty F] (C : (Fin k → F) → (Fin n → F)) :
    IsGoodErasureEncoder (errorToErasure (completeUniformFin n t)) k (fun m v ↦ C m v.1) ↔
      IsGoodErasureEncoder (completeUniformFin n (n - 2 * t)) k (fun m v ↦ C m v.1) := by
  rw [isGoodErasureEncoder_iff_injective (errorToErasure (completeUniformFin n t)) k _,
    isGoodErasureEncoder_iff_injective (completeUniformFin n (n - 2 * t)) k _]
  refine ⟨fun h f hf m₁ m₂ hm ↦ ?_, fun h f hf ↦ ?_⟩
  · rw [mem_completeUniformFin_edgeSet] at hf
    have hcomp_card : (Set.univ \ f).ncard = 2 * t := by
      rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ, Nat.card_fin, hf]
      omega
    obtain ⟨e₁, he₁_sub, he₁_card⟩ :=
      Set.exists_subset_card_eq (show t ≤ (Set.univ \ f).ncard by omega)
    let e₂ := (Set.univ \ f) \ e₁
    have he₂_card : e₂.ncard = t := by
      rw [Set.ncard_sdiff he₁_sub (Set.toFinite _), hcomp_card, he₁_card]; omega
    have hunion : e₁ ∪ e₂ = Set.univ \ f := by
      ext x
      simp only [e₂, Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and]
      by_cases hx : x ∈ e₁
      · exact ⟨fun _ ↦ (he₁_sub hx).2, fun _ ↦ Or.inl hx⟩
      · simp [hx]
    have hf_mem : f ∈ E(errorToErasure (completeUniformFin n t)) := by
      refine ⟨e₁, mem_completeUniformFin_edgeSet.mpr he₁_card,
        e₂, mem_completeUniformFin_edgeSet.mpr he₂_card, ?_⟩
      rw [completeUniformFin_vertexSet, hunion, Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]
    exact h f hf_mem (funext fun v ↦
      congrFun hm ⟨⟨v.1.1, by rw [completeUniformFin_vertexSet]; trivial⟩, v.2⟩)
  · obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := mem_errorToErasure_edgeSet.mp hf
    rw [mem_completeUniformFin_edgeSet] at he₁ he₂
    have hunion_le : (e₁ ∪ e₂).ncard ≤ 2 * t := by
      calc (e₁ ∪ e₂).ncard ≤ e₁.ncard + e₂.ncard := Set.ncard_union_le e₁ e₂
        _ = 2 * t := by omega
    have hf_ge : n - 2 * t ≤ (V(completeUniformFin n t) \ (e₁ ∪ e₂)).ncard := by
      rw [completeUniformFin_vertexSet, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _),
        Set.ncard_univ, Nat.card_fin]
      omega
    obtain ⟨f₀, hf₀_sub, hf₀_card⟩ := Set.exists_subset_card_eq hf_ge
    intro m₁ m₂ hm
    refine h f₀ (mem_completeUniformFin_edgeSet.mpr hf₀_card) (funext fun v ↦ ?_)
    exact congrFun hm
      ⟨⟨v.1.1, by rw [errorToErasure_vertexSet, completeUniformFin_vertexSet]; trivial⟩,
        hf₀_sub v.2⟩

private lemma errorMinAlphabet_zero (G : Hypergraph V) : errorMinAlphabet G 0 = 2 := by
  refine le_antisymm ?_ (two_le_errorMinAlphabet G 0)
  rw [errorMinAlphabet_eq_errorToErasure]
  exact erasureMinAlphabet_le_natCast_iff.mpr ⟨2, le_rfl, le_rfl, fun _ _ ↦ 0,
    (isGoodErasureEncoder_iff_injective _ 0 _).mpr fun _ _ m₁ m₂ _ ↦ Subsingleton.elim m₁ m₂⟩

/-- For `2 * t + k ≤ n`, $p_k(\kappa_{n,t}) = q_k(\kappa_{n,n-2t})$. -/
theorem errorMinAlphabet_completeUniformFin {n t k : ℕ} (htk : 2 * t + k ≤ n) :
    errorMinAlphabet (completeUniformFin n t) k =
      erasureMinAlphabet (completeUniformFin n (n - 2 * t)) k := by
  rw [errorMinAlphabet_eq_errorToErasure]
  refine le_antisymm ?_ ?_
  · rw [erasureMinAlphabet_def (completeUniformFin n (n - 2 * t)), le_sInf_iff]
    rintro _ ⟨q, ⟨hq2, C, hC⟩, rfl⟩
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    let C₀ : (Fin k → Fin q) → (Fin n → Fin q) :=
      fun m i ↦ C m ⟨i, by rw [completeUniformFin_vertexSet]; trivial⟩
    have hC₀ : IsGoodErasureEncoder (errorToErasure (completeUniformFin n t)) k
        (fun m v ↦ C₀ m v.1) :=
      (isGoodErasureEncoder_errorToErasure_completeUniformFin_iff (by omega) C₀).mpr hC
    exact erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq2, _, hC₀⟩
  · rw [erasureMinAlphabet_def (errorToErasure (completeUniformFin n t)), le_sInf_iff]
    rintro _ ⟨q, ⟨hq2, C, hC⟩, rfl⟩
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    let C₀ : (Fin k → Fin q) → (Fin n → Fin q) :=
      fun m i ↦ C m ⟨i, by rw [errorToErasure_vertexSet, completeUniformFin_vertexSet]; trivial⟩
    have hC₀ : IsGoodErasureEncoder (completeUniformFin n (n - 2 * t)) k
        (fun m v ↦ C₀ m v.1) :=
      (isGoodErasureEncoder_errorToErasure_completeUniformFin_iff (by omega) C₀).mp hC
    exact erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq2, _, hC₀⟩

/-- For `2 * t + k ≤ n`,
$p_{k,\mathrm{lin}}(\kappa_{n,t}) = q_{k,\mathrm{lin}}(\kappa_{n,n-2t})$. -/
theorem linearErrorMinAlphabet_completeUniformFin {n t k : ℕ} (htk : 2 * t + k ≤ n) :
    linearErrorMinAlphabet (completeUniformFin n t) k =
      linearErasureMinAlphabet (completeUniformFin n (n - 2 * t)) k := by
  rw [linearErrorMinAlphabet_eq_errorToErasure]
  refine le_antisymm ?_ ?_
  · rw [linearErasureMinAlphabet_def (completeUniformFin n (n - 2 * t)), le_sInf_iff]
    rintro _ ⟨_, ⟨F, hF, hFin, rfl, C, hC⟩, rfl⟩
    have : Nonempty F := hF.toNontrivial.to_nonempty
    let C₀ : (Fin k → F) →ₗ[F] (Fin n → F) :=
      (LinearMap.funLeft F F
        (fun i : Fin n ↦ (⟨i, by rw [completeUniformFin_vertexSet]; trivial⟩ :
          V(completeUniformFin n (n - 2 * t))))).comp C
    let C' : (Fin k → F) →ₗ[F] (V(errorToErasure (completeUniformFin n t)) → F) :=
      (LinearMap.funLeft F F (Subtype.val :
        V(errorToErasure (completeUniformFin n t)) → Fin n)).comp C₀
    have hC' : IsGoodErasureEncoder (errorToErasure (completeUniformFin n t)) k C' :=
      (isGoodErasureEncoder_errorToErasure_completeUniformFin_iff (by omega) C₀).mpr hC
    exact @linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder _
      (errorToErasure (completeUniformFin n t)) F hF hFin k C' hC'
  · rw [linearErasureMinAlphabet_def (errorToErasure (completeUniformFin n t)), le_sInf_iff]
    rintro _ ⟨_, ⟨F, hF, hFin, rfl, C, hC⟩, rfl⟩
    have : Nonempty F := hF.toNontrivial.to_nonempty
    let C₀ : (Fin k → F) →ₗ[F] (Fin n → F) :=
      (LinearMap.funLeft F F
        (fun i : Fin n ↦ (⟨i, by
          rw [errorToErasure_vertexSet, completeUniformFin_vertexSet]; trivial⟩ :
          V(errorToErasure (completeUniformFin n t))))).comp C
    let C' : (Fin k → F) →ₗ[F] (V(completeUniformFin n (n - 2 * t)) → F) :=
      (LinearMap.funLeft F F (Subtype.val :
        V(completeUniformFin n (n - 2 * t)) → Fin n)).comp C₀
    have hC' : IsGoodErasureEncoder (completeUniformFin n (n - 2 * t)) k C' :=
      (isGoodErasureEncoder_errorToErasure_completeUniformFin_iff (by omega) C₀).mp hC
    exact @linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder _
      (completeUniformFin n (n - 2 * t)) F hF hFin k C' hC'

/-- For `k ≤ n` and `Even (n - k)`, $p_k(\kappa_{n,(n-k)/2}) = q_k(\kappa_{n,k})$. -/
theorem errorMinAlphabet_completeUniformFin_half {n k : ℕ} (hkn : k ≤ n) (heven : Even (n - k)) :
    errorMinAlphabet (completeUniformFin n ((n - k) / 2)) k =
      erasureMinAlphabet (completeUniformFin n k) k := by
  obtain ⟨r, hr⟩ := heven
  have h1 : 2 * ((n - k) / 2) + k ≤ n := by omega
  have h2 : n - 2 * ((n - k) / 2) = k := by omega
  rw [errorMinAlphabet_completeUniformFin h1, h2]

/-- For `k ≤ n` and `Even (n - k)`,
$p_{k,\mathrm{lin}}(\kappa_{n,(n-k)/2}) = q_{k,\mathrm{lin}}(\kappa_{n,k})$. -/
theorem linearErrorMinAlphabet_completeUniformFin_half {n k : ℕ} (hkn : k ≤ n)
    (heven : Even (n - k)) :
    linearErrorMinAlphabet (completeUniformFin n ((n - k) / 2)) k =
      linearErasureMinAlphabet (completeUniformFin n k) k := by
  obtain ⟨r, hr⟩ := heven
  have h1 : 2 * ((n - k) / 2) + k ≤ n := by omega
  have h2 : n - 2 * ((n - k) / 2) = k := by omega
  rw [linearErrorMinAlphabet_completeUniformFin h1, h2]

end ErrorToErasure

section ComplementColoringBound

variable {V : Type*}

private lemma erasureMinAlphabet_errorToErasure_eq_two_of_empty {G : Hypergraph V} {k : ℕ}
    (hemp : E(G) = ∅) : erasureMinAlphabet (errorToErasure G) k = 2 := by
  refine le_antisymm (erasureMinAlphabet_le_natCast_iff.mpr ⟨2, le_rfl, le_rfl,
    fun _ _ ↦ (0 : Fin 2), (isGoodErasureEncoder_iff_injective _ k _).mpr ?_⟩)
    (two_le_erasureMinAlphabet _ k)
  rintro f ⟨e₁, he₁, _⟩
  rw [hemp] at he₁
  exact False.elim he₁

private lemma ncard_le_strongChromaticNumber_edgeComplement {G : Hypergraph V} [Finite V(G)]
    {e : Set V} (he : e ∈ E(G)) :
    (V(G) \ e).ncard ≤ strongChromaticNumber (edgeComplement G) := by
  have hfin_comp : Finite V(edgeComplement G) := by
    rw [edgeComplement_vertexSet]; infer_instance
  obtain ⟨g, hg⟩ := exists_isStrongColoring_strongChromaticNumber (edgeComplement G)
  have hinj := hg (V(G) \ e) ⟨e, he, rfl⟩
  have himg := hinj.ncard_image
  have hsub : {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e}.ncard = (V(G) \ e).ncard := by
    have hval : Subtype.val '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e} = V(G) \ e := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, hax⟩ ↦ hax ▸ hx, fun hx ↦ ⟨x, hx.1, hx, rfl⟩⟩
    conv_rhs => rw [← hval]
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm
  have hle : (g '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e}).ncard ≤
      strongChromaticNumber (edgeComplement G) := by
    have hsub_u : g '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e} ⊆
        (Set.univ : Set (Fin (strongChromaticNumber (edgeComplement G)))) := Set.subset_univ _
    simpa [Set.ncard_univ, Nat.card_fin] using Set.ncard_le_ncard hsub_u (Set.toFinite _)
  omega

/-- **General complement-coloring upper bound on $p_k(G)$** using the ceiling
$t = \lceil(\chi(\bar{G}) - k)/2\rceil = (\chi(\bar{G}) - k + 1)/2$ on $2t + k$ vertices. -/
theorem errorMinAlphabet_le_completeUniformFin_edgeComplement {G : Hypergraph V} [Finite V(G)]
    {k : ℕ} (hp : errorMinAlphabet G k < ⊤) :
    errorMinAlphabet G k ≤
      errorMinAlphabet
        (completeUniformFin (2 * ((strongChromaticNumber (edgeComplement G) - k + 1) / 2) + k)
          ((strongChromaticNumber (edgeComplement G) - k + 1) / 2)) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [errorMinAlphabet_zero]; exact two_le_errorMinAlphabet _ 0
  have hfin_era : Finite V(errorToErasure G) := by
    rw [errorToErasure_vertexSet]; infer_instance
  have hfin_comp : Finite V(edgeComplement G) := by
    rw [edgeComplement_vertexSet]; infer_instance
  set χ := strongChromaticNumber (edgeComplement G)
  set t := (χ - k + 1) / 2
  rw [errorMinAlphabet_eq_errorToErasure]
  rcases E(G).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · rw [erasureMinAlphabet_errorToErasure_eq_two_of_empty hemp]
    exact two_le_errorMinAlphabet _ k
  · have hq : erasureMinAlphabet (errorToErasure G) k < ⊤ := by
      rwa [← errorMinAlphabet_eq_errorToErasure]
    have hk_le_χ : k ≤ χ := by
      have hk_le : k ≤ (V(G) \ e₀).ncard := by
        have hmem : V(G) \ e₀ ∈ E(errorToErasure G) :=
          ⟨e₀, he₀, e₀, he₀, by rw [Set.union_self]⟩
        exact (erasureMinAlphabet_lt_top_iff.mp hq) (V(G) \ e₀) hmem
      exact hk_le.trans (ncard_le_strongChromaticNumber_edgeComplement he₀)
    have hχ_le_N : χ ≤ 2 * t + k := by omega
    have hN_sub : 2 * t + k - 2 * t = k := by omega
    rw [errorMinAlphabet_completeUniformFin le_rfl, hN_sub]
    obtain ⟨g, hg⟩ := exists_isStrongColoring_strongChromaticNumber (edgeComplement G)
    let g' : V(errorToErasure G) → Fin (2 * t + k) := fun v ↦ Fin.castLE hχ_le_N (g v)
    have hcol : IsKColoring (errorToErasure G) k g' := by
      rintro f ⟨e₁, he₁, e₂, he₂, rfl⟩
      refine ⟨Set.toFinite _, ?_⟩
      have hsub : {v : V(errorToErasure G) | (v : V) ∈ V(G) \ (e₁ ∪ e₂)} ⊆
          {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e₁} := fun v hv ↦
        ⟨hv.1, fun h1 ↦ hv.2 (Or.inl h1)⟩
      have hinj_f : Set.InjOn g' {v : V(errorToErasure G) | (v : V) ∈ V(G) \ (e₁ ∪ e₂)} :=
        (Fin.castLE_injective hχ_le_N).injOn.comp ((hg (V(G) \ e₁) ⟨e₁, he₁, rfl⟩).mono hsub)
          (Set.mapsTo_univ _ _)
      rw [hinj_f.ncard_image]
      have hval : Subtype.val '' {v : V(errorToErasure G) | (v : V) ∈ V(G) \ (e₁ ∪ e₂)} =
          V(G) \ (e₁ ∪ e₂) := by
        ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨_, _, hx, hax⟩ ↦ hax ▸ hx, fun hx ↦ ⟨x, hx.1, hx, rfl⟩⟩
      have hnc : {v : V(errorToErasure G) | (v : V) ∈ V(G) \ (e₁ ∪ e₂)}.ncard =
          (V(G) \ (e₁ ∪ e₂)).ncard := by
        conv_rhs => rw [← hval]
        exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      rw [hnc]
      exact (erasureMinAlphabet_lt_top_iff.mp hq) (V(G) \ (e₁ ∪ e₂)) ⟨e₁, he₁, e₂, he₂, rfl⟩
    rw [erasureMinAlphabet_def (completeUniformFin (2 * t + k) k), le_sInf_iff]
    rintro _ ⟨q, ⟨hq2, C₀, hC₀⟩, rfl⟩
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    let C : (Fin k → Fin q) → (V(errorToErasure G) → Fin q) :=
      fun m v ↦ C₀ m ((completeUniformVertexEquiv k (Fin (2 * t + k))).symm (g' v))
    refine erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq2, C, ?_⟩
    rw [isGoodErasureEncoder_iff_injective] at hC₀ ⊢
    intro f hf m₁ m₂ hm
    obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_card_eq (hcol f hf).2
    refine hC₀ s (mem_completeUniformFin_edgeSet.mpr hs_card) (funext fun u ↦ ?_)
    obtain ⟨v, hv_f, hgv⟩ := hs_sub u.2
    have hu_eq : (completeUniformVertexEquiv k (Fin (2 * t + k))).symm (g' v) = u.1 :=
      Subtype.ext hgv
    simpa [C, hu_eq] using congrFun hm ⟨v, hv_f⟩

/-- Complement-coloring upper bound when $\chi(\bar{G}) - k$ is even:
$p_k(G) \le p_k(\kappa_{\chi, (\chi - k)/2})$ where $\chi = \chi(\bar{G})$. -/
theorem errorMinAlphabet_le_completeUniformFin_edgeComplement_of_even {G : Hypergraph V}
    [Finite V(G)] {k : ℕ} (hp : errorMinAlphabet G k < ⊤)
    (hparity : Even (strongChromaticNumber (edgeComplement G) - k)) :
    errorMinAlphabet G k ≤
      errorMinAlphabet
        (completeUniformFin (strongChromaticNumber (edgeComplement G))
          ((strongChromaticNumber (edgeComplement G) - k) / 2)) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [errorMinAlphabet_zero]; exact two_le_errorMinAlphabet _ 0
  have hfin_era : Finite V(errorToErasure G) := by
    rw [errorToErasure_vertexSet]; infer_instance
  set χ := strongChromaticNumber (edgeComplement G)
  have hle : errorMinAlphabet G k ≤
      errorMinAlphabet (completeUniformFin (2 * ((χ - k + 1) / 2) + k) ((χ - k + 1) / 2)) k :=
    errorMinAlphabet_le_completeUniformFin_edgeComplement hp
  rcases E(G).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · rw [errorMinAlphabet_eq_errorToErasure, erasureMinAlphabet_errorToErasure_eq_two_of_empty hemp]
    exact two_le_errorMinAlphabet _ k
  · have hq : erasureMinAlphabet (errorToErasure G) k < ⊤ := by
      rwa [← errorMinAlphabet_eq_errorToErasure]
    have hk_le_χ : k ≤ χ :=
      ((erasureMinAlphabet_lt_top_iff.mp hq) (V(G) \ e₀)
        ⟨e₀, he₀, e₀, he₀, by rw [Set.union_self]⟩).trans
        (ncard_le_strongChromaticNumber_edgeComplement he₀)
    obtain ⟨r, hr⟩ := hparity
    have ht_eq : (χ - k + 1) / 2 = (χ - k) / 2 := by omega
    rw [ht_eq] at hle
    have hN_eq : 2 * ((χ - k) / 2) + k = χ := by omega
    rwa [hN_eq] at hle

/-- The Fano plane hypergraph on `Fin 7` whose 7 edges are `{i, i + 1, i + 3}` (`i : Fin 7`). -/
@[expose] def fanoHypergraph : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin 7) | ∃ i : Fin 7, e = {i, i + 1, i + 3}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp] theorem fanoHypergraph_vertexSet : V(fanoHypergraph) = Set.univ := rfl
@[simp, grind =] theorem mem_fanoHypergraph_edgeSet {e : Set (Fin 7)} :
    e ∈ E(fanoHypergraph) ↔ ∃ i : Fin 7, e = {i, i + 1, i + 3} := Iff.rfl

private def fanoTernaryCol : Fin 7 → Fin 2 → ZMod 3 :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, 2], ![1, 0], ![0, 1], ![1, 1]]

private def fanoComplementPair (d : Fin 7) : Fin 7 × Fin 7 :=
  match d.1 with
  | 1 => (2, 3)
  | 2 => (3, 5)
  | 3 => (1, 5)
  | 4 => (2, 5)
  | 5 => (1, 3)
  | _ => (1, 2)

private lemma eq_of_two_linear_det_ne {F : Type*} [Field F] {u v x y : Fin 2 → F}
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0)
    (hu : x 0 * u 0 + x 1 * u 1 = y 0 * u 0 + y 1 * u 1)
    (hv : x 0 * v 0 + x 1 * v 1 = y 0 * v 0 + y 1 * v 1) : x = y := by
  have h1 : (x 0 - y 0) * u 0 + (x 1 - y 1) * u 1 = 0 := by linear_combination hu
  have h2 : (x 0 - y 0) * v 0 + (x 1 - y 1) * v 1 = 0 := by linear_combination hv
  have hx0 : (x 0 - y 0) * (u 0 * v 1 - u 1 * v 0) = 0 := by
    calc (x 0 - y 0) * (u 0 * v 1 - u 1 * v 0)
        = ((x 0 - y 0) * u 0 + (x 1 - y 1) * u 1) * v 1 -
            ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1) * u 1 := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hx1 : (x 1 - y 1) * (u 0 * v 1 - u 1 * v 0) = 0 := by
    calc (x 1 - y 1) * (u 0 * v 1 - u 1 * v 0)
        = ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1) * u 0 -
            ((x 0 - y 0) * u 0 + (x 1 - y 1) * u 1) * v 0 := by ring
      _ = 0 := by rw [h1, h2]; ring
  have h0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_right hdet)
  have h1' : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp hx1).resolve_right hdet)
  ext j; fin_cases j <;> assumption

private lemma pair_mem_errorToErasure_fanoHypergraph {a b : Fin 7} (hab : a ≠ b) :
    ({a, b} : Set (Fin 7)) ∈ E(errorToErasure fanoHypergraph) := by
  have hex0 : ∀ d : Fin 7, d ≠ 0 → ∀ z : Fin 7,
      (z ≠ (fanoComplementPair d).1 ∧ z ≠ (fanoComplementPair d).1 + 1 ∧
        z ≠ (fanoComplementPair d).1 + 3 ∧ z ≠ (fanoComplementPair d).2 ∧
        z ≠ (fanoComplementPair d).2 + 1 ∧ z ≠ (fanoComplementPair d).2 + 3) ↔
        (z = 0 ∨ z = d) := by decide
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let i : Fin 7 := a + (fanoComplementPair (b - a)).1
  let j : Fin 7 := a + (fanoComplementPair (b - a)).2
  refine ⟨{i, i + 1, i + 3}, ⟨i, rfl⟩, {j, j + 1, j + 3}, ⟨j, rfl⟩, ?_⟩
  ext x
  simp only [fanoHypergraph_vertexSet, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have h := hex0 (b - a) hd (x - a)
  have hs1 : (x - a = (fanoComplementPair (b - a)).1) ↔ (x = i) := by
    dsimp [i]; rw [sub_eq_iff_eq_add]; exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
  have hs2 : (x - a = (fanoComplementPair (b - a)).1 + 1) ↔ (x = i + 1) := by
    dsimp [i]; rw [sub_eq_iff_eq_add]; exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
  have hs3 : (x - a = (fanoComplementPair (b - a)).1 + 3) ↔ (x = i + 3) := by
    dsimp [i]; rw [sub_eq_iff_eq_add]; exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
  have hs4 : (x - a = (fanoComplementPair (b - a)).2) ↔ (x = j) := by
    dsimp [j]; rw [sub_eq_iff_eq_add]; exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
  have hs5 : (x - a = (fanoComplementPair (b - a)).2 + 1) ↔ (x = j + 1) := by
    dsimp [j]; rw [sub_eq_iff_eq_add]; exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
  have hs6 : (x - a = (fanoComplementPair (b - a)).2 + 3) ↔ (x = j + 3) := by
    dsimp [j]; rw [sub_eq_iff_eq_add]; exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
  have hx0 : (x - a = 0) ↔ (x = a) := sub_eq_zero
  have hxb : (x - a = b - a) ↔ (x = b) := by
    constructor <;> intro h <;> [exact sub_left_injective h; rw [h]]
  simpa [hs1, hs2, hs3, hs4, hs5, hs6, hx0, hxb, and_assoc] using h

private lemma six_le_errorMinAlphabet_fanoHypergraph :
    6 ≤ errorMinAlphabet fanoHypergraph 2 := by
  change ((6 : ℕ) : ℕ∞) ≤ errorMinAlphabet fanoHypergraph 2
  rw [errorMinAlphabet_eq_errorToErasure, erasureMinAlphabet_def, le_sInf_image_natCast_iff]
  rintro q ⟨hq2, C, hC⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  rw [isGoodErasureEncoder_iff_injective] at hC
  let vOf (i : Fin 7) : V(completeUniformFin 7 2) := ⟨i, by simp⟩
  have hC_mds : IsGoodErasureEncoder (completeUniformFin 7 2) 2
      (fun m v ↦ C m ⟨v.1, trivial⟩) := by
    rw [isGoodErasureEncoder_iff_injective]
    intro f hf m₁ m₂ hm
    rw [mem_completeUniformFin_edgeSet, Set.ncard_eq_two] at hf
    obtain ⟨a, b, hab, rfl⟩ := hf
    refine hC {a, b} (pair_mem_errorToErasure_fanoHypergraph hab) (funext fun v ↦ ?_)
    have hcongr := congrFun hm ⟨vOf v.1.1, v.2⟩
    dsimp only [vOf] at hcongr
    exact hcongr
  obtain ⟨S, hS⟩ := (exists_isGoodErasureEncoder_completeUniform_iff_isNonlinearMDS
    (V := Fin 7) (F := Fin q) (k := 2) (by decide)).mp ⟨_, hC_mds⟩
  have hlen := (CodingTheory.nonlinearMDSConjectureAt_def q 2).mp
    (CodingTheory.nonlinearMDSConjectureAt_two hq2) 7 ⟨S, hS⟩
  rw [CodingTheory.mdsConjectureMaxLength_def] at hlen
  split_ifs at hlen <;> omega

private lemma strongChromaticNumber_edgeComplement_fanoHypergraph :
    strongChromaticNumber (edgeComplement fanoHypergraph) = 7 := by
  have hfin_comp : Finite V(edgeComplement fanoHypergraph) := by
    rw [edgeComplement_vertexSet]; infer_instance
  refine le_antisymm ((strongChromaticNumber_le_iff _).mpr ⟨fun v ↦ v.1,
    isStrongColoring_of_injective Subtype.val_injective⟩) ?_
  obtain ⟨g, hg⟩ := exists_isStrongColoring_strongChromaticNumber (edgeComplement fanoHypergraph)
  have hex : ∀ x y : Fin 7, x ≠ y → ∃ i : Fin 7,
      x ∉ ({i, i + 1, i + 3} : Set (Fin 7)) ∧ y ∉ ({i, i + 1, i + 3} : Set (Fin 7)) := by
    decide
  have hinj : Function.Injective g := by
    intro u v huv; by_contra hne
    obtain ⟨i, hu, hv⟩ := hex u.1 v.1 (fun h ↦ hne (Subtype.ext h))
    exact hne (hg (Set.univ \ {i, i + 1, i + 3}) ⟨{i, i + 1, i + 3}, ⟨i, rfl⟩, rfl⟩
      ⟨trivial, hu⟩ ⟨trivial, hv⟩ huv)
  let _ := Fintype.ofFinite V(edgeComplement fanoHypergraph)
  have hcard := Fintype.card_le_of_injective g hinj
  have hcard_v : Fintype.card V(edgeComplement fanoHypergraph) = 7 := by
    rw [← Nat.card_eq_fintype_card, edgeComplement_vertexSet]; simp
  rw [hcard_v, Fintype.card_fin] at hcard
  exact hcard

private lemma errorMinAlphabet_completeUniformFin_seven_two_le_three :
    errorMinAlphabet (completeUniformFin 7 ((7 - 2) / 2)) 2 ≤ 3 := by
  change errorMinAlphabet (completeUniformFin 7 2) 2 ≤ 3
  rw [errorMinAlphabet_completeUniformFin (by decide)]
  have hdet : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      fanoTernaryCol a 0 * fanoTernaryCol b 1 - fanoTernaryCol a 1 * fanoTernaryCol b 0 ≠ 0 ∨
      fanoTernaryCol a 0 * fanoTernaryCol c 1 - fanoTernaryCol a 1 * fanoTernaryCol c 0 ≠ 0 ∨
      fanoTernaryCol b 0 * fanoTernaryCol c 1 - fanoTernaryCol b 1 * fanoTernaryCol c 0 ≠ 0 := by
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let vOf (i : Fin 7) : V(completeUniformFin 7 3) := ⟨i, by simp⟩
  let C : (Fin 2 → ZMod 3) → (V(completeUniformFin 7 3) → ZMod 3) :=
    fun m v ↦ m 0 * fanoTernaryCol v.1 0 + m 1 * fanoTernaryCol v.1 1
  have hgood : IsGoodErasureEncoder (completeUniformFin 7 3) 2 C := by
    rw [isGoodErasureEncoder_iff_injective]
    intro f hf m₁ m₂ hm
    rw [mem_completeUniformFin_edgeSet, Set.ncard_eq_three] at hf
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hf
    have h1 := congrFun hm ⟨vOf a, by simp [vOf]⟩
    have h2 := congrFun hm ⟨vOf b, by simp [vOf]⟩
    have h3 := congrFun hm ⟨vOf c, by simp [vOf]⟩
    dsimp only [C, vOf] at h1 h2 h3
    rcases hdet a b c hab hac hbc with h_ab | h_ac | h_bc
    · exact eq_of_two_linear_det_ne h_ab h1 h2
    · exact eq_of_two_linear_det_ne h_ac h1 h3
    · exact eq_of_two_linear_det_ne h_bc h2 h3
  exact (erasureMinAlphabet_le_card_of_isGoodErasureEncoder hgood).trans_eq
    (by rw [ZMod.card 3]; rfl)

private lemma errorMinAlphabet_fanoHypergraph_lt_top :
    errorMinAlphabet fanoHypergraph 2 < ⊤ := by
  rw [errorMinAlphabet_eq_errorToErasure, erasureMinAlphabet_lt_top_iff]
  rintro f ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  have hcard : ∀ a b : Fin 7,
      2 ≤ (Finset.univ \ (({a, a + 1, a + 3} : Finset (Fin 7)) ∪ {b, b + 1, b + 3})).card := by
    decide
  have hcoe : ((((Finset.univ \ (({i, i + 1, i + 3} : Finset (Fin 7)) ∪
      {j, j + 1, j + 3}) : Finset (Fin 7))) : Set (Fin 7))) =
      V(fanoHypergraph) \ ({i, i + 1, i + 3} ∪ {j, j + 1, j + 3}) := by
    ext x; simp; tauto
  rw [← hcoe, Set.ncard_coe_finset]
  exact hcard i j

/-- Odd-parity counterexample on `fanoHypergraph` at `k = 2`: $p_2(G) < \infty$,
$\chi(\bar{G}) = 7$ ($\chi - k = 5$ is odd), $p_2(G) \ge 6$, and
$p_2(\kappa_{7, \lfloor (7 - 2)/2 \rfloor}) \le 3 < 6$. -/
theorem odd_parity_counterexample_prop4 :
    errorMinAlphabet fanoHypergraph 2 < ⊤ ∧
    6 ≤ errorMinAlphabet fanoHypergraph 2 ∧
    strongChromaticNumber (edgeComplement fanoHypergraph) = 7 ∧
    errorMinAlphabet (completeUniformFin 7 ((7 - 2) / 2)) 2 ≤ 3 ∧
    ¬ (errorMinAlphabet fanoHypergraph 2 ≤
        errorMinAlphabet (completeUniformFin 7 ((7 - 2) / 2)) 2) := by
  refine ⟨errorMinAlphabet_fanoHypergraph_lt_top, six_le_errorMinAlphabet_fanoHypergraph,
    strongChromaticNumber_edgeComplement_fanoHypergraph,
    errorMinAlphabet_completeUniformFin_seven_two_le_three, fun hle ↦ ?_⟩
  have h1 := six_le_errorMinAlphabet_fanoHypergraph
  have h2 := errorMinAlphabet_completeUniformFin_seven_two_le_three
  have h3 : (6 : ℕ∞) ≤ 3 := h1.trans (hle.trans h2)
  exact absurd (Nat.cast_le.mp h3) (by decide)

end ComplementColoringBound

section CycleSixGap

/-- The 6-cycle graph $C_6$ on `Fin 6` with edges `{i, i + 1}` (`i : Fin 6`). -/
@[expose] def cycleSixGraph : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin 6) | ∃ i : Fin 6, e = {i, i + 1}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp] theorem cycleSixGraph_vertexSet : V(cycleSixGraph) = Set.univ := rfl
@[simp, grind =] theorem mem_cycleSixGraph_edgeSet {e : Set (Fin 6)} :
    e ∈ E(cycleSixGraph) ↔ ∃ i : Fin 6, e = {i, i + 1} := Iff.rfl

/-- On the 6-cycle $C_6$, $p_2(C_6) = 2$ via alternating repetition $C(x,y) = (x,y,x,y,x,y)$. -/
theorem errorMinAlphabet_cycleSixGraph : errorMinAlphabet cycleSixGraph 2 = 2 := by
  refine le_antisymm ?_ (two_le_errorMinAlphabet cycleSixGraph 2)
  rw [errorMinAlphabet_eq_errorToErasure]
  let C : (Fin 2 → Fin 2) → (V(errorToErasure cycleSixGraph) → Fin 2) :=
    fun m v ↦ if Even v.1.val then m 0 else m 1
  have hex : ∀ i j : Fin 6, ∃ a b : Fin 6,
      a ∉ ({i, i + 1} : Set (Fin 6)) ∪ {j, j + 1} ∧ Even a.val ∧
      b ∉ ({i, i + 1} : Set (Fin 6)) ∪ {j, j + 1} ∧ ¬ Even b.val := by decide
  have hgood : IsGoodErasureEncoder (errorToErasure cycleSixGraph) 2 C := by
    rw [isGoodErasureEncoder_iff_injective]
    rintro f ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ m₁ m₂ hm
    obtain ⟨a, b, ha, ha_even, hb, hb_odd⟩ := hex i j
    have hma := congrFun hm ⟨⟨a, trivial⟩, trivial, ha⟩
    have hmb := congrFun hm ⟨⟨b, trivial⟩, trivial, hb⟩
    dsimp only [C] at hma hmb
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_even h,
      ite_eq_left_iff.mpr fun h ↦ absurd ha_even h] at hma
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_odd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hb_odd] at hmb
    ext r; fin_cases r
    · exact congrArg Fin.val hma
    · exact congrArg Fin.val hmb
  exact erasureMinAlphabet_le_natCast_iff.mpr ⟨2, le_rfl, le_rfl, C, hgood⟩

/-- $\chi(\overline{C_6}) = 6$. -/
theorem strongChromaticNumber_edgeComplement_cycleSixGraph :
    strongChromaticNumber (edgeComplement cycleSixGraph) = 6 := by
  have hfin_comp : Finite V(edgeComplement cycleSixGraph) := by
    rw [edgeComplement_vertexSet]; infer_instance
  refine le_antisymm ((strongChromaticNumber_le_iff _).mpr ⟨fun v ↦ v.1,
    isStrongColoring_of_injective Subtype.val_injective⟩) ?_
  obtain ⟨g, hg⟩ := exists_isStrongColoring_strongChromaticNumber (edgeComplement cycleSixGraph)
  have hex : ∀ x y : Fin 6, x ≠ y → ∃ i : Fin 6,
      x ∉ ({i, i + 1} : Set (Fin 6)) ∧ y ∉ ({i, i + 1} : Set (Fin 6)) := by decide
  have hinj : Function.Injective g := by
    intro u v huv; by_contra hne
    obtain ⟨i, hu, hv⟩ := hex u.1 v.1 (fun h ↦ hne (Subtype.ext h))
    exact hne (hg (Set.univ \ {i, i + 1}) ⟨{i, i + 1}, ⟨i, rfl⟩, rfl⟩
      ⟨trivial, hu⟩ ⟨trivial, hv⟩ huv)
  let _ := Fintype.ofFinite V(edgeComplement cycleSixGraph)
  have hcard := Fintype.card_le_of_injective g hinj
  have hcard_v : Fintype.card V(edgeComplement cycleSixGraph) = 6 := by
    rw [← Nat.card_eq_fintype_card, edgeComplement_vertexSet]; simp
  rw [hcard_v, Fintype.card_fin] at hcard
  exact hcard

/-- $p_2(\kappa_{6, 2}) \ge 5$ (since $q_2(\kappa_{6, 2}) = p_2(\kappa_{6, 2})$ and no $(6, 2)$ MDS
code exists over an alphabet of size $\le 4$). -/
theorem five_le_errorMinAlphabet_completeUniformFin_six_two :
    5 ≤ errorMinAlphabet (completeUniformFin 6 2) 2 := by
  change ((5 : ℕ) : ℕ∞) ≤ errorMinAlphabet (completeUniformFin 6 2) 2
  rw [errorMinAlphabet_completeUniformFin (by decide),
    erasureMinAlphabet_def, le_sInf_image_natCast_iff]
  rintro q ⟨hq2, C, hC⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨S, hS⟩ := (exists_isGoodErasureEncoder_completeUniform_iff_isNonlinearMDS
    (V := Fin 6) (F := Fin q) (k := 2) (by decide)).mp ⟨C, hC⟩
  have hlen := (CodingTheory.nonlinearMDSConjectureAt_def q 2).mp
    (CodingTheory.nonlinearMDSConjectureAt_two hq2) 6 ⟨S, hS⟩
  rw [CodingTheory.mdsConjectureMaxLength_def] at hlen
  split_ifs at hlen <;> omega

/-- Exact evaluation $p_2(\kappa_{6,2}) = 5$ in the 6-cycle gap example. -/
theorem errorMinAlphabet_completeUniformFin_six_two :
    errorMinAlphabet (completeUniformFin 6 2) 2 = 5 := by
  refine le_antisymm ?_ five_le_errorMinAlphabet_completeUniformFin_six_two
  rw [errorMinAlphabet_completeUniformFin (by decide), show (6 - 2 * 2 : ℕ) = 2 from rfl]
  have hle := (erasureMinAlphabet_le_linearErasureMinAlphabet (completeUniformFin 6 2) 2).trans
    (linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow 6 2)
  simpa using hle

end CycleSixGap

section ErrorLiftTheorem

/-- The lifted error hypergraph $G^{\mathrm{err}}$ on `Fin n ⊕ Fin (n - k)` built from an erasure
hypergraph $G_0$ on `Fin n`. -/
@[expose] def errorLiftHypergraph (n k : ℕ) (G₀ : Hypergraph (Fin n)) :
    Hypergraph (Fin n ⊕ Fin (n - k)) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin n ⊕ Fin (n - k)) |
    e = Set.range Sum.inr ∨ ∃ e₀ ∈ E(G₀), e = Sum.inl '' (Set.univ \ e₀)}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

theorem errorLiftHypergraph_def (n k : ℕ) (G₀ : Hypergraph (Fin n)) :
    errorLiftHypergraph n k G₀ =
      { vertexSet := Set.univ
        edgeSet := {e : Set (Fin n ⊕ Fin (n - k)) |
          e = Set.range Sum.inr ∨ ∃ e₀ ∈ E(G₀), e = Sum.inl '' (Set.univ \ e₀)}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl
theorem errorLiftHypergraph_vertexSet (n k : ℕ) (G₀ : Hypergraph (Fin n)) :
    V(errorLiftHypergraph n k G₀) = Set.univ := rfl
@[simp, grind =] theorem mem_errorLiftHypergraph_edgeSet {n k : ℕ} {G₀ : Hypergraph (Fin n)}
    {e : Set (Fin n ⊕ Fin (n - k))} :
    e ∈ E(errorLiftHypergraph n k G₀) ↔
      e = Set.range Sum.inr ∨ ∃ e₀ ∈ E(G₀), e = Sum.inl '' (Set.univ \ e₀) := Iff.rfl

private lemma inl_image_mem_errorToErasure_errorLift {n k : ℕ} {G₀ : Hypergraph (Fin n)}
    {e₀ : Set (Fin n)} (he₀ : e₀ ∈ E(G₀)) :
    Sum.inl '' e₀ ∈ E(errorToErasure (errorLiftHypergraph n k G₀)) := by
  refine ⟨Set.range Sum.inr, Or.inl rfl, Sum.inl '' (Set.univ \ e₀), Or.inr ⟨e₀, he₀, rfl⟩, ?_⟩
  ext x; rcases x with i | j <;> simp [errorLiftHypergraph]

private lemma errorToErasure_errorLift_cases {n k : ℕ} {G₀ : Hypergraph (Fin n)}
    {f : Set (Fin n ⊕ Fin (n - k))} (hf : f ∈ E(errorToErasure (errorLiftHypergraph n k G₀))) :
    f = Set.range Sum.inl ∨ (∃ e₀ ∈ E(G₀), f = Sum.inl '' e₀) ∨ Set.range Sum.inr ⊆ f := by
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := mem_errorToErasure_edgeSet.mp hf
  rcases he₁ with rfl | ⟨a, ha, rfl⟩ <;> rcases he₂ with rfl | ⟨b, hb, rfl⟩
  · left; ext x; rcases x with i | j <;> simp [errorLiftHypergraph]
  · right; left; refine ⟨b, hb, ?_⟩
    ext x; rcases x with i | j <;> simp [errorLiftHypergraph]
  · right; left; refine ⟨a, ha, ?_⟩
    ext x; rcases x with i | j <;> simp [errorLiftHypergraph]
  · right; right; rintro _ ⟨j, rfl⟩
    simp [errorLiftHypergraph]

private noncomputable def liftEncoder {n k : ℕ} {G₀ : Hypergraph (Fin n)} {F : Type*} (a₀ : F)
    (C₀ : (Fin k → F) → (V(G₀) → F)) (m : Fin k → F)
    (x : V(errorLiftHypergraph n k G₀)) : F :=
  Sum.elim
    (fun i : Fin n ↦ @dite _ (i ∈ V(G₀)) (Classical.propDecidable _) (fun hi ↦ C₀ m ⟨i, hi⟩)
      (fun _ ↦ a₀))
    (fun j : Fin (n - k) ↦ if hj : j.1 < k then m ⟨j.1, hj⟩ else a₀)
    x.1

private lemma isGoodErasureEncoder_errorLift_iff {n k : ℕ} (hkn : k + k ≤ n)
    {G₀ : Hypergraph (Fin n)} (hne : E(G₀).Nonempty) {F : Type*} [Nonempty F] (a₀ : F)
    (C₀ : (Fin k → F) → (V(G₀) → F)) :
    IsGoodErasureEncoder G₀ k C₀ ↔
      IsGoodErasureEncoder (errorToErasure (errorLiftHypergraph n k G₀)) k
        (liftEncoder a₀ C₀) := by
  classical
  rw [isGoodErasureEncoder_iff_injective G₀ k C₀,
    isGoodErasureEncoder_iff_injective (errorToErasure (errorLiftHypergraph n k G₀)) k
      (liftEncoder a₀ C₀)]
  refine ⟨fun hC₀ f hf m₁ m₂ hm ↦ ?_, fun hC e₀ he₀ m₁ m₂ hm ↦ ?_⟩
  · rcases errorToErasure_errorLift_cases hf with rfl | ⟨e₀, he₀, rfl⟩ | hsub
    · obtain ⟨e₀, he₀⟩ := hne
      refine hC₀ e₀ he₀ (funext fun v ↦ ?_)
      have hcongr := congrFun hm ⟨⟨Sum.inl v.1, trivial⟩, ⟨v.1, rfl⟩⟩
      dsimp only [liftEncoder, Sum.elim_inl] at hcongr
      split_ifs at hcongr with h_ok
      · exact hcongr
      · exact absurd (G₀.mem_vertexSet_of_mem_edgeSet he₀ v.2) h_ok
    · refine hC₀ e₀ he₀ (funext fun v ↦ ?_)
      have hcongr := congrFun hm ⟨⟨Sum.inl v.1, trivial⟩, ⟨v.1, v.2, rfl⟩⟩
      dsimp only [liftEncoder, Sum.elim_inl] at hcongr
      split_ifs at hcongr with h_ok
      · exact hcongr
      · exact absurd (G₀.mem_vertexSet_of_mem_edgeSet he₀ v.2) h_ok
    · ext r
      let j : Fin (n - k) := ⟨r.1, by omega⟩
      have hcongr := congrFun hm ⟨⟨Sum.inr j, trivial⟩, hsub ⟨j, rfl⟩⟩
      dsimp only [liftEncoder, Sum.elim_inr] at hcongr
      split_ifs at hcongr with h_ok
      · exact hcongr
      · exact absurd r.2 h_ok
  · refine hC (Sum.inl '' e₀) (inl_image_mem_errorToErasure_errorLift he₀) (funext fun x ↦ ?_)
    obtain ⟨i, hi, hix⟩ := x.2
    have hiV : i ∈ V(G₀) := G₀.mem_vertexSet_of_mem_edgeSet he₀ hi
    have hcongr := congrFun hm ⟨⟨i, hiV⟩, hi⟩
    have hval : x.1 = ⟨Sum.inl i, trivial⟩ := Subtype.ext hix.symm
    have h1 : liftEncoder a₀ C₀ m₁ x.1 = C₀ m₁ ⟨i, hiV⟩ := by
      rw [hval]; dsimp only [liftEncoder, Sum.elim_inl]; split_ifs; rfl
    have h2 : liftEncoder a₀ C₀ m₂ x.1 = C₀ m₂ ⟨i, hiV⟩ := by
      rw [hval]; dsimp only [liftEncoder, Sum.elim_inl]; split_ifs; rfl
    exact h1.trans (hcongr.trans h2.symm)

/-- Error-to-erasure alphabet-size lifting: for `k + k ≤ n` and any hypergraph
$G_0^{\mathrm{era}}$ on `Fin n` with $q_k(G_0^{\mathrm{era}}) < \infty$, there exists an error
hypergraph $G_{\mathrm{err}}$ on `Fin n ⊕ Fin (n - k)` satisfying `V(G_err) = Set.univ` and
`V(G_err).ncard = 2 * n - k` ($N = 2n - k$ vertices),
$p_k(G_{\mathrm{err}}) = q_k(G_0^{\mathrm{era}})$,
$p_{k,\mathrm{lin}}(G_{\mathrm{err}}) = q_{k,\mathrm{lin}}(G_0^{\mathrm{era}})$, and
`∀ e ∈ E(G_err), e.ncard ≤ n - k`. -/
theorem exists_errorHypergraph_eq_erasureMinAlphabet {n k : ℕ} (hkn : k + k ≤ n)
    (G₀ : Hypergraph (Fin n)) (hq : erasureMinAlphabet G₀ k < ⊤) :
    ∃ G_err : Hypergraph (Fin n ⊕ Fin (n - k)),
      V(G_err) = Set.univ ∧
      V(G_err).ncard = 2 * n - k ∧
      errorMinAlphabet G_err k = erasureMinAlphabet G₀ k ∧
      linearErrorMinAlphabet G_err k = linearErasureMinAlphabet G₀ k ∧
      ∀ e ∈ E(G_err), e.ncard ≤ n - k := by
  rcases E(G₀).eq_empty_or_nonempty with hemp | hne
  · let G_empty : Hypergraph (Fin n ⊕ Fin (n - k)) :=
      { vertexSet := Set.univ, edgeSet := ∅,
        subset_vertexSet_of_mem_edgeSet' := fun _ h ↦ False.elim h }
    have hV : V(G_empty) = Set.univ := rfl
    refine ⟨G_empty, rfl,
      by rw [hV, Set.ncard_univ, Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega,
      ?_, ?_, fun _ h ↦ False.elim h⟩
    · rw [errorMinAlphabet_eq_errorToErasure,
        erasureMinAlphabet_errorToErasure_eq_two_of_empty (G := G_empty) rfl]
      refine (le_antisymm ?_ (two_le_erasureMinAlphabet _ k)).symm
      exact erasureMinAlphabet_le_natCast_iff.mpr ⟨2, le_rfl, le_rfl, fun _ _ ↦ 0,
        (isGoodErasureEncoder_iff_injective _ k _).mpr fun e he ↦ by rw [hemp] at he; cases he⟩
    · rw [linearErrorMinAlphabet_eq_errorToErasure]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hub₁ : linearErasureMinAlphabet (errorToErasure G_empty) k ≤ 2 := by
        refine (linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder (F := ZMod 2)
          (C := 0) ((isGoodErasureEncoder_iff_injective _ k _).mpr ?_)).trans_eq
          (by rw [ZMod.card 2]; rfl)
        rintro f ⟨_, h, _⟩; exact False.elim h
      have hub₂ : linearErasureMinAlphabet G₀ k ≤ 2 := by
        refine (linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder (F := ZMod 2)
          (C := 0) ((isGoodErasureEncoder_iff_injective _ k _).mpr ?_)).trans_eq
          (by rw [ZMod.card 2]; rfl)
        intro e he; rw [hemp] at he; exact False.elim he
      exact (le_antisymm hub₁
        ((two_le_erasureMinAlphabet _ k).trans
          (erasureMinAlphabet_le_linearErasureMinAlphabet _ k))).trans
        (le_antisymm hub₂
          ((two_le_erasureMinAlphabet _ k).trans
            (erasureMinAlphabet_le_linearErasureMinAlphabet _ k))).symm
  · refine ⟨errorLiftHypergraph n k G₀, rfl,
      by
        rw [errorLiftHypergraph_vertexSet, Set.ncard_univ, Nat.card_sum, Nat.card_fin, Nat.card_fin]
        omega,
      ?_, ?_, ?_⟩
    · rw [errorMinAlphabet_eq_errorToErasure]
      refine le_antisymm ?_ ?_
      · rw [erasureMinAlphabet_def G₀, le_sInf_iff]
        rintro _ ⟨q, ⟨hq2, C₀, hC₀⟩, rfl⟩
        have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
        exact erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq2, _,
          (isGoodErasureEncoder_errorLift_iff hkn hne (⟨0, by omega⟩ : Fin q) C₀).mp hC₀⟩
      · rw [erasureMinAlphabet_def (errorToErasure (errorLiftHypergraph n k G₀)), le_sInf_iff]
        rintro _ ⟨q, ⟨hq2, C, hC⟩, rfl⟩
        have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
        let C₀ : (Fin k → Fin q) → (V(G₀) → Fin q) := fun m v ↦ C m ⟨Sum.inl v.1, trivial⟩
        have hC₀ : IsGoodErasureEncoder G₀ k C₀ := by
          rw [isGoodErasureEncoder_iff_injective] at hC ⊢
          intro e₀ he₀ m₁ m₂ hm
          refine hC (Sum.inl '' e₀) (inl_image_mem_errorToErasure_errorLift he₀) (funext fun x ↦ ?_)
          obtain ⟨i, hi, hix⟩ := x.2
          have hiV : i ∈ V(G₀) := G₀.mem_vertexSet_of_mem_edgeSet he₀ hi
          have hcongr := congrFun hm ⟨⟨i, hiV⟩, hi⟩
          have hval : x.1 = ⟨Sum.inl i, trivial⟩ := Subtype.ext hix.symm
          have h1 : C m₁ x.1 = C₀ m₁ ⟨i, hiV⟩ := by rw [hval]
          have h2 : C m₂ x.1 = C₀ m₂ ⟨i, hiV⟩ := by rw [hval]
          exact h1.trans (hcongr.trans h2.symm)
        exact erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq2, C₀, hC₀⟩
    · rw [linearErrorMinAlphabet_eq_errorToErasure]
      refine le_antisymm ?_ ?_
      · rw [linearErasureMinAlphabet_def G₀, le_sInf_iff]
        rintro _ ⟨_, ⟨F, hF, hFin, rfl, C₀, hC₀⟩, rfl⟩
        have : Nonempty F := hF.toNontrivial.to_nonempty
        let C : (Fin k → F) →ₗ[F] (V(errorLiftHypergraph n k G₀) → F) :=
          { toFun := liftEncoder (0 : F) C₀
            map_add' := fun m₁ m₂ ↦ by
              ext x; rcases x with ⟨i | j, _⟩ <;> simp [liftEncoder] <;> split_ifs <;> simp
            map_smul' := fun a m ↦ by
              ext x; rcases x with ⟨i | j, _⟩ <;> simp [liftEncoder] }
        exact @linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder _
          (errorToErasure (errorLiftHypergraph n k G₀)) F hF hFin k C
          ((isGoodErasureEncoder_errorLift_iff hkn hne (0 : F) C₀).mp hC₀)
      · rw [linearErasureMinAlphabet_def (errorToErasure (errorLiftHypergraph n k G₀)), le_sInf_iff]
        rintro _ ⟨_, ⟨F, hF, hFin, rfl, C, hC⟩, rfl⟩
        have : Nonempty F := hF.toNontrivial.to_nonempty
        let C₀ : (Fin k → F) →ₗ[F] (V(G₀) → F) :=
          (LinearMap.funLeft F F (fun v : V(G₀) ↦ (⟨Sum.inl v.1, trivial⟩ :
            V(errorLiftHypergraph n k G₀)))).comp C
        have hC₀ : IsGoodErasureEncoder G₀ k C₀ := by
          rw [isGoodErasureEncoder_iff_injective] at hC ⊢
          intro e₀ he₀ m₁ m₂ hm
          refine hC (Sum.inl '' e₀) (inl_image_mem_errorToErasure_errorLift he₀) (funext fun x ↦ ?_)
          obtain ⟨i, hi, hix⟩ := x.2
          have hiV : i ∈ V(G₀) := G₀.mem_vertexSet_of_mem_edgeSet he₀ hi
          have hcongr := congrFun hm ⟨⟨i, hiV⟩, hi⟩
          have hval : x.1 = ⟨Sum.inl i, trivial⟩ := Subtype.ext hix.symm
          have h1 : C m₁ x.1 = C₀ m₁ ⟨i, hiV⟩ := by rw [hval]; rfl
          have h2 : C m₂ x.1 = C₀ m₂ ⟨i, hiV⟩ := by rw [hval]; rfl
          exact h1.trans (hcongr.trans h2.symm)
        exact @linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder _ G₀ F hF hFin k C₀ hC₀
    · rintro e (rfl | ⟨e₀, he₀, rfl⟩)
      · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
      · have hk_le : k ≤ e₀.ncard := erasureMinAlphabet_lt_top_iff.mp hq e₀ he₀
        rw [Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_sdiff (Set.subset_univ e₀) (Set.toFinite _), Set.ncard_univ, Nat.card_fin]
        omega

end ErrorLiftTheorem

section CorollaryOne

variable {V : Type*}

/-- Upper-bound chain relating error and erasure alphabet sizes:
$p_k(G) \le q_k(G^{\mathrm{era}}) \le q_k(\kappa_{\chi_k(G^{\mathrm{era}}),k}) \le
[\chi_k(G^{\mathrm{era}}) - 1]_{\mathrm{pp}}$. -/
theorem corollaryOne_valid_chain {G : Hypergraph V} [Finite V(G)] {k : ℕ}
    (hp : errorMinAlphabet G k < ⊤) :
    errorMinAlphabet G k ≤ erasureMinAlphabet (errorToErasure G) k ∧
      erasureMinAlphabet (errorToErasure G) k ≤
        erasureMinAlphabet (completeUniformFin (kChromaticNumber (errorToErasure G) k).toNat k) k ∧
      erasureMinAlphabet (completeUniformFin (kChromaticNumber (errorToErasure G) k).toNat k) k ≤
        enextPrimePowSubOne (kChromaticNumber (errorToErasure G) k) := by
  have hfin_era : Finite V(errorToErasure G) := by
    rw [errorToErasure_vertexSet]; infer_instance
  have hq : erasureMinAlphabet (errorToErasure G) k < ⊤ := by
    rwa [← errorMinAlphabet_eq_errorToErasure]
  have hχ_lt := kChromaticNumber_lt_top_of_erasureMinAlphabet_lt_top hq
  have hχ_eq : ((kChromaticNumber (errorToErasure G) k).toNat : ℕ∞) =
      kChromaticNumber (errorToErasure G) k :=
    ENat.natCast_toNat_eq_self.mpr hχ_lt.ne
  refine ⟨(errorMinAlphabet_eq_errorToErasure G k).le,
    erasureMinAlphabet_le_completeUniformFin hq, ?_⟩
  rw [← hχ_eq, enextPrimePowSubOne_natCast]
  exact (erasureMinAlphabet_le_linearErasureMinAlphabet _ k).trans
    (linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow _ k)

private lemma erasureMinAlphabet_completeUniformFin_mono {m n k : ℕ} (hmn : m ≤ n) :
    erasureMinAlphabet (completeUniformFin m k) k ≤
      erasureMinAlphabet (completeUniformFin n k) k := by
  rw [erasureMinAlphabet_def (completeUniformFin n k), le_sInf_iff]
  rintro _ ⟨q, ⟨hq2, C, hC⟩, rfl⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let C' : (Fin k → Fin q) → (V(completeUniformFin m k) → Fin q) :=
    fun msg v ↦ C msg ⟨Fin.castLE hmn v.1, by simp⟩
  have hC' : IsGoodErasureEncoder (completeUniformFin m k) k C' := by
    rw [isGoodErasureEncoder_iff_injective] at hC ⊢
    intro e he msg₁ msg₂ hm
    rw [mem_completeUniformFin_edgeSet] at he
    have he_img : Fin.castLE hmn '' e ∈ E(completeUniformFin n k) := by
      rw [mem_completeUniformFin_edgeSet,
        Set.ncard_image_of_injective _ (Fin.castLE_injective hmn), he]
    refine hC (Fin.castLE hmn '' e) he_img (funext fun u ↦ ?_)
    obtain ⟨v, hv, huv⟩ := u.2
    have hu_eq : u.1 = ⟨Fin.castLE hmn v, by simp⟩ := Subtype.ext huv.symm
    have hcongr := congrFun hm ⟨⟨v, by simp⟩, hv⟩
    dsimp only [C'] at hcongr
    dsimp only
    rw [hu_eq]
    exact hcongr
  exact erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq2, C', hC'⟩

private lemma le_toNat_kChromaticNumber_errorToErasure {G : Hypergraph V} [Finite V(G)] {k : ℕ}
    (hp : errorMinAlphabet G k < ⊤) {e₀ : Set V} (he₀ : e₀ ∈ E(G)) :
    k ≤ (kChromaticNumber (errorToErasure G) k).toNat := by
  have hfin_era : Finite V(errorToErasure G) := by
    rw [errorToErasure_vertexSet]; infer_instance
  have hq : erasureMinAlphabet (errorToErasure G) k < ⊤ := by
    rwa [← errorMinAlphabet_eq_errorToErasure]
  have hχ_lt := kChromaticNumber_lt_top_of_erasureMinAlphabet_lt_top hq
  obtain ⟨g, hg⟩ := kChromaticNumber_le_natCast_iff.mp
    (ENat.natCast_toNat_eq_self.mpr hχ_lt.ne).symm.le
  have hf : V(G) \ e₀ ∈ E(errorToErasure G) := ⟨e₀, he₀, e₀, he₀, by rw [Set.union_self]⟩
  have hle : (g '' {v : V(errorToErasure G) | (v : V) ∈ V(G) \ e₀}).ncard ≤
      (kChromaticNumber (errorToErasure G) k).toNat := by
    calc (g '' {v : V(errorToErasure G) | (v : V) ∈ V(G) \ e₀}).ncard
        ≤ (Set.univ : Set (Fin (kChromaticNumber (errorToErasure G) k).toNat)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = (kChromaticNumber (errorToErasure G) k).toNat := by rw [Set.ncard_univ, Nat.card_fin]
  exact (hg (V(G) \ e₀) hf).2.trans hle

/-- Ceiling complement-coloring bound using the $k$-chromatic number:
$p_k(G) \le p_k(\kappa_{2t + k, t})$ where $\chi = \chi_k(G^{\mathrm{era}})$ and
$t = \lceil(\chi - k)/2\rceil = (\chi - k + 1)/2$. -/
theorem corollaryOne_ceil_repair {G : Hypergraph V} [Finite V(G)] {k : ℕ}
    (hp : errorMinAlphabet G k < ⊤) :
    errorMinAlphabet G k ≤
      errorMinAlphabet
        (completeUniformFin
          (2 * (((kChromaticNumber (errorToErasure G) k).toNat - k + 1) / 2) + k)
          (((kChromaticNumber (errorToErasure G) k).toNat - k + 1) / 2)) k := by
  set χ := (kChromaticNumber (errorToErasure G) k).toNat
  set t := (χ - k + 1) / 2
  rcases Nat.eq_zero_or_pos k with rfl | _
  · rw [errorMinAlphabet_zero]
    exact two_le_errorMinAlphabet _ 0
  · rcases E(G).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · rw [errorMinAlphabet_eq_errorToErasure,
      erasureMinAlphabet_errorToErasure_eq_two_of_empty hemp]
      exact two_le_errorMinAlphabet _ k
    · have hk_le_χ : k ≤ χ := le_toNat_kChromaticNumber_errorToErasure hp he₀
      have hχ_le : χ ≤ 2 * t + k := by omega
      have hsub : 2 * t + k - 2 * t = k := by omega
      rw [errorMinAlphabet_completeUniformFin le_rfl, hsub]
      obtain ⟨h1, h2, _⟩ := corollaryOne_valid_chain hp
      exact h1.trans (h2.trans (erasureMinAlphabet_completeUniformFin_mono hχ_le))

/-- Finiteness of the ceiling-repaired upper bound in `corollaryOne_ceil_repair`:
$p_k(\kappa_{2t + k, t}) < \infty$ where $\chi = \chi_k(G^{\mathrm{era}})$ and
$t = \lceil(\chi - k)/2\rceil = (\chi - k + 1)/2$. -/
theorem corollaryOne_ceil_repair_lt_top (G : Hypergraph V) (k : ℕ) :
    errorMinAlphabet
      (completeUniformFin
        (2 * (((kChromaticNumber (errorToErasure G) k).toNat - k + 1) / 2) + k)
        (((kChromaticNumber (errorToErasure G) k).toNat - k + 1) / 2)) k < ⊤ := by
  set t := ((kChromaticNumber (errorToErasure G) k).toNat - k + 1) / 2
  have hsub : 2 * t + k - 2 * t = k := by omega
  rw [errorMinAlphabet_completeUniformFin le_rfl, hsub]
  exact (erasureMinAlphabet_le_linearErasureMinAlphabet _ k).trans_lt
    ((linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow _ k).trans_lt
      (ENat.natCast_lt_top _))

/-- Exact $\chi$-vertex complement-coloring bound using the $k$-chromatic number when
`Even (χ - k)`: $p_k(G) \le p_k(\kappa_{\chi, (\chi - k)/2})$ where
$\chi = \chi_k(G^{\mathrm{era}})$. -/
theorem corollaryOne_of_even {G : Hypergraph V} [Finite V(G)] {k : ℕ}
    (hp : errorMinAlphabet G k < ⊤)
    (hparity : Even ((kChromaticNumber (errorToErasure G) k).toNat - k)) :
    errorMinAlphabet G k ≤
      errorMinAlphabet
        (completeUniformFin (kChromaticNumber (errorToErasure G) k).toNat
          (((kChromaticNumber (errorToErasure G) k).toNat - k) / 2)) k := by
  set χ := (kChromaticNumber (errorToErasure G) k).toNat
  rcases Nat.eq_zero_or_pos k with rfl | _
  · rw [errorMinAlphabet_zero]
    exact two_le_errorMinAlphabet _ 0
  · rcases E(G).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · rw [errorMinAlphabet_eq_errorToErasure,
      erasureMinAlphabet_errorToErasure_eq_two_of_empty hemp]
      exact two_le_errorMinAlphabet _ k
    · have hk_le_χ : k ≤ χ := le_toNat_kChromaticNumber_errorToErasure hp he₀
      obtain ⟨r, hr⟩ := hparity
      have ht_eq : (χ - k + 1) / 2 = (χ - k) / 2 := by omega
      have hN_eq : 2 * ((χ - k) / 2) + k = χ := by omega
      have hle := corollaryOne_ceil_repair hp
      change errorMinAlphabet G k ≤
        errorMinAlphabet (completeUniformFin (2 * ((χ - k + 1) / 2) + k) ((χ - k + 1) / 2)) k at hle
      rwa [ht_eq, hN_eq] at hle

private lemma erasureMinAlphabet_completeUniformFin_five_two :
    erasureMinAlphabet (completeUniformFin 5 2) 2 = 4 := by
  refine le_antisymm ?_ ?_
  · calc erasureMinAlphabet (completeUniformFin 5 2) 2
        ≤ linearErasureMinAlphabet (completeUniformFin 5 2) 2 :=
          erasureMinAlphabet_le_linearErasureMinAlphabet _ 2
      _ ≤ nextPrimePow ((5 : ℤ) - 1) :=
          linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow 5 2
      _ = 4 := by norm_num
  · change ((4 : ℕ) : ℕ∞) ≤ erasureMinAlphabet (completeUniformFin 5 2) 2
    rw [erasureMinAlphabet_def, le_sInf_image_natCast_iff]
    rintro q ⟨hq2, C, hC⟩
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    obtain ⟨S, hS⟩ := (exists_isGoodErasureEncoder_completeUniform_iff_isNonlinearMDS
      (V := Fin 5) (F := Fin q) (k := 2) (by decide)).mp ⟨C, hC⟩
    have hlen := (CodingTheory.nonlinearMDSConjectureAt_def q 2).mp
      (CodingTheory.nonlinearMDSConjectureAt_two hq2) 5 ⟨S, hS⟩
    rw [CodingTheory.mdsConjectureMaxLength_def] at hlen
    split_ifs at hlen <;> omega

private def binaryFiveThreeCol : Fin 5 → Fin 2 → ZMod 2 :=
  ![![1, 0], ![1, 1], ![1, 1], ![0, 1], ![0, 1]]

private lemma errorMinAlphabet_completeUniformFin_five_one :
    errorMinAlphabet (completeUniformFin 5 ((5 - 2) / 2)) 2 = 2 := by
  change errorMinAlphabet (completeUniformFin 5 1) 2 = 2
  rw [errorMinAlphabet_completeUniformFin (by decide)]
  refine le_antisymm ?_ (two_le_erasureMinAlphabet _ 2)
  have hdet : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      binaryFiveThreeCol a 0 * binaryFiveThreeCol b 1 -
        binaryFiveThreeCol a 1 * binaryFiveThreeCol b 0 ≠ 0 ∨
      binaryFiveThreeCol a 0 * binaryFiveThreeCol c 1 -
        binaryFiveThreeCol a 1 * binaryFiveThreeCol c 0 ≠ 0 ∨
      binaryFiveThreeCol b 0 * binaryFiveThreeCol c 1 -
        binaryFiveThreeCol b 1 * binaryFiveThreeCol c 0 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let vOf (i : Fin 5) : V(completeUniformFin 5 3) := ⟨i, by simp⟩
  let C : (Fin 2 → ZMod 2) → (V(completeUniformFin 5 3) → ZMod 2) :=
    fun m v ↦ m 0 * binaryFiveThreeCol v.1 0 + m 1 * binaryFiveThreeCol v.1 1
  have hgood : IsGoodErasureEncoder (completeUniformFin 5 3) 2 C := by
    rw [isGoodErasureEncoder_iff_injective]
    intro f hf m₁ m₂ hm
    rw [mem_completeUniformFin_edgeSet, Set.ncard_eq_three] at hf
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hf
    have h1 := congrFun hm ⟨vOf a, by simp [vOf]⟩
    have h2 := congrFun hm ⟨vOf b, by simp [vOf]⟩
    have h3 := congrFun hm ⟨vOf c, by simp [vOf]⟩
    dsimp only [C, vOf] at h1 h2 h3
    rcases hdet a b c hab hac hbc with h_ab | h_ac | h_bc
    · exact eq_of_two_linear_det_ne h_ab h1 h2
    · exact eq_of_two_linear_det_ne h_ac h1 h3
    · exact eq_of_two_linear_det_ne h_bc h2 h3
  exact (erasureMinAlphabet_le_card_of_isGoodErasureEncoder hgood).trans_eq
    (by rw [ZMod.card 2]; rfl)

/-- Odd-parity counterexample to the floor complement-coloring bound via `k`-chromatic number:
lifting `completeUniformFin 5 2` at `k = 2` produces `G_err` on `Fin 5 ⊕ Fin (5 - 2)` (8 vertices)
with `errorMinAlphabet G_err 2 = 4` and `kChromaticNumber (errorToErasure G_err) 2 = 5`, while
`errorMinAlphabet (completeUniformFin 5 ((5 - 2) / 2)) 2 = 2 < 4`. -/
theorem corollaryOne_second_ineq_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G_err : Hypergraph V),
      errorMinAlphabet G_err 2 = 4 ∧
      kChromaticNumber (errorToErasure G_err) 2 = 5 ∧
      errorMinAlphabet (completeUniformFin 5 ((5 - 2) / 2)) 2 = 2 ∧
      ¬ (errorMinAlphabet G_err 2 ≤ errorMinAlphabet (completeUniformFin 5 ((5 - 2) / 2)) 2) := by
  let G₀ := completeUniformFin 5 2
  have hne : E(G₀).Nonempty := by
    obtain ⟨e, -, he⟩ := Set.exists_subset_card_eq
      (show 2 ≤ (Set.univ : Set (Fin 5)).ncard by rw [Set.ncard_univ, Nat.card_fin]; decide)
    exact ⟨e, mem_completeUniformFin_edgeSet.mpr he⟩
  let G_err := errorLiftHypergraph 5 2 G₀
  have hp_val : errorMinAlphabet G_err 2 = 4 := by
    rw [errorMinAlphabet_eq_errorToErasure, ← erasureMinAlphabet_completeUniformFin_five_two]
    refine le_antisymm ?_ ?_
    · rw [erasureMinAlphabet_def G₀, le_sInf_iff]
      rintro _ ⟨q, ⟨hq2, C₀, hC₀⟩, rfl⟩
      have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
      exact erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq2, _,
        (isGoodErasureEncoder_errorLift_iff (n := 5) (k := 2) (by decide) hne
          (⟨0, by omega⟩ : Fin q) C₀).mp hC₀⟩
    · rw [erasureMinAlphabet_def (errorToErasure G_err), le_sInf_iff]
      rintro _ ⟨q, ⟨hq2, C, hC⟩, rfl⟩
      have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
      let C₀ : (Fin 2 → Fin q) → (V(G₀) → Fin q) := fun m v ↦ C m ⟨Sum.inl v.1, trivial⟩
      have hC₀ : IsGoodErasureEncoder G₀ 2 C₀ := by
        rw [isGoodErasureEncoder_iff_injective] at hC ⊢
        intro e₀ he₀ m₁ m₂ hm
        refine hC (Sum.inl '' e₀) (inl_image_mem_errorToErasure_errorLift he₀) (funext fun x ↦ ?_)
        obtain ⟨i, hi, hix⟩ := x.2
        have hiV : i ∈ V(G₀) := G₀.mem_vertexSet_of_mem_edgeSet he₀ hi
        have hcongr := congrFun hm ⟨⟨i, hiV⟩, hi⟩
        have hval : x.1 = ⟨Sum.inl i, trivial⟩ := Subtype.ext hix.symm
        have h1 : C m₁ x.1 = C₀ m₁ ⟨i, hiV⟩ := by rw [hval]
        have h2 : C m₂ x.1 = C₀ m₂ ⟨i, hiV⟩ := by rw [hval]
        exact h1.trans (hcongr.trans h2.symm)
      exact erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq2, C₀, hC₀⟩
  have hχ_val : kChromaticNumber (errorToErasure G_err) 2 = 5 := by
    refine le_antisymm ?_ ?_
    · refine kChromaticNumber_le_natCast_iff.mpr ⟨fun x ↦ match x.1 with
        | Sum.inl i => i
        | Sum.inr j => Fin.castLE (by decide) j, fun f hf ↦ ⟨Set.toFinite _, ?_⟩⟩
      rcases errorToErasure_errorLift_cases hf with rfl | ⟨e₀, he₀, rfl⟩ | hsub
      · have hsub_s : (Set.univ : Set (Fin 5)) ⊆
            (fun x : V(errorToErasure G_err) ↦ match x.1 with
              | Sum.inl i => i
              | Sum.inr j => Fin.castLE (by decide) j) ''
            {x : V(errorToErasure G_err) | (x : Fin 5 ⊕ Fin (5 - 2)) ∈
              Set.range Sum.inl} := by
          rintro i -; exact ⟨⟨Sum.inl i, trivial⟩, ⟨i, rfl⟩, rfl⟩
        exact (by rw [Set.ncard_univ, Nat.card_fin]; decide :
          (2 : ℕ) ≤ (Set.univ : Set (Fin 5)).ncard).trans
          (Set.ncard_le_ncard hsub_s (Set.toFinite _))
      · have hinj : Set.InjOn
            (fun x : V(errorToErasure G_err) ↦ match x.1 with
              | Sum.inl i => i
              | Sum.inr j => Fin.castLE (by decide) j)
            {x : V(errorToErasure G_err) | (x : Fin 5 ⊕ Fin (5 - 2)) ∈
              Sum.inl '' e₀} := by
          rintro ⟨_ | _, _⟩ hx₁ ⟨_ | _, _⟩ hx₂ h12
          · dsimp only at h12; subst h12; rfl
          · rcases hx₂ with ⟨_, _, h⟩; cases h
          · rcases hx₁ with ⟨_, _, h⟩; cases h
          · rcases hx₁ with ⟨_, _, h⟩; cases h
        rw [hinj.ncard_image]
        have himg_eq : Subtype.val ''
            {x : V(errorToErasure G_err) | (x : Fin 5 ⊕ Fin (5 - 2)) ∈
              Sum.inl '' e₀} = Sum.inl '' e₀ := by
          ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
          exact ⟨fun ⟨_, _, hy, hay⟩ ↦ hay ▸ hy, fun hy ↦ ⟨y, trivial, hy, rfl⟩⟩
        have hnc : {x : V(errorToErasure G_err) | (x : Fin 5 ⊕ Fin (5 - 2)) ∈
            Sum.inl '' e₀}.ncard = e₀.ncard := by
          have h1 := congrArg Set.ncard himg_eq
          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_image_of_injective _ Sum.inl_injective] at h1
          exact h1
        rw [hnc, (mem_completeUniformFin_edgeSet.mp he₀)]
      · have hsub_s : ({0, 1} : Set (Fin 5)) ⊆
            (fun x : V(errorToErasure G_err) ↦ match x.1 with
              | Sum.inl i => i
              | Sum.inr j => Fin.castLE (by decide) j) ''
            {x : V(errorToErasure G_err) | (x : Fin 5 ⊕ Fin (5 - 2)) ∈ f} := by
          rintro c hc
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
          rcases hc with rfl | rfl
          · exact ⟨⟨Sum.inr 0, trivial⟩, hsub ⟨0, rfl⟩, rfl⟩
          · exact ⟨⟨Sum.inr 1, trivial⟩, hsub ⟨1, rfl⟩, rfl⟩
        exact (by rw [Set.ncard_pair (by decide)] : (2 : ℕ) ≤ ({0, 1} : Set (Fin 5)).ncard).trans
          (Set.ncard_le_ncard hsub_s (Set.toFinite _))
    · change ((5 : ℕ) : ℕ∞) ≤ kChromaticNumber (errorToErasure G_err) 2
      rw [kChromaticNumber_def, le_sInf_image_natCast_iff]
      rintro m ⟨g, hg⟩
      have hinj : Function.Injective (fun i : Fin 5 ↦ g ⟨Sum.inl i, trivial⟩) := by
        intro a b hab; by_contra hne
        have he₀ : ({a, b} : Set (Fin 5)) ∈ E(G₀) :=
          mem_completeUniformFin_edgeSet.mpr (Set.ncard_pair hne)
        have hmem := inl_image_mem_errorToErasure_errorLift (k := 2) he₀
        have hcard := (hg _ hmem).2
        have himg_sub : g '' {x : V(errorToErasure G_err) |
            (x : Fin 5 ⊕ Fin (5 - 2)) ∈ Sum.inl '' ({a, b} : Set (Fin 5))} ⊆
            {g ⟨Sum.inl a, trivial⟩} := by
          rintro _ ⟨x, hx, rfl⟩
          rcases hx with ⟨i, hi, hix⟩
          rw [show x = ⟨Sum.inl i, trivial⟩ from Subtype.ext hix.symm]
          rcases hi with rfl | rfl
          · rfl
          · exact Set.mem_singleton_of_eq hab.symm
        have hle1 := (Set.ncard_le_ncard himg_sub (Set.toFinite _)).trans
          (by rw [Set.ncard_singleton])
        omega
      have hcard := Fintype.card_le_of_injective _ hinj
      simpa using hcard
  refine ⟨Fin 5 ⊕ Fin (5 - 2), inferInstance, G_err, hp_val, hχ_val,
    errorMinAlphabet_completeUniformFin_five_one, fun hle ↦ ?_⟩
  rw [hp_val, errorMinAlphabet_completeUniformFin_five_one] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

end CorollaryOne

section ErrorDetectionDuality

variable {V : Type*}

/-- When `E(G).Nonempty`, an encoder `C` is a good error-detection encoder for `G` iff it is a
good erasure encoder for `edgeComplement G`. -/
theorem isGoodDetectionEncoder_iff_edgeComplement_of_nonempty {G : Hypergraph V}
    (hne : E(G).Nonempty) {F : Type*} [Nonempty F] (k : ℕ) (C : (Fin k → F) → (V(G) → F)) :
    IsGoodDetectionEncoder G k C ↔ IsGoodErasureEncoder (edgeComplement G) k C := by
  classical
  refine ⟨fun ⟨D, hinjC, hD⟩ ↦ ?_, fun hEra ↦ ?_⟩
  · rw [isGoodErasureEncoder_iff_injective (edgeComplement G) k C]
    rintro f ⟨e, he, rfl⟩ m₁ m₂ hm
    have hov : overwriteWord G e (C m₁) (C m₂) = C m₂ := by
      ext i; by_cases hi : (i : V) ∈ e
      · rw [overwriteWord_of_mem _ _ hi]
      · rw [overwriteWord_of_notMem _ _ hi]
        exact congrFun hm ⟨i, i.2, hi⟩
    have hself := hD e he m₂ (C m₂)
    rw [overwriteWord_self] at hself
    have hnot : D (C m₂) ≠ true := fun ht ↦ (hself.mp ht) rfl
    have h12 := hD e he m₁ (C m₂)
    rw [hov] at h12
    by_contra hne_m
    exact hnot (h12.mpr fun hc ↦ hne_m (hinjC hc))
  · rw [isGoodErasureEncoder_iff_injective (edgeComplement G) k C] at hEra
    obtain ⟨e₀, he₀⟩ := hne
    have hinjC : Function.Injective C := fun m₁ m₂ hm ↦
      hEra (V(G) \ e₀) ⟨e₀, he₀, rfl⟩ (funext fun v ↦ congrFun hm v.1)
    let D : (V(G) → F) → Bool := fun y ↦ decide (y ∉ Set.range C)
    refine ⟨D, hinjC, fun e he m v ↦ ?_⟩
    dsimp only [D]
    rw [decide_eq_true_iff]
    refine ⟨fun hnot hc ↦ hnot ⟨m, hc⟩, fun hne_w ⟨m', hm'⟩ ↦ hne_w ?_⟩
    have hm_eq : m' = m := by
      refine hEra (V(G) \ e) ⟨e, he, rfl⟩ (funext fun x ↦ ?_)
      have hcongr := congrFun hm' x.1
      exact hcongr.trans (overwriteWord_of_notMem (C m) v x.2.2)
    rw [← hm']; exact congrArg C hm_eq.symm

/-- **Error-detection / edge-complement erasure duality** for any finite hypergraph `G` with
`k ≤ V(G).ncard`: $r_k(G) = q_k(\bar{G})$. -/
theorem detectMinAlphabet_eq_erasureMinAlphabet_edgeComplement_of_le_ncard {G : Hypergraph V}
    [Finite V(G)] {k : ℕ} (hkV : k ≤ V(G).ncard) :
    detectMinAlphabet G k = erasureMinAlphabet (edgeComplement G) k := by
  classical
  rcases E(G).eq_empty_or_nonempty with hemp | hne
  · have hemp' : E(edgeComplement G) = ∅ := by
      ext f; simp [edgeComplement_def, hemp]
    have hq2 : erasureMinAlphabet (edgeComplement G) k = 2 := by
      refine le_antisymm ?_ (two_le_erasureMinAlphabet _ k)
      exact erasureMinAlphabet_le_natCast_iff.mpr ⟨2, le_rfl, le_rfl, fun _ _ ↦ 0,
        (isGoodErasureEncoder_iff_injective _ k _).mpr fun f hf ↦ by rw [hemp'] at hf; cases hf⟩
    rw [hq2]
    refine le_antisymm ?_ (two_le_detectMinAlphabet G k)
    have hV_card : k ≤ (Set.univ : Set V(G)).ncard := by
      have hval : Subtype.val '' (Set.univ : Set V(G)) = V(G) := by
        ext x; simp
      have h1 := congrArg Set.ncard hval
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h1
      omega
    obtain ⟨s, -, hs_card⟩ := Set.exists_subset_card_eq hV_card
    let _ := Fintype.ofFinite s
    have hcard_s : Fintype.card s = k := by rw [Set.fintypeCard_eq_ncard, hs_card]
    let e : Fin k ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_s])
    let C : (Fin k → Fin 2) → (V(G) → Fin 2) :=
      fun m v ↦ if hv : v ∈ s then m (e.symm ⟨v, hv⟩) else 0
    have hinjC : Function.Injective C := by
      intro m₁ m₂ hm; ext i
      have hcongr := congrFun hm (e i).1
      dsimp only [C] at hcongr
      split_ifs at hcongr with h_ok
      · rw [Equiv.symm_apply_apply] at hcongr
        exact congrArg Fin.val hcongr
      · exact absurd (e i).2 h_ok
    exact detectMinAlphabet_le_natCast_iff.mpr ⟨2, le_rfl, le_rfl, C, fun _ ↦ false,
      hinjC, fun e' he' ↦ by rw [hemp] at he'; cases he'⟩
  · rw [detectMinAlphabet_def, erasureMinAlphabet_def]
    congr 1 with q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine exists_congr fun m ↦ and_congr (and_congr_right fun hm2 ↦ ?_) Iff.rfl
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact exists_congr fun C ↦ isGoodDetectionEncoder_iff_edgeComplement_of_nonempty hne k C

/-- Error-detection / edge-complement erasure duality on `[n]`: for `k + k ≤ n` and any hypergraph
$G = ([n], E)$ (`V(G) = Set.univ`), $r_k(G) = q_k(\bar{G})$. -/
theorem detectMinAlphabet_eq_erasureMinAlphabet_edgeComplement {n k : ℕ} (hkn : k + k ≤ n)
    (G : Hypergraph (Fin n)) (hV : V(G) = Set.univ) :
    detectMinAlphabet G k = erasureMinAlphabet (edgeComplement G) k :=
  detectMinAlphabet_eq_erasureMinAlphabet_edgeComplement_of_le_ncard
    (by rw [hV, Set.ncard_univ, Nat.card_fin]; omega)

end ErrorDetectionDuality

end Papers.arxiv_2102_02608
