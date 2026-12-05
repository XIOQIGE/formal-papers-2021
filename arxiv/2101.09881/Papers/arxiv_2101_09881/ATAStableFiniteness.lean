module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.OrderedK0
public import Papers.arxiv_2101_09881.ATAMatrixPermanence
public import Papers.arxiv_2101_09881.CornerProjectionMaps

/-!
# Stable Finiteness of $\mathrm{ATA}\mathcal{P}$ and Erratum on Literal Definition 1.1

Formalization of the inheritance of stable finiteness (cited Fu--Lin Proposition 4.2, property (1))
and the universal refutation of the literal printed two-variable norm limit
$\lim_{n\to\infty}\|\beta_n(xy)\| = \|x\|$ in Definition 1.1 (`\label{def:2.5}`) of
`arXiv:2101.09881v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».isStablyFinite_cstarMatrix`: permanence of
  `StarProjection.IsStablyFinite` under matrix amplification `CStarMatrix (Fin m) (Fin m) B`.
- `Papers.«arxiv-2101.09881».InATAClass.isStablyFinite`: if every $C^*$-algebra in $\mathcal{P}$
  is stably finite, then every $A \in \mathrm{ATA}\mathcal{P}$ is stably finite.
- `Papers.«arxiv-2101.09881».not_inLiteralATAClass`: proves `¬ InLiteralATAClass P A` for every
  class $\mathcal{P}$ and every $C^*$-algebra $A$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 1, Definition 1.1 (`\label{def:2.5}`, lines 93--107): formalization note on the
  two-variable norm limit typo $\lim_{n\to\infty}\|\beta_n(xy)\| = \|x\|$ (see
  `README.md#formalization-notes`).
- Section 1, lines 109--115: cited Fu--Lin Proposition 4.2 (1) on inheritance of stable finiteness.
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

section StableFinitenessAndErrata

/-- Permanence of `StarProjection.IsStablyFinite` under $m \times m$ matrix amplification
`CStarMatrix (Fin m) (Fin m) B` for all $m \in \mathbb{N}$. -/
theorem isStablyFinite_cstarMatrix {B : Type*} [CStarAlgebra B]
    (hB : StarProjection.IsStablyFinite B) (m : ℕ) :
    StarProjection.IsStablyFinite (CStarMatrix (Fin m) (Fin m) B) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨.one _, fun q _ _ _ ↦ Subsingleton.elim q 1⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hsub0 : Subsingleton (CStarMatrix (Fin 0) (Fin 0) B) :=
        ⟨fun _ _ ↦ CStarMatrix.ext fun i ↦ i.elim0⟩
      have hsubM : Subsingleton (Matrix (Fin k) (Fin k) (CStarMatrix (Fin 0) (Fin 0) B)) :=
        ⟨fun _ _ ↦ Matrix.ext fun _ _ ↦ hsub0.elim _ _⟩
      exact ⟨.one _, fun q _ _ _ ↦ hsubM.elim q 1⟩
    · let e1 := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k)
        (A := CStarMatrix (Fin m) (Fin m) B)
      let e2 : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin m) (Fin m) B) ≃⋆ₐ[ℂ]
          CStarMatrix (Fin (k * m)) (Fin (k * m)) B :=
        CStarMatrix.blockNonUnitalStarAlgEquiv.trans
          (CStarMatrix.reindexₐ ℂ B finProdFinEquiv)
      let e3 := (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (k * m)) (A := B)).symm
      let e := e1.trans (e2.trans e3)
      refine ⟨.one _, fun q hq _ ⟨v, hv1, hvq⟩ ↦ ?_⟩
      have h1 : star (e v) * e v = 1 := by rw [← map_star e, ← map_mul e, hv1, map_one]
      have h2 : e v * star (e v) = e q := by rw [← map_star e, ← map_mul e, hvq]
      have hq' : IsStarProjection (e q) := hq.map e.toNonUnitalStarAlgHom
      have heq : e q = 1 :=
        (hB (k * m)).eq_of_projLe_of_equiv hq' (StarProjection.projLe_one_right _)
          ⟨e v, h1, h2⟩
      exact e.injective (heq.trans (map_one e).symm)

private lemma isProjectionFinite_of_inATAClass {P : CStarProperty.{u}}
    (hP_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → StarProjection.IsStablyFinite B)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P A) : StarProjection.IsProjectionFinite A := by
  classical
  by_contra hnot
  rw [StarProjection.isProjectionFinite_iff, StarProjection.isFiniteProjection_iff] at hnot
  push Not at hnot
  obtain ⟨q, hq, hle, heq, hne⟩ := hnot (.one A)
  obtain ⟨v, hv1, hvq⟩ := heq
  have _ : Nontrivial A := hA.1.1
  let p : A := 1 - q
  have hp : IsStarProjection p := hq.one_sub
  have hp0 : p ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
  let ε : ℝ := 1 / 20
  let F : Finset A := {v, star v, p}
  obtain ⟨B, iCS, iPO, iSOR, hPB, α, _, _, _, _, _, ⟨hα1, _⟩, _, hαemb, _, _⟩ :=
    hA.2 ε (by norm_num) F 1 zero_le_one one_ne_zero
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hv1, norm_one]
    nlinarith [norm_nonneg v]
  have hαc : IsContractiveCP α := isContractiveCP_of_map_one hα1
  have hαv_norm : ‖α v‖ ≤ 1 := (hαc v).trans hv_norm.le
  have hα_star : α (star v) = star (α v) := map_star_cp α v
  have hs_dist : ‖star (α v) * α v - 1‖ < 1 / 20 := by
    have hmul := hαemb.1 (star v) (by simp [F]) v (by simp [F])
    rw [hv1, hα1, hα_star, norm_sub_rev] at hmul
    exact hmul
  have hq_dist : ‖α q - α v * star (α v)‖ < 1 / 20 := by
    have hmul := hαemb.1 v (by simp [F]) (star v) (by simp [F])
    rw [hvq, hα_star] at hmul
    exact hmul
  let s : B := star (α v) * α v
  have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.star_mul_self (α v)
  have hs_half : ‖s - 1‖ < 1 / 2 := hs_dist.trans (by norm_num)
  obtain ⟨h, hh_sa, hmul, hnorm_le⟩ :=
    exists_near_proj_corner_invSqrt (IsStarProjection.one B) (by
      rw [(IsStarProjection.one B).mem_corner_iff, one_mul, mul_one]) hs_sa hs_half
  have hh_dist : ‖(h : B) - 1‖ < 1 / 10 := hnorm_le.trans_lt (by linarith)
  let w : B := α v * (h : B)
  have hw1 : star w * w = 1 := by
    have h1 : star (h : B) = (h : B) := congrArg Subtype.val hh_sa.star_eq
    have h2 : (h : B) * (star (α v) * α v) * (h : B) = 1 := congrArg Subtype.val hmul
    calc star w * w = (h : B) * star (α v) * (α v * (h : B)) := by
          dsimp [w]; rw [star_mul, h1]
      _ = (h : B) * (star (α v) * α v) * (h : B) := by noncomm_ring
      _ = 1 := h2
  have hw_norm : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 ≤ 1 := by
      have hn : ‖(1 : B)‖ ≤ 1 := by
        by_cases hB : Nontrivial B
        · exact norm_one.le
        · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hB
          rw [Subsingleton.elim (1 : B) 0, norm_zero]; exact zero_le_one
      rw [sq, ← CStarRing.norm_star_mul_self, hw1]; exact hn
    nlinarith [norm_nonneg w]
  have he_proj : IsStarProjection (w * star w) := ⟨by
    change (w * star w) * (w * star w) = w * star w
    calc (w * star w) * (w * star w) = w * (star w * w) * star w := by noncomm_ring
      _ = w * star w := by rw [hw1, mul_one], IsSelfAdjoint.mul_star_self w⟩
  have hB_pf : StarProjection.IsProjectionFinite B := (hP_sf B hPB).isProjectionFinite
  have hw_star : w * star w = 1 :=
    hB_pf.eq_of_projLe_of_equiv he_proj (StarProjection.projLe_one_right _) ⟨w, hw1, rfl⟩
  have hw_close : ‖w - α v‖ < 1 / 10 := by
    have heq : w - α v = α v * ((h : B) - 1) := by dsimp [w]; noncomm_ring
    rw [heq]
    calc ‖α v * ((h : B) - 1)‖ ≤ ‖α v‖ * ‖(h : B) - 1‖ := norm_mul_le _ _
      _ ≤ 1 * ‖(h : B) - 1‖ := mul_le_mul_of_nonneg_right hαv_norm (norm_nonneg _)
      _ < 1 / 10 := by linarith
  have h1_close : ‖1 - α v * star (α v)‖ < 1 / 5 := by
    have heq : 1 - α v * star (α v) = (w - α v) * star w + α v * star (w - α v) := by
      rw [← hw_star, star_sub]; noncomm_ring
    rw [heq]
    calc ‖(w - α v) * star w + α v * star (w - α v)‖
        ≤ ‖w - α v‖ * ‖star w‖ + ‖α v‖ * ‖star (w - α v)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = ‖w - α v‖ * ‖w‖ + ‖α v‖ * ‖w - α v‖ := by rw [norm_star, norm_star]
      _ ≤ ‖w - α v‖ * 1 + 1 * ‖w - α v‖ := by gcongr
      _ < 1 / 5 := by linarith
  have hαp_lt : ‖α p‖ < 1 / 4 := by
    have hp_eq : α p = 1 - α q := by
      have : p = 1 - q := rfl
      rw [this, map_sub, hα1]
    have hsplit : 1 - α q = (1 - α v * star (α v)) - (α q - α v * star (α v)) := by abel
    rw [hp_eq, hsplit]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hp_norm : ‖p‖ = 1 := by
    have hle1 : ‖p‖ ≤ 1 := hp.norm_le
    have hge1 : 1 ≤ ‖p‖ := by
      by_contra hlt; push Not at hlt
      have hsq : ‖p‖ ^ 2 < ‖p‖ := by nlinarith [norm_nonneg p, norm_pos_iff.mpr hp0]
      have heq : ‖p‖ ^ 2 = ‖p‖ := by
        rw [sq, ← CStarRing.norm_self_mul_star, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
      linarith
    exact le_antisymm hle1 hge1
  have hαp_gt := hαemb.2 p (by simp [F])
  rw [hp_norm] at hαp_gt
  have hle_abs : 1 - ε < 1 / 4 := hαp_gt.trans hαp_lt
  norm_num [ε] at hle_abs

/-- Inheritance of stable finiteness: if every $C^*$-algebra in $\mathcal{P}$ is stably finite,
then every $A \in \mathrm{ATA}\mathcal{P}$ is stably finite. -/
theorem InATAClass.isStablyFinite
    {P : CStarProperty.{u}}
    (hP_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → StarProjection.IsStablyFinite B)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P A) : StarProjection.IsStablyFinite A := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨.one _, fun q _ _ _ ↦ Subsingleton.elim q 1⟩
  · let P_sf : CStarProperty.{u} := fun B _ _ _ ↦ StarProjection.IsStablyFinite B
    have hA_sf : InATAClass P_sf A := hA.mono hP_sf
    have hM := hA_sf.cstarMatrix (fun B _ _ _ h ↦ isStablyFinite_cstarMatrix h m) hm
    have hpf := isProjectionFinite_of_inATAClass (fun _ _ _ _ h ↦ h) hM
    refine ⟨.one _, fun q hq _ ⟨v, hv1, hvq⟩ ↦ ?_⟩
    let e := (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := A)).symm
    have h1 : star (e.symm v) * (e.symm v) = 1 := by
      rw [← map_star e.symm, ← map_mul e.symm, hv1, map_one]
    have h2 : (e.symm v) * star (e.symm v) = e.symm q := by
      rw [← map_star e.symm, ← map_mul e.symm, hvq]
    have hq' : IsStarProjection (e.symm q) := hq.map e.symm.toNonUnitalStarAlgHom
    have heq := hpf.eq_of_projLe_of_equiv hq' (StarProjection.projLe_one_right _) ⟨e.symm v, h1, h2⟩
    exact e.symm.injective (heq.trans (map_one e.symm).symm)

/-- Universal refutation of `InLiteralATAClass P A` for every class $\mathcal{P}$ and every unital
$C^*$-algebra $A$, without any nontriviality assumption on $\mathcal{P}$. -/
theorem not_inLiteralATAClass
    (P : CStarProperty.{u})
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    ¬ InLiteralATAClass P A := by
  rintro ⟨hS, hATA⟩
  have _ : Nontrivial A := (CStarAlgebra.isSimpleCStarAlgebra_iff A).mp hS |>.1
  obtain ⟨B, iCS, iPO, iSOR, _, α, β, _, _, _, _, ⟨hα1, _⟩, _, ⟨_, hαnorm⟩, ⟨_, hlim⟩, _⟩ :=
    hATA (1 / 2) (by norm_num) {1} (1 : A) zero_le_one one_ne_zero
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  have h1B_lt : (1 : ℝ) - 1 / 2 < ‖(1 : B)‖ := by
    simpa only [hα1, norm_one] using hαnorm 1 (Finset.mem_singleton_self 1)
  have _ : Nontrivial B := nontrivial_of_ne (1 : B) 0 fun h10 ↦ by
    rw [h10, norm_zero] at h1B_lt; norm_num at h1B_lt
  have h10 := hlim (1 : B) (0 : B)
  simp only [mul_zero, map_zero, norm_zero, norm_one] at h10
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h10
  norm_num at h01

end StableFinitenessAndErrata

end Papers.arxiv_2101_09881
