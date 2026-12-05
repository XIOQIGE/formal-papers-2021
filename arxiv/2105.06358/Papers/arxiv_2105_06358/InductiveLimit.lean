module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas E. Gilsdorf, "Inductive limits of
   quasi locally Baire spaces", arXiv:2105.06358, https://arxiv.org/abs/2105.06358. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.SMul
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2105_06358.Defs

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Localization Lemma and Main Theorem (Theorem 1) for `arxiv-2105.06358`

This module formalizes Section 2 and the main theorem (Theorem 1) of Thomas E. Gilsdorf,
*Inductive limits of quasi locally Baire spaces* (`arXiv:2105.06358`), under standard Lean axioms:

- **Lemma 1** (`Papers.arxiv_2105_06358.lemma1`): localization of bounded images under a
  closed-graph linear map from a first-countable Baire space into an inductive limit of strictly
  webbed spaces.
- **Closed-graph & Baire-disk bridge**
  (`Papers.arxiv_2105_06358.diskSpanInclusionLinear_isClosed_graph`,
  `Papers.arxiv_2105_06358.isLocallyBaire_of_strictlyWebbed_isQuasiLocallyBaire`): the inclusion
  from `DiskSpan B` for a coarser Hausdorff locally convex topology has closed graph, so every
  strictly webbed quasi-locally Baire locally convex space is locally Baire.
- **Theorem 1(a)** (`Papers.arxiv_2105_06358.theorem1_a`) and Qiu's corollary
  (`Papers.arxiv_2105_06358.theorem1_a_of_quasiLocallyComplete`): a quasi-locally Baire (or
  quasi-locally complete) inductive limit of strictly webbed spaces is regular.
- **Theorem 1(b)** (`Papers.arxiv_2105_06358.theorem1_b`): a regular inductive limit of
  Hausdorff locally convex, strictly webbed, quasi-locally Baire spaces is Hausdorff and locally
  Baire.
- **Theorem 1** (`Papers.arxiv_2105_06358.theorem1`): combined statement of parts (a) and (b).
- **Non-vacuity witness** (`Papers.arxiv_2105_06358.theorem1_nonvacuous`): the
  infinite-dimensional strict LF-space
  $\mathbb{R}^{(\mathbb{N})} = \bigcup_{n \in \mathbb{N}} \mathbb{R}^n$ (`ℕ →₀ ℝ`) satisfies all
  hypotheses and conclusions of Theorem 1.
-/

public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

namespace Papers.arxiv_2105_06358

section Lemma1

/-- **Lemma 1**: Let $E = \mathrm{indlim}_n E_n$ be a locally convex inductive limit of strictly
webbed spaces, $F$ a first-countable Baire topological vector space (in particular, any metrizable
Baire space), $T \colon F \to E$ a linear map with closed graph, and $A \subseteq F$ a bounded
subset. Then there exists $m \in \mathbb{N}$ such that $T(A)$ is contained in and bounded in
$(E_m, \tau_m)$. -/
theorem lemma1 {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : ℕ → Submodule 𝕜 E) (τ : ∀ n, TopologicalSpace (S n))
    (hadd : ∀ n, @IsTopologicalAddGroup (S n) (τ n) _)
    (hsmul : ∀ n, @ContinuousSMul 𝕜 (S n) _ _ (τ n))
    (hcov : (⋃ n : ℕ, (S n : Set E)) = univ)
    (hsw : ∀ n, @LocallyConvex.StrictlyWebbedSpace 𝕜 (S n) _ _ _ _ (τ n))
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [FirstCountableTopology F] [BaireSpace F]
    (T : F →ₗ[𝕜] E)
    (hT_closed : @IsClosed (F × E) (@instTopologicalSpaceProd F E _ (indlimTopology S τ))
      (T.graph : Set (F × E)))
    {A : Set F} (hA : IsVonNBounded 𝕜 A) :
    ∃ m : ℕ, T '' A ⊆ (S m : Set E) ∧
      @IsVonNBounded 𝕜 (S m) _ _ _ (τ m) ((S m).subtype ⁻¹' (T '' A)) := by
  by_cases hA_ne : A.Nonempty
  · let _ : TopologicalSpace E := indlimTopology S τ
    let _ : ∀ n, TopologicalSpace (S n) := τ
    have hex : ∀ n, ∃ W : LocallyConvex.StrictWeb 𝕜 (S n), True := fun n ↦
      let ⟨W⟩ := (hsw n).nonempty_strictWeb; ⟨W, trivial⟩
    choose W _ using hex
    let ι : ∀ n, S n →L[𝕜] E := fun n ↦
      { toLinearMap := (S n).subtype
        cont := indlimTopology_continuous_subtype S τ n }
    have hcov' : (⋃ n : ℕ, Set.range (ι n)) = univ := by
      convert hcov using 2 with n
      ext x; simp [ι]
    let W_ind := LocallyConvex.StrictWeb.ofCountableUnion W ι hcov'
    obtain ⟨s, α, hα_pos, hsub⟩ := W_ind.exists_strand_image_subset_smul T hT_closed hA
    let m : ℕ := (Nat.unpair (s 0)).1
    let s' : ℕ → ℕ := fun j ↦ if j = 0 then (Nat.unpair (s 0)).2 else s j
    have hstrand : ∀ k : ℕ, W_ind.strand s k = (S m).subtype '' (W m).strand s' k := by
      intro k
      rw [LocallyConvex.StrictWeb.strand_apply, LocallyConvex.StrictWeb.ofCountableUnion_sets,
        LocallyConvex.StrictWeb.strand_apply]
      simp only [Fin.val_zero]
      have htupl :
          (Fin.cases (Nat.unpair (s 0)).2 (fun j : Fin k ↦ s j.succ) : Fin (k + 1) → ℕ) =
            fun i : Fin (k + 1) ↦ s' i := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [htupl]
      rfl
    have hTA_sub : T '' A ⊆ (S m : Set E) := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := hsub 0 hy
      rw [hstrand 0] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact (S m).smul_mem (α 0 : 𝕜) u.2
    have hpre_sub : ∀ k : ℕ,
        (S m).subtype ⁻¹' (T '' A) ⊆ (α k : 𝕜) • (W m).strand s' k := by
      intro k z hz
      obtain ⟨w, hw, hwz⟩ := hsub k hz
      rw [hstrand k] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      refine ⟨u, hu, Subtype.ext ?_⟩
      simpa using hwz
    have hzero : ∀ k : ℕ, (0 : S m) ∈ (W m).strand s' k := by
      intro k
      obtain ⟨a, ha⟩ := hA_ne
      have hza : (⟨T a, hTA_sub ⟨a, ha, rfl⟩⟩ : S m) ∈ (S m).subtype ⁻¹' (T '' A) :=
        ⟨a, ha, rfl⟩
      obtain ⟨u, hu, -⟩ := hpre_sub k hza
      rw [LocallyConvex.StrictWeb.strand_apply] at hu ⊢
      exact ((W m).absConvex k (fun i ↦ s' i)).1.zero_mem ⟨u, hu⟩
    refine ⟨m, hTA_sub, ?_⟩
    have _ : IsTopologicalAddGroup (S m) := hadd m
    have _ : ContinuousSMul 𝕜 (S m) := hsmul m
    obtain ⟨lam, hlam_pos, hlam_strict⟩ := (W m).exists_pos_strict_summable s'
    intro V hV
    obtain ⟨U, ⟨hU_nhds, hU_bal⟩, hUV⟩ := (nhds_basis_balanced 𝕜 (S m)).mem_iff.mp hV
    obtain ⟨K, hK⟩ := (W m).exists_smul_strand_subset_nhds hlam_strict hlam_pos hzero hU_nhds
    have hKU : (lam K : 𝕜) • (W m).strand s' K ⊆ U := hK K le_rfl
    have hratio_pos : 0 < α K / lam K := div_pos (hα_pos K) (hlam_pos K)
    refine Absorbs.of_norm ⟨α K / lam K, fun c hc z hz ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := hpre_sub K hz
    have hc_pos : 0 < ‖c‖ := hratio_pos.trans_le hc
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
    have hlam_ne : (lam K : 𝕜) ≠ 0 := by exact_mod_cast (hlam_pos K).ne'
    have hunit : ‖c⁻¹ * ((α K / lam K : ℝ) : 𝕜)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hratio_pos,
        inv_mul_le_iff₀ hc_pos, mul_one]
      exact hc
    refine ⟨(c⁻¹ * ((α K / lam K : ℝ) : 𝕜)) • ((lam K : 𝕜) • w),
      hUV (hU_bal.smul_mem hunit (hKU ⟨w, hw, rfl⟩)), ?_⟩
    dsimp only
    rw [smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul,
      RCLike.ofReal_div, div_mul_cancel₀ _ hlam_ne]
  · rw [not_nonempty_iff_eq_empty] at hA_ne
    refine ⟨0, by simp [hA_ne], ?_⟩
    let _ := τ 0
    simp [hA_ne]

end Lemma1

section ClosedGraphAndLocalBaire

private lemma subset_image_diskSpanInclusionLinear_closedBall {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] {B : Set E} [IsBoundedDisk B] (hB_bal : Balanced 𝕜 B) :
    B ⊆ (diskSpanInclusionLinear B hB_bal) '' Metric.closedBall (0 : DiskSpan B) 1 := by
  intro x hx
  refine ⟨DiskSpan.ofMem B (Submodule.subset_span hx), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact DiskSpan.norm_le_one_of_mem (by simpa [DiskSpan.coe_ofMem] using hx)
  · simp [diskSpanInclusionLinear_apply, DiskSpan.coe_ofMem]

/-- If $B$ is a bounded $\mathbb{K}$-disk for a Hausdorff topological group topology $\rho$ on $E$
that is coarser than a topology $\tau$ on $E$ ($\tau \le \rho$), then the canonical linear
inclusion `diskSpanInclusionLinear B hB` from `DiskSpan B` (with its Minkowski-gauge norm from
$\rho$) into $(E, \tau)$ has a closed graph. -/
theorem diskSpanInclusionLinear_isClosed_graph {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {ρ τ : TopologicalSpace E} (hle : τ ≤ ρ)
    (hadd_ρ : @IsTopologicalAddGroup E ρ _) (ht2_ρ : @T2Space E ρ)
    {B : Set E} (hB_bd : @IsBoundedKDisk 𝕜 _ E _ _ _ ρ B) :
    let hB_real : @IsBoundedDisk E _ _ ρ B :=
      @IsBoundedKDisk.toIsBoundedDisk 𝕜 E _ _ _ _ _ ρ B hB_bd
    let hB_bal : Balanced 𝕜 B :=
      ((@isBoundedKDisk_iff 𝕜 _ E _ _ _ ρ B).mp hB_bd).1.2.1
    let τB : TopologicalSpace (DiskSpan B) :=
      (@DiskSpan.instSeminormedAddCommGroup E _ _ ρ B hB_real).toUniformSpace.toTopologicalSpace
    let _ : Module 𝕜 (DiskSpan B) := diskSpanModule B hB_bal
    @IsClosed (DiskSpan B × E) (@instTopologicalSpaceProd (DiskSpan B) E τB τ)
      ((diskSpanInclusionLinear B hB_bal).graph : Set (DiskSpan B × E)) := by
  intro hB_real hB_bal τB _
  have hcont_ρ : @Continuous (DiskSpan B) E τB ρ (diskSpanInclusionLinear B hB_bal) :=
    @diskSpanInclusionLinear_continuous 𝕜 E _ _ _ _ _ ρ hadd_ρ B hB_real hB_bal
  have hcl_ρ :
      @IsClosed (DiskSpan B × E) (@instTopologicalSpaceProd (DiskSpan B) E τB ρ)
        ((diskSpanInclusionLinear B hB_bal).graph : Set (DiskSpan B × E)) := by
    let _ : TopologicalSpace (DiskSpan B) := τB
    let _ : TopologicalSpace E := ρ
    have _ : T2Space E := ht2_ρ
    have heq :
        ((diskSpanInclusionLinear B hB_bal).graph : Set (DiskSpan B × E)) =
          {p : DiskSpan B × E | diskSpanInclusionLinear B hB_bal p.1 = p.2} := by
      ext ⟨x, y⟩
      simp [LinearMap.mem_graph_iff, eq_comm]
    rw [heq]
    exact isClosed_eq (hcont_ρ.comp continuous_fst) continuous_snd
  have hid_cont :
      @Continuous (DiskSpan B × E) (DiskSpan B × E)
        (@instTopologicalSpaceProd (DiskSpan B) E τB τ)
        (@instTopologicalSpaceProd (DiskSpan B) E τB ρ) id := by
    have h1 : @Continuous (DiskSpan B × E) (DiskSpan B)
        (@instTopologicalSpaceProd (DiskSpan B) E τB τ) τB Prod.fst :=
      @continuous_fst (DiskSpan B) E τB τ
    have h2 : @Continuous (DiskSpan B × E) E
        (@instTopologicalSpaceProd (DiskSpan B) E τB τ) ρ Prod.snd :=
      (@continuous_def (DiskSpan B × E) E (@instTopologicalSpaceProd (DiskSpan B) E τB τ) ρ
        Prod.snd).mpr fun s hs ↦
        (@continuous_snd (DiskSpan B) E τB τ).isOpen_preimage s (hle s hs)
    exact @Continuous.prodMk (DiskSpan B) E (DiskSpan B × E) τB ρ
      (@instTopologicalSpaceProd (DiskSpan B) E τB τ) Prod.fst Prod.snd h1 h2
  exact @IsClosed.preimage (DiskSpan B × E) (DiskSpan B × E)
    (@instTopologicalSpaceProd (DiskSpan B) E τB τ)
    (@instTopologicalSpaceProd (DiskSpan B) E τB ρ)
    id hid_cont _ hcl_ρ

@[instance_reducible]
private noncomputable def diskSpanNormedSpaceLocal {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] (B : Set E) [hB_bd : IsBoundedDisk B] (hB : Balanced 𝕜 B) :
    let _ := diskSpanModule B hB
    NormedSpace 𝕜 (DiskSpan B) := by
  let _ := diskSpanModule B hB
  refine ⟨fun c x ↦ ?_⟩
  change ‖(let _ := diskSpanModule B hB; c • x)‖ ≤ ‖c‖ * ‖x‖
  rw [DiskSpan.norm_def, DiskSpan.norm_def, diskSpanModule_coe_smul]
  by_cases hc : c = 0
  · simp [hc, gauge_zero]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have heq : c • (x : E) = ‖c‖ • (((‖c‖ : 𝕜)⁻¹ * c) • (x : E)) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_mul]
    rw [heq, gauge_smul_of_nonneg hpos.le]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have hunit : ‖(‖c‖ : 𝕜)⁻¹ * c‖ ≤ 1 := by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hsmul_sub : ∀ r : ℝ, 0 < r → (x : E) ∈ r • B →
        ((‖c‖ : 𝕜)⁻¹ * c) • (x : E) ∈ r • B := by
      intro r hr hx
      obtain ⟨b, hbB, hxb⟩ := hx
      refine ⟨((‖c‖ : 𝕜)⁻¹ * c) • b, hB.smul_mem hunit hbB, ?_⟩
      dsimp only at hxb ⊢
      rw [← hxb, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm,
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : ‖x‖ < gauge B (x : E) + ε := by rw [DiskSpan.norm_def]; linarith
    have hx_mem : (x : E) ∈ (gauge B (x : E) + ε) • B := DiskSpan.norm_lt_imp_mem_smul hlt
    have hpos' : 0 < gauge B (x : E) + ε := add_pos_of_nonneg_of_pos (gauge_nonneg _) hε
    exact gauge_le_of_mem hpos'.le (hsmul_sub _ hpos' hx_mem)

/-- Every strictly webbed, quasi-locally Baire locally convex topological vector space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally Baire. -/
theorem isLocallyBaire_of_strictlyWebbed_isQuasiLocallyBaire {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [τ : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [LocallyConvex.StrictlyWebbedSpace 𝕜 E]
    (hqlb : IsQuasiLocallyBaire 𝕜 E) :
    IsLocallyBaire 𝕜 E := by
  have _ : WebbedSpace 𝕜 E := LocallyConvex.StrictlyWebbedSpace.webbedSpace
  rw [isLocallyBaire_iff]
  intro A hA
  obtain ⟨ρ, hle, hadd_ρ, -, -, ht2_ρ, B, hB_baire_ρ, hAB⟩ :=
    isQuasiLocallyBaire_iff.mp hqlb A hA
  let _ : TopologicalSpace E := τ
  obtain ⟨hB_bd_ρ, hbaire⟩ := (@isBaireDisk_iff 𝕜 _ E _ _ _ _ ρ B).mp hB_baire_ρ
  let hB_real : @IsBoundedDisk E _ _ ρ B :=
    @IsBoundedKDisk.toIsBoundedDisk 𝕜 E _ _ _ _ _ ρ B hB_bd_ρ
  let hB_bal : Balanced 𝕜 B := ((@isBoundedKDisk_iff 𝕜 _ E _ _ _ ρ B).mp hB_bd_ρ).1.2.1
  let _ : SeminormedAddCommGroup (DiskSpan B) :=
    @DiskSpan.instSeminormedAddCommGroup E _ _ ρ B hB_real
  let _ : Module 𝕜 (DiskSpan B) := diskSpanModule B hB_bal
  have _ : IsScalarTower ℝ 𝕜 (DiskSpan B) := diskSpanIsScalarTower B hB_bal
  let _ : NormedSpace 𝕜 (DiskSpan B) :=
    @diskSpanNormedSpaceLocal 𝕜 E _ _ _ _ _ ρ B hB_real hB_bal
  have _ : BaireSpace (DiskSpan B) := hbaire
  let T : DiskSpan B →ₗ[𝕜] E := diskSpanInclusionLinear B hB_bal
  have hT_closed : IsClosed (T.graph : Set (DiskSpan B × E)) :=
    diskSpanInclusionLinear_isClosed_graph hle hadd_ρ ht2_ρ hB_bd_ρ
  have hT_cont : Continuous T := LinearMap.continuous_of_isClosed_graph_webbed T hT_closed
  have hball_bdd : IsVonNBounded 𝕜 (Metric.closedBall (0 : DiskSpan B) 1) :=
    NormedSpace.isVonNBounded_closedBall 𝕜 (DiskSpan B) 1
  have hB_bdd_τ : @IsVonNBounded 𝕜 E _ _ _ τ B :=
    (hball_bdd.image (ContinuousLinearMap.mk T hT_cont)).subset
      (@subset_image_diskSpanInclusionLinear_closedBall 𝕜 E _ _ _ _ _ ρ B hB_real hB_bal)
  exact ⟨B, isBaireDisk_of_topology_change hB_baire_ρ hB_bdd_τ, hAB⟩

end ClosedGraphAndLocalBaire

section Theorem1

/-- **Theorem 1(a)**: If $E = \mathrm{indlim}_n E_n$ is a locally convex inductive limit of
strictly webbed spaces and $(E, \tau_{\mathrm{ind}})$ is quasi-locally Baire, then
$(E, \tau_{\mathrm{ind}})$ is regular. -/
theorem theorem1_a {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : ℕ → Submodule 𝕜 E) (τ : ∀ n, TopologicalSpace (S n))
    (hadd : ∀ n, @IsTopologicalAddGroup (S n) (τ n) _)
    (hsmul : ∀ n, @ContinuousSMul 𝕜 (S n) _ _ (τ n))
    (hcov : (⋃ n : ℕ, (S n : Set E)) = univ)
    (hsw : ∀ n, @LocallyConvex.StrictlyWebbedSpace 𝕜 (S n) _ _ _ _ (τ n))
    (hqlb : @IsQuasiLocallyBaire 𝕜 E _ _ _ _ _ (indlimTopology S τ)) :
    IsRegular 𝕜 S τ := by
  rw [isRegular_iff]
  intro A hA
  obtain ⟨ρ, hle, hadd_ρ, -, -, ht2_ρ, B, hB_baire_ρ, hAB⟩ :=
    (@isQuasiLocallyBaire_iff 𝕜 E _ _ _ _ _ (indlimTopology S τ)).mp hqlb A hA
  obtain ⟨hB_bd_ρ, hbaire⟩ := (@isBaireDisk_iff 𝕜 _ E _ _ _ _ ρ B).mp hB_baire_ρ
  let hB_real : @IsBoundedDisk E _ _ ρ B :=
    @IsBoundedKDisk.toIsBoundedDisk 𝕜 E _ _ _ _ _ ρ B hB_bd_ρ
  let hB_bal : Balanced 𝕜 B := ((@isBoundedKDisk_iff 𝕜 _ E _ _ _ ρ B).mp hB_bd_ρ).1.2.1
  let _ : SeminormedAddCommGroup (DiskSpan B) :=
    @DiskSpan.instSeminormedAddCommGroup E _ _ ρ B hB_real
  let _ : Module 𝕜 (DiskSpan B) := diskSpanModule B hB_bal
  have _ : IsScalarTower ℝ 𝕜 (DiskSpan B) := diskSpanIsScalarTower B hB_bal
  let _ : NormedSpace 𝕜 (DiskSpan B) :=
    @diskSpanNormedSpaceLocal 𝕜 E _ _ _ _ _ ρ B hB_real hB_bal
  have _ : BaireSpace (DiskSpan B) := hbaire
  let T : DiskSpan B →ₗ[𝕜] E := diskSpanInclusionLinear B hB_bal
  have hT_closed :
      @IsClosed (DiskSpan B × E) (@instTopologicalSpaceProd (DiskSpan B) E _ (indlimTopology S τ))
        (T.graph : Set (DiskSpan B × E)) :=
    diskSpanInclusionLinear_isClosed_graph hle hadd_ρ ht2_ρ hB_bd_ρ
  have hball_bdd : IsVonNBounded 𝕜 (Metric.closedBall (0 : DiskSpan B) 1) :=
    NormedSpace.isVonNBounded_closedBall 𝕜 (DiskSpan B) 1
  obtain ⟨m, hTB_sub, hTB_bdd⟩ := lemma1 S τ hadd hsmul hcov hsw T hT_closed hball_bdd
  have hB_sub_img : B ⊆ T '' Metric.closedBall (0 : DiskSpan B) 1 :=
    @subset_image_diskSpanInclusionLinear_closedBall 𝕜 E _ _ _ _ _ ρ B hB_real hB_bal
  have hA_sub_img : A ⊆ T '' Metric.closedBall (0 : DiskSpan B) 1 := hAB.trans hB_sub_img
  refine ⟨m, hA_sub_img.trans hTB_sub, ?_⟩
  let _ := τ m
  exact hTB_bdd.subset (preimage_mono hA_sub_img)

/-- **Corollary (Qiu's Theorem)**: If $E = \mathrm{indlim}_n E_n$ is a locally convex inductive
limit of strictly webbed spaces and $(E, \tau_{\mathrm{ind}})$ is quasi-locally complete, then
$(E, \tau_{\mathrm{ind}})$ is regular. -/
theorem theorem1_a_of_quasiLocallyComplete {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : ℕ → Submodule 𝕜 E) (τ : ∀ n, TopologicalSpace (S n))
    (hadd : ∀ n, @IsTopologicalAddGroup (S n) (τ n) _)
    (hsmul : ∀ n, @ContinuousSMul 𝕜 (S n) _ _ (τ n))
    (hcov : (⋃ n : ℕ, (S n : Set E)) = univ)
    (hsw : ∀ n, @LocallyConvex.StrictlyWebbedSpace 𝕜 (S n) _ _ _ _ (τ n))
    (hqlc : @IsQuasiLocallyComplete 𝕜 E _ _ _ _ (indlimTopology S τ)) :
    IsRegular 𝕜 S τ :=
  theorem1_a S τ hadd hsmul hcov hsw
    (@IsQuasiLocallyComplete.isQuasiLocallyBaire 𝕜 E _ _ _ _ _ (indlimTopology S τ) hqlc)

/-- **Theorem 1(b)**: If each step $(E_n, \tau_n)$ is a Hausdorff locally convex, strictly webbed,
quasi-locally Baire space and $(E, \tau_{\mathrm{ind}})$ is regular, then $(E, \tau_{\mathrm{ind}})$
is Hausdorff and locally Baire. (Note that regularity already forces every bounded subset into some
step $E_m$.) -/
theorem theorem1_b {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : ℕ → Submodule 𝕜 E) (τ : ∀ n, TopologicalSpace (S n))
    (hadd : ∀ n, @IsTopologicalAddGroup (S n) (τ n) _)
    (hsmul : ∀ n, @ContinuousSMul 𝕜 (S n) _ _ (τ n))
    (hlc : ∀ n, @LocallyConvexSpace ℝ (S n) _ _ _ _ (τ n))
    (ht2 : ∀ n, @T2Space (S n) (τ n))
    (hsw : ∀ n, @LocallyConvex.StrictlyWebbedSpace 𝕜 (S n) _ _ _ _ (τ n))
    (hqlb : ∀ n, @IsQuasiLocallyBaire 𝕜 (S n) _ _ _ _ _ (τ n))
    (hreg : IsRegular 𝕜 S τ) :
    @T2Space E (indlimTopology S τ) ∧
      @IsLocallyBaire 𝕜 E _ _ _ _ _ (indlimTopology S τ) := by
  refine ⟨indlimTopology_t2Space_of_isRegular S τ hsmul ht2 hreg, ?_⟩
  rw [@isLocallyBaire_iff 𝕜 E _ _ _ _ _ (indlimTopology S τ)]
  intro A hA
  obtain ⟨m, hA_sub, hA_bdd_m⟩ := (isRegular_iff S τ).mp hreg A hA
  have hlb_m : @IsLocallyBaire 𝕜 (S m) _ _ _ _ _ (τ m) :=
    @isLocallyBaire_of_strictlyWebbed_isQuasiLocallyBaire 𝕜 (S m) _ _ _ _ _ (τ m)
      (hadd m) (hsmul m) (hlc m) (hsw m) (hqlb m)
  obtain ⟨B, hB_baire, hpre_sub⟩ :=
    (@isLocallyBaire_iff 𝕜 (S m) _ _ _ _ _ (τ m)).mp hlb_m ((S m).subtype ⁻¹' A) hA_bdd_m
  refine ⟨(S m).subtype '' B, ?_, ?_⟩
  · exact @IsBaireDisk.image_of_continuous_injective 𝕜 (S m) E _ _ _ _ _ (τ m)
      _ _ _ _ (indlimTopology S τ) B hB_baire (S m).subtype
      (indlimTopology_continuous_subtype S τ m) Subtype.val_injective
  · intro x hx
    exact ⟨⟨x, hA_sub hx⟩, hpre_sub hx, rfl⟩

/-- **Theorem 1**: Let $E = \mathrm{indlim}_n E_n$ be a locally convex inductive limit of Hausdorff
locally convex, strictly webbed spaces $(E_n, \tau_n)$ covering $E$.
(a) If $(E, \tau_{\mathrm{ind}})$ is quasi-locally Baire, then $(E, \tau_{\mathrm{ind}})$ is
regular.
(b) If each $(E_n, \tau_n)$ is quasi-locally Baire and $(E, \tau_{\mathrm{ind}})$ is regular,
then $(E, \tau_{\mathrm{ind}})$ is Hausdorff and locally Baire. -/
theorem theorem1 {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : ℕ → Submodule 𝕜 E) (τ : ∀ n, TopologicalSpace (S n))
    (hadd : ∀ n, @IsTopologicalAddGroup (S n) (τ n) _)
    (hsmul : ∀ n, @ContinuousSMul 𝕜 (S n) _ _ (τ n))
    (hlc : ∀ n, @LocallyConvexSpace ℝ (S n) _ _ _ _ (τ n))
    (ht2 : ∀ n, @T2Space (S n) (τ n))
    (hcov : (⋃ n : ℕ, (S n : Set E)) = univ)
    (hsw : ∀ n, @LocallyConvex.StrictlyWebbedSpace 𝕜 (S n) _ _ _ _ (τ n)) :
    (@IsQuasiLocallyBaire 𝕜 E _ _ _ _ _ (indlimTopology S τ) → IsRegular 𝕜 S τ) ∧
      ((∀ n, @IsQuasiLocallyBaire 𝕜 (S n) _ _ _ _ _ (τ n)) → IsRegular 𝕜 S τ →
        @T2Space E (indlimTopology S τ) ∧
          @IsLocallyBaire 𝕜 E _ _ _ _ _ (indlimTopology S τ)) :=
  ⟨fun hqlb ↦ theorem1_a S τ hadd hsmul hcov hsw hqlb,
   fun hqlb hreg ↦ theorem1_b S τ hadd hsmul hlc ht2 hsw hqlb hreg⟩

end Theorem1

section NonVacuityWitness

private def finSuppStep (n : ℕ) : Submodule ℝ (ℕ →₀ ℝ) where
  carrier := {f : ℕ →₀ ℝ | ∀ k, n ≤ k → f k = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
  smul_mem' := fun c _ ha k hk ↦ by simp [ha k hk]

private lemma finSuppStep_lt_succ (n : ℕ) : finSuppStep n < finSuppStep (n + 1) := by
  refine lt_of_le_of_ne (fun f hf k hk ↦ hf k (Nat.le_of_succ_le hk)) ?_
  intro heq
  have hmem : Finsupp.single n (1 : ℝ) ∈ finSuppStep (n + 1) := by
    intro k hk
    exact Finsupp.single_eq_of_ne (by omega)
  rw [← heq] at hmem
  have h0 := hmem n le_rfl
  simp at h0

private lemma finSuppStep_iUnion_eq_univ :
    (⋃ n : ℕ, (finSuppStep n : Set (ℕ →₀ ℝ))) = univ := by
  refine eq_univ_of_forall fun f ↦ mem_iUnion.mpr ⟨f.support.sup id + 1, fun k hk ↦ ?_⟩
  by_contra hne
  have hmem : k ∈ f.support := Finsupp.mem_support_iff.mpr hne
  have hle : k ≤ f.support.sup id := Finset.le_sup (f := id) hmem
  omega

private noncomputable def finSuppStepEquiv (n : ℕ) : finSuppStep n ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun f i := f.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨∑ i : Fin n, Finsupp.single (i : ℕ) (v i), fun k hk ↦ by
      change (Finsupp.lapply (R := ℝ) k) (∑ i : Fin n, Finsupp.single (i : ℕ) (v i)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact Finsupp.single_eq_of_ne (by omega)⟩
  left_inv f := by
    ext k
    change (Finsupp.lapply (R := ℝ) k) (∑ i : Fin n, Finsupp.single (i : ℕ) (f.1 i)) = f.1 k
    rw [map_sum]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        exact Finsupp.single_eq_of_ne fun h ↦ hi (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [f.2 k (not_lt.mp hk)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact Finsupp.single_eq_of_ne (by omega)
  right_inv v := by
    ext j
    change (Finsupp.lapply (R := ℝ) (j : ℕ)) (∑ i : Fin n, Finsupp.single (i : ℕ) (v i)) = v j
    rw [map_sum, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      exact Finsupp.single_eq_of_ne fun h ↦ hi (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h

@[instance_reducible]
private noncomputable def finSuppStepNorm (n : ℕ) : Norm (finSuppStep n) :=
  ⟨fun f ↦ ‖finSuppStepEquiv n f‖⟩

private lemma finSuppStepCore (n : ℕ) :
    let _ := finSuppStepNorm n
    NormedSpace.Core ℝ (finSuppStep n) :=
  let _ := finSuppStepNorm n
  { norm_nonneg := fun x ↦ norm_nonneg (finSuppStepEquiv n x)
    norm_eq_zero_iff := fun x ↦ by
      change ‖finSuppStepEquiv n x‖ = 0 ↔ x = 0
      rw [norm_eq_zero]
      exact (finSuppStepEquiv n).map_eq_zero_iff
    norm_smul := fun c x ↦ by
      change ‖finSuppStepEquiv n (c • x)‖ = ‖c‖ * ‖finSuppStepEquiv n x‖
      rw [map_smul, norm_smul]
    norm_triangle := fun x y ↦ by
      change ‖finSuppStepEquiv n (x + y)‖ ≤ ‖finSuppStepEquiv n x‖ + ‖finSuppStepEquiv n y‖
      rw [map_add]
      exact norm_add_le _ _ }

@[instance_reducible]
private noncomputable def finSuppStepNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (finSuppStep n) :=
  let _ := finSuppStepNorm n
  NormedAddCommGroup.ofCore (finSuppStepCore n)

@[instance_reducible]
private noncomputable def finSuppStepNormedSpace (n : ℕ) :
    let _ := finSuppStepNormedAddCommGroup n
    NormedSpace ℝ (finSuppStep n) :=
  let _ := finSuppStepNormedAddCommGroup n
  NormedSpace.ofCore (finSuppStepCore n)

@[instance_reducible]
private noncomputable def finSuppStepTop (n : ℕ) : TopologicalSpace (finSuppStep n) :=
  (finSuppStepNormedAddCommGroup n).toUniformSpace.toTopologicalSpace

private lemma finSuppStep_finite (n : ℕ) : Module.Finite ℝ (finSuppStep n) :=
  Module.Finite.equiv (finSuppStepEquiv n).symm

private lemma finSuppStep_complete (n : ℕ) :
    @CompleteSpace (finSuppStep n) (finSuppStepNormedAddCommGroup n).toUniformSpace := by
  let _ := finSuppStepNormedAddCommGroup n
  let _ := finSuppStepNormedSpace n
  have _ := finSuppStep_finite n
  exact FiniteDimensional.completeSpace ℝ (finSuppStep n)

private lemma finSuppStep_strictlyWebbed (n : ℕ) :
    @LocallyConvex.StrictlyWebbedSpace ℝ (finSuppStep n) _ _ _ _ (finSuppStepTop n) := by
  let _ := finSuppStepNormedAddCommGroup n
  let _ := finSuppStepNormedSpace n
  have _ := finSuppStep_complete n
  exact LocallyConvex.StrictlyWebbedSpace.of_normed_complete

private lemma finSuppStep_isQuasiLocallyBaire (n : ℕ) :
    @IsQuasiLocallyBaire ℝ (finSuppStep n) _ _ _ _ _ (finSuppStepTop n) := by
  let _ := finSuppStepNormedAddCommGroup n
  let _ := finSuppStepNormedSpace n
  have _ := finSuppStep_complete n
  have hconv : ConvenientSpace (finSuppStep n) := CompleteSpace.convenientSpace
  have hlc : IsLocallyComplete ℝ (finSuppStep n) := by
    rw [isLocallyComplete_iff]
    intro A hA
    obtain ⟨B, hB, hAB⟩ :=
      convenientSpace_iff_forall_isVonNBounded_subset_isBanachDisk.mp hconv A hA
    exact ⟨B, isKBanachDisk_iff.mpr
      ⟨isBoundedKDisk_iff.mpr ⟨⟨hB.zero_mem, hB.balanced, hB.convex⟩, hB.isVonNBounded⟩, hB⟩, hAB⟩
  exact hlc.isLocallyBaire.isQuasiLocallyBaire

private lemma finSupp_linear_continuous (φ : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ) :
    @Continuous (ℕ →₀ ℝ) ℝ (indlimTopology finSuppStep finSuppStepTop) _ φ := by
  rw [indlimTopology_def]
  refine (@TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    ℕ (fun n ↦ finSuppStep n) (ℕ →₀ ℝ) _ _ finSuppStepTop _ _
    (fun n ↦ (finSuppStep n).subtype.restrictScalars ℝ)
    ℝ _ _ _ _ _ _ ℝ _ _ _ _ _ _ φ).mpr fun n ↦ ?_
  let _ := finSuppStepNormedAddCommGroup n
  let _ := finSuppStepNormedSpace n
  have _ := finSuppStep_finite n
  exact (φ.comp (finSuppStep n).subtype).continuous_of_finiteDimensional

private lemma finSupp_linear_bounded_on {A : Set (ℕ →₀ ℝ)}
    (hA : @IsVonNBounded ℝ (ℕ →₀ ℝ) _ _ _ (indlimTopology finSuppStep finSuppStepTop) A)
    (φ : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, |φ x| ≤ C := by
  let _ : TopologicalSpace (ℕ →₀ ℝ) := indlimTopology finSuppStep finSuppStepTop
  let φL : (ℕ →₀ ℝ) →L[ℝ] ℝ := ⟨φ, finSupp_linear_continuous φ⟩
  have himg : IsVonNBounded ℝ (φL '' A) := hA.image φL
  obtain ⟨r, hr_pos, hr⟩ := (himg (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)).exists_pos
  refine ⟨r, hr_pos.le, fun x hx ↦ ?_⟩
  obtain ⟨u, hu, hru⟩ := hr r (by rw [Real.norm_eq_abs, abs_of_pos hr_pos]) ⟨x, hx, rfl⟩
  dsimp only [φL, ContinuousLinearMap.coe_mk'] at hru
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
  rw [← hru, smul_eq_mul, abs_mul, abs_of_pos hr_pos]
  exact mul_le_of_le_one_right hr_pos.le hu

private lemma finSuppStep_isRegular : IsRegular ℝ finSuppStep finSuppStepTop := by
  classical
  rw [isRegular_iff]
  intro A hA
  have hsub_ex : ∃ m : ℕ, A ⊆ (finSuppStep m : Set (ℕ →₀ ℝ)) := by
    by_contra! hnot
    have hstep : ∀ M : ℕ, ∃ x ∈ A, ∃ k ≥ M, x k ≠ 0 := fun M ↦ by
      obtain ⟨x, hxA, hxnot⟩ := not_subset.mp (hnot M)
      have hne : ¬ ∀ k, M ≤ k → x k = 0 := hxnot
      push Not at hne
      obtain ⟨k, hkM, hxk⟩ := hne
      exact ⟨x, hxA, k, hkM, hxk⟩
    let State := {p : ((ℕ →₀ ℝ) × ℕ) × ℕ //
      p.1.1 ∈ A ∧ p.1.1 p.1.2 ≠ 0 ∧ p.1.2 < p.2 ∧ p.1.1.support.sup id < p.2}
    let build0 : State :=
      let h0 := hstep 0
      let x := h0.choose
      let k := h0.choose_spec.2.choose
      ⟨((x, k), max k (x.support.sup id) + 1),
        h0.choose_spec.1, h0.choose_spec.2.choose_spec.2,
        Nat.lt_succ_of_le (le_max_left _ _), Nat.lt_succ_of_le (le_max_right _ _)⟩
    let buildStep : State → State := fun prev ↦
      let B := prev.1.2
      let hj := hstep B
      let x := hj.choose
      let k := hj.choose_spec.2.choose
      ⟨((x, k), max (max B k) (x.support.sup id) + 1),
        hj.choose_spec.1, hj.choose_spec.2.choose_spec.2,
        Nat.lt_succ_of_le ((le_max_right B k).trans (le_max_left _ _)),
        Nat.lt_succ_of_le (le_max_right _ _)⟩
    let build : ℕ → State := Nat.rec build0 fun _ prev ↦ buildStep prev
    let xseq : ℕ → (ℕ →₀ ℝ) := fun j ↦ (build j).1.1.1
    let nseq : ℕ → ℕ := fun j ↦ (build j).1.1.2
    let bseq : ℕ → ℕ := fun j ↦ (build j).1.2
    have hx_mem : ∀ j, xseq j ∈ A := fun j ↦ (build j).2.1
    have hx_ne : ∀ j, xseq j (nseq j) ≠ 0 := fun j ↦ (build j).2.2.1
    have hnb_lt : ∀ j, nseq j < bseq j := fun j ↦ (build j).2.2.2.1
    have hsup_lt : ∀ j, (xseq j).support.sup id < bseq j := fun j ↦ (build j).2.2.2.2
    have hb_le_n : ∀ j, bseq j ≤ nseq (j + 1) := fun j ↦
      (hstep (bseq j)).choose_spec.2.choose_spec.1
    have hb_lt_succ : ∀ j, bseq j < bseq (j + 1) := fun j ↦
      (hb_le_n j).trans_lt (hnb_lt (j + 1))
    have hb_mono : StrictMono bseq := strictMono_nat_of_lt_succ hb_lt_succ
    have hn_strict : StrictMono nseq := strictMono_nat_of_lt_succ fun j ↦
      (hnb_lt j).trans_le (hb_le_n j)
    have hx_zero_gt : ∀ {i j}, i < j → xseq i (nseq j) = 0 := by
      intro i j hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      have hle : bseq i ≤ nseq (i + d + 1) := by
        have h1 : bseq i ≤ bseq (i + d) := hb_mono.monotone (Nat.le_add_right i d)
        exact h1.trans (hb_le_n (i + d))
      by_contra hne
      have hsup : nseq (i + d + 1) ≤ (xseq i).support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      have hlt := hsup_lt i
      omega
    let w : ℕ → ℝ := WellFounded.fix Nat.lt_wfRel.wf fun j rec ↦
      ((j : ℝ) - ∑ i ∈ Finset.range j,
        (if h : i < j then rec i h else 0) * xseq j (nseq i)) / xseq j (nseq j)
    have hw_eq : ∀ j : ℕ,
        w j = ((j : ℝ) - ∑ i ∈ Finset.range j, w i * xseq j (nseq i)) / xseq j (nseq j) := by
      intro j
      change WellFounded.fix Nat.lt_wfRel.wf _ j = _
      rw [WellFounded.fix_eq]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [hi, w]
    let c : ℕ → ℝ := fun k ↦ if h : ∃ j, nseq j = k then w h.choose else 0
    have hc_nseq : ∀ j, c (nseq j) = w j := fun j ↦ by
      have hex : ∃ i, nseq i = nseq j := ⟨j, rfl⟩
      simp only [c, hex, ↓reduceDIte]
      exact congrArg w (hn_strict.injective hex.choose_spec)
    let φ : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ c
    have hφ_val : ∀ j : ℕ, φ (xseq j) = (j : ℝ) := by
      intro j
      have hsum : φ (xseq j) = ∑ k ∈ (xseq j).support, xseq j k * c k := by
        simp [φ, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      rw [hsum]
      let S_j : Finset ℕ := (Finset.range (j + 1)).image nseq
      have hsub_supp : ∀ k ∈ (xseq j).support, k ∉ S_j → xseq j k * c k = 0 := by
        intro k hk hkS
        have hck : c k = 0 := by
          by_cases hex : ∃ i, nseq i = k
          · obtain ⟨i, rfl⟩ := hex
            by_cases hij : i < j + 1
            · exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, rfl⟩) hkS
            · have hji : j < i := by omega
              exact absurd (hx_zero_gt hji) (Finsupp.mem_support_iff.mp hk)
          · simp [c, hex]
        simp [hck]
      have hzero_out : ∀ k ∈ S_j, k ∉ (xseq j).support → xseq j k * c k = 0 := by
        intro k _ hk
        simp [Finsupp.notMem_support_iff.mp hk]
      have hsum_eq : ∑ k ∈ (xseq j).support, xseq j k * c k = ∑ k ∈ S_j, xseq j k * c k :=
        (Finset.sum_subset_zero_on_sdiff (Finset.subset_union_left (s₂ := S_j))
          (fun k hk ↦
            hzero_out k ((Finset.mem_union.mp (Finset.mem_sdiff.mp hk).1).resolve_left
              (Finset.mem_sdiff.mp hk).2) (Finset.mem_sdiff.mp hk).2)
          (fun _ _ ↦ rfl)).trans
          (Finset.sum_subset_zero_on_sdiff (Finset.subset_union_right (s₁ := (xseq j).support))
            (fun k hk ↦
              hsub_supp k ((Finset.mem_union.mp (Finset.mem_sdiff.mp hk).1).resolve_right
                (Finset.mem_sdiff.mp hk).2) (Finset.mem_sdiff.mp hk).2)
            (fun _ _ ↦ rfl)).symm
      rw [hsum_eq, Finset.sum_image (fun a _ b _ hab ↦ hn_strict.injective hab)]
      simp_rw [hc_nseq, mul_comm (xseq j (nseq _)) (w _)]
      rw [Finset.sum_range_succ, hw_eq j, div_mul_cancel₀ _ (hx_ne j), add_sub_cancel]
    obtain ⟨C, hC_nonneg, hC⟩ := finSupp_linear_bounded_on hA φ
    let j : ℕ := Nat.ceil C + 1
    have hle := hC (xseq j) (hx_mem j)
    rw [hφ_val j, abs_of_nonneg (Nat.cast_nonneg j)] at hle
    have hgt : C < (j : ℝ) := by
      have hc : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have hj : (j : ℝ) = (Nat.ceil C : ℝ) + 1 := by simp [j]
      linarith
    linarith
  obtain ⟨m, hA_sub⟩ := hsub_ex
  refine ⟨m, hA_sub, ?_⟩
  have hcoord : ∀ i : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, |x (i : ℕ)| ≤ C := fun i ↦
    finSupp_linear_bounded_on hA (Finsupp.lapply (i : ℕ))
  choose C hC_nonneg hC using hcoord
  let M : ℝ := ∑ i : Fin m, C i
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hC_nonneg i
  let _ := finSuppStepNormedAddCommGroup m
  let _ := finSuppStepNormedSpace m
  refine (NormedSpace.isVonNBounded_closedBall ℝ (finSuppStep m) M).subset fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖finSuppStepEquiv m y‖ ≤ M
  refine (pi_norm_le_iff_of_nonneg hM_nonneg).mpr fun i ↦ ?_
  have hi_le : C i ≤ M := Finset.single_le_sum (fun j _ ↦ hC_nonneg j) (Finset.mem_univ i)
  exact (hC i (y : ℕ →₀ ℝ) hy).trans hi_le

private lemma not_module_finite_finsupp_nat_real : ¬ Module.Finite ℝ (ℕ →₀ ℝ) := by
  intro hfin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := ℕ →₀ ℝ)
  let N : ℕ := (s.biUnion Finsupp.support).sup id + 1
  have hzero : ∀ f ∈ Submodule.span ℝ (s : Set (ℕ →₀ ℝ)), f N = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      by_contra hne
      have hmem : N ∈ s.biUnion Finsupp.support :=
        Finset.mem_biUnion.mpr ⟨x, hx, Finsupp.mem_support_iff.mpr hne⟩
      have hle : N ≤ (s.biUnion Finsupp.support).sup id := Finset.le_sup (f := id) hmem
      omega
    | zero => rfl
    | add x y _ _ ihx ihy => simp [ihx, ihy]
    | smul a x _ ihx => simp [ihx]
  have h1 : Finsupp.single N (1 : ℝ) ∈ Submodule.span ℝ (s : Set (ℕ →₀ ℝ)) := by
    rw [hs]; trivial
  have h0 := hzero _ h1
  simp at h0

/-- **Non-vacuity witness for Theorem 1**: The infinite-dimensional strict LF-space
$\mathbb{R}^{(\mathbb{N})} = \bigcup_{n \in \mathbb{N}} \mathbb{R}^n$ (`ℕ →₀ ℝ`) with its strictly
increasing sequence of finite-dimensional normed steps `S n < S (n + 1)` and continuous inclusions
satisfies every hypothesis and conclusion of Theorem 1 (and is genuinely infinite-dimensional). -/
theorem theorem1_nonvacuous :
    ¬ Module.Finite ℝ (ℕ →₀ ℝ) ∧
      ∃ (S : ℕ → Submodule ℝ (ℕ →₀ ℝ)) (τ : ∀ n, TopologicalSpace (S n))
        (hlt : ∀ n, S n < S (n + 1)),
        (∀ n, @Continuous (S n) (S (n + 1)) (τ n) (τ (n + 1))
          (Submodule.inclusion (hlt n).le)) ∧
        (∀ n, @IsTopologicalAddGroup (S n) (τ n) _) ∧
        (∀ n, @ContinuousSMul ℝ (S n) _ _ (τ n)) ∧
        (∀ n, @LocallyConvexSpace ℝ (S n) _ _ _ _ (τ n)) ∧
        (∀ n, @T2Space (S n) (τ n)) ∧
        ((⋃ n : ℕ, (S n : Set (ℕ →₀ ℝ))) = univ) ∧
        (∀ n, @LocallyConvex.StrictlyWebbedSpace ℝ (S n) _ _ _ _ (τ n)) ∧
        (∀ n, @IsQuasiLocallyBaire ℝ (S n) _ _ _ _ _ (τ n)) ∧
        IsRegular ℝ S τ ∧
        @T2Space (ℕ →₀ ℝ) (indlimTopology S τ) ∧
        @IsLocallyBaire ℝ (ℕ →₀ ℝ) _ _ _ _ _ (indlimTopology S τ) ∧
        @IsQuasiLocallyBaire ℝ (ℕ →₀ ℝ) _ _ _ _ _ (indlimTopology S τ) := by
  have hadd : ∀ n, @IsTopologicalAddGroup (finSuppStep n) (finSuppStepTop n) _ := fun n ↦ by
    let _ := finSuppStepNormedAddCommGroup n; infer_instance
  have hsmul : ∀ n, @ContinuousSMul ℝ (finSuppStep n) _ _ (finSuppStepTop n) := fun n ↦ by
    let _ := finSuppStepNormedAddCommGroup n
    let _ := finSuppStepNormedSpace n
    infer_instance
  have hlc : ∀ n, @LocallyConvexSpace ℝ (finSuppStep n) _ _ _ _ (finSuppStepTop n) := fun n ↦ by
    let _ := finSuppStepNormedAddCommGroup n
    let _ := finSuppStepNormedSpace n
    infer_instance
  have ht2 : ∀ n, @T2Space (finSuppStep n) (finSuppStepTop n) := fun n ↦ by
    let _ := finSuppStepNormedAddCommGroup n; infer_instance
  have hcont_inc : ∀ n, @Continuous (finSuppStep n) (finSuppStep (n + 1))
      (finSuppStepTop n) (finSuppStepTop (n + 1))
      (Submodule.inclusion (finSuppStep_lt_succ n).le) := fun n ↦ by
    let _ := finSuppStepNormedAddCommGroup n
    let _ := finSuppStepNormedSpace n
    have _ := finSuppStep_finite n
    let _ := finSuppStepNormedAddCommGroup (n + 1)
    let _ := finSuppStepNormedSpace (n + 1)
    exact (Submodule.inclusion (finSuppStep_lt_succ n).le).continuous_of_finiteDimensional
  obtain ⟨ht2_ind, hlb_ind⟩ := theorem1_b finSuppStep finSuppStepTop
    hadd hsmul hlc ht2 finSuppStep_strictlyWebbed finSuppStep_isQuasiLocallyBaire
    finSuppStep_isRegular
  have hqlb_ind :
      @IsQuasiLocallyBaire ℝ (ℕ →₀ ℝ) _ _ _ _ _ (indlimTopology finSuppStep finSuppStepTop) := by
    let _ : TopologicalSpace (ℕ →₀ ℝ) := indlimTopology finSuppStep finSuppStepTop
    have _ : IsTopologicalAddGroup (ℕ →₀ ℝ) :=
      indlimTopology_isTopologicalAddGroup finSuppStep finSuppStepTop
    have _ : ContinuousSMul ℝ (ℕ →₀ ℝ) :=
      indlimTopology_continuousSMul finSuppStep finSuppStepTop hsmul
    have _ : LocallyConvexSpace ℝ (ℕ →₀ ℝ) :=
      indlimTopology_locallyConvexSpace finSuppStep finSuppStepTop
    have _ : T2Space (ℕ →₀ ℝ) := ht2_ind
    exact hlb_ind.isQuasiLocallyBaire
  exact ⟨not_module_finite_finsupp_nat_real, finSuppStep, finSuppStepTop,
    finSuppStep_lt_succ, hcont_inc, hadd, hsmul, hlc, ht2, finSuppStep_iUnion_eq_univ,
    finSuppStep_strictlyWebbed, finSuppStep_isQuasiLocallyBaire, finSuppStep_isRegular,
    ht2_ind, hlb_ind, hqlb_ind⟩

end NonVacuityWitness

end Papers.arxiv_2105_06358
