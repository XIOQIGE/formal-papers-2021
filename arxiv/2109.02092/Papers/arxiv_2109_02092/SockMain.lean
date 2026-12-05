module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Dahmen, Gábor Lukács, "Long colimits
   of topological groups IV: Spaces with socks", arXiv:2109.02092,
   https://arxiv.org/abs/2109.02092. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02092.Defs
public import PaperLib.Topology.Cardinal.CompactWeight
public import PaperLib.Topology.Homeomorph.CompactSupportTopology

import PaperLib.Topology.Homeomorph.CompactOpen
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Homeomorphism Groups of Spaces with $\kappa$-Socks

This module proves the main structural theorems of Dahmen and Lukács (`arXiv:2109.02092`,
Section 3) for the compactly supported homeomorphism group of a Tychonoff space admitting a
$\kappa$-sock, formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `socks_lemma_tightness` and `socks_lemma_tightness'`: the tightness bound
  $t(C(C, K)) \le w_{\aleph_0}(K)$ for a compact space $C$ and compact Hausdorff space $K$.
- `tightness_withCompactSupportStoneCech_of_kappaSock`: $\kappa$-tightness of
  `Homeomorph.WithCompactSupportStoneCech X` whenever $X$ is Tychonoff, admits a $\kappa$-sock
  with $\aleph_0 \le \kappa$, and satisfies $kw(X) \le \kappa$.
- `main_thm_sock_of_kappaSock` and `main_thm_sock`: every Tychonoff space $X$ admitting a
  $\kappa$-sock ($\aleph_0 \le \kappa$) with $kw(X) \le \kappa$ has the Compactly Supported
  Homeomorphism Property (`TopologicalSpace.HasCSHP X`) and $\kappa$-tightness of
  `Homeomorph.compactSupportStoneCechTopology X`.

Note on local compactness: `socks.tex:339-343, 878-882` states `[LocallyCompactSpace X]`, which is
never used in the proof (nor in Stone--Čech functoriality, compact uniformity bases, or the
directed colimit coincidence criterion) and is omitted here, yielding a strictly stronger theorem.

## Source correspondence

- `socks.tex`:
  - `socks:lemma:tightness` (`socks.tex:848-870`): `socks_lemma_tightness`,
    `socks_lemma_tightness'`.
  - `main:thm:sock` (`socks.tex:339-343, 878-1009`):
    `tightness_withCompactSupportStoneCech_of_kappaSock`, `main_thm_sock_of_kappaSock`,
    `main_thm_sock`.
-/

public section

open Cardinal Filter Set TopologicalSpace Topology Homeomorph
open scoped Uniformity

namespace Papers.arxiv_2109_02092

universe u v

/-- Tightness bound for compact-open function spaces: for a compact space $C$ and a compact
Hausdorff space $K$, $t(C(C, K)) \le \mathrm{lift}(w_{\aleph_0}(K))$. -/
theorem socks_lemma_tightness (C : Type u) (K : Type v) [TopologicalSpace C] [CompactSpace C]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    topologicalTightness C(C, K) ≤ Cardinal.lift.{u, v} (engelkingWeight K) :=
  ContinuousMap.topologicalTightness_le_engelkingWeight_of_compactSpace C K

/-- Same-universe tightness bound for compact-open function spaces: for a compact space $C$ and
a compact Hausdorff space $K$ in the same universe, $t(C(C, K)) \le w_{\aleph_0}(K)$. -/
theorem socks_lemma_tightness' (C K : Type u) [TopologicalSpace C] [CompactSpace C]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    topologicalTightness C(C, K) ≤ engelkingWeight K :=
  ContinuousMap.topologicalTightness_le_engelkingWeight_of_compactSpace' C K

private theorem exists_subset_card_le_one_mem_closure {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [T35Space X] {I : Type v} [PartialOrder I]
    (hκ : Cardinal.aleph0 ≤ κ) (p : KappaSock κ X I) (hkw : compactWeight X ≤ κ)
    {A : Set (WithCompactSupportStoneCech X)}
    (h1 : (1 : WithCompactSupportStoneCech X) ∈ closure A) :
    ∃ D : Set (WithCompactSupportStoneCech X),
      D ⊆ A ∧ #D ≤ κ ∧ (1 : WithCompactSupportStoneCech X) ∈ closure D := by
  let G := WithCompactSupportStoneCech X
  let K : I → Set X := p.compactSet
  have hKc : ∀ α : I, IsCompact (K α) := fun α ↦ p.isCompact_compactSet α
  have hcompact : ∀ α : I, CompactSpace ↥(K α) := fun α ↦
    isCompact_iff_compactSpace.mp (hKc α)
  let pSub : ∀ α : I, C(X, ↥(K α)) := fun α ↦
    codRestrictMap (p.toFun α) (K α) (fun x ↦ p.apply_mem_compactSet_of_le le_rfl x)
  let βp : ∀ α : I, C(StoneCech X, ↥(K α)) := fun α ↦
    ⟨stoneCechExtend (pSub α).continuous, continuous_stoneCechExtend (pSub α).continuous⟩
  have hβp_unit : ∀ (α : I) (x : X),
      (βp α (stoneCechUnit x) : X) = p.toFun α x := fun α x ↦ by
    change ((stoneCechExtend (pSub α).continuous (stoneCechUnit x) : ↥(K α)) : X) = _
    rw [stoneCechExtend_stoneCechUnit]
    exact codRestrictMap_apply (p.toFun α) (K α) _ x
  let Phi : ∀ α : I, G → C(StoneCech X, ↥(K α)) := fun α h ↦
    (βp α).comp (stoneCechCompactSupportHom h.ofTopology).toContinuousMap
  have hPhi_cont : ∀ α : I, Continuous (Phi α) := fun α ↦ by
    have hof := WithTopology.continuous_ofTopology (compactSupportStoneCechTopology X)
    have hsc : @Continuous (compactSupportSubgroup X) (StoneCech X ≃ₜ StoneCech X)
        (compactSupportStoneCechTopology X) _ stoneCechCompactSupportHom := by
      let _ : TopologicalSpace (compactSupportSubgroup X) := compactSupportStoneCechTopology X
      exact isInducing_stoneCechCompactSupportHom.continuous
    have hcomp : Continuous (fun h : G ↦
        (stoneCechCompactSupportHom h.ofTopology).toContinuousMap) :=
      Homeomorph.continuous_toContinuousMap.comp
        (@Continuous.comp G (compactSupportSubgroup X) (StoneCech X ≃ₜ StoneCech X)
          _ (compactSupportStoneCechTopology X) _ _ _ hsc hof)
    exact (ContinuousMap.continuous_postcomp (βp α)).comp hcomp
  have hPhi_one : ∀ α : I, Phi α 1 = βp α := fun α ↦ by
    ext z
    simp only [Phi, ContinuousMap.comp_apply, ofTopology_one_withCompactSupportStoneCech,
      map_one, toContinuousMap_apply, Homeomorph.one_apply]
  have htight_E : ∀ α : I, ∃ E : Set G,
      E ⊆ A ∧ #E ≤ κ ∧ βp α ∈ closure (Phi α '' E) := by
    intro α
    have hmem : βp α ∈ closure (Phi α '' A) := by
      rw [← hPhi_one α]
      exact image_closure_subset_closure_image (hPhi_cont α) (mem_image_of_mem (Phi α) h1)
    have : CompactSpace ↥(K α) := hcompact α
    have htight_C : topologicalTightness C(StoneCech X, ↥(K α)) ≤ κ :=
      (socks_lemma_tightness' (StoneCech X) ↥(K α)).trans
        ((engelkingWeight_le_compactWeight_of_isCompact (hKc α)).trans hkw)
    obtain ⟨B, hBA, hBcard, hβB⟩ := topologicalTightness_le_iff.mp htight_C hmem
    have hpick : ∀ b : B, ∃ a : G, a ∈ A ∧ Phi α a = b.1 := fun b ↦
      hBA b.2
    choose pick hpickA hpickEq using hpick
    refine ⟨Set.range pick, ?_, ?_, ?_⟩
    · rintro _ ⟨b, rfl⟩
      exact hpickA b
    · exact Cardinal.mk_range_le.trans hBcard
    · have himg : Phi α '' Set.range pick = B := by
        ext y
        constructor
        · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
          rw [hpickEq b]
          exact b.2
        · intro hyB
          exact ⟨pick ⟨y, hyB⟩, ⟨⟨y, hyB⟩, rfl⟩, hpickEq ⟨y, hyB⟩⟩
      rwa [himg]
  let State := { q : Set G × I //
    q.1 ⊆ A ∧ #q.1 ≤ κ ∧ βp q.2 ∈ closure (Phi q.2 '' q.1) }
  obtain ⟨α₀⟩ := p.isKappaLong.nonempty
  obtain ⟨E₀, hE₀A, hE₀card, hE₀cl⟩ := htight_E α₀
  let s₀ : State := ⟨(E₀, α₀), hE₀A, hE₀card, hE₀cl⟩
  have hstep : ∀ s : State, ∃ s' : State,
      s.1.2 ≤ s'.1.2 ∧
        ∀ f ∈ s.1.1, f.ofTopology.1 ∈ rigidStabilizer (K s'.1.2) := by
    intro s
    let Dm : Set G := s.1.1
    let αm : I := s.1.2
    have hDm_sub : Dm ⊆ A := s.2.1
    have hDm_card : #Dm ≤ κ := s.2.2.1
    have hsupp : ∀ f : Dm, ∃ αf : I,
        f.1.ofTopology.1.topologicalSupport ⊆ K αf := fun f ↦ by
      obtain ⟨αf, hαf⟩ := p.cofinal_compacts _
        (hasCompactTopologicalSupport_iff.mp (mem_compactSupportSubgroup_iff.mp f.1.ofTopology.2))
      exact ⟨αf, by simpa only [K, p.compactSet_def] using hαf⟩
    choose αf hαf using hsupp
    let S : Set I := insert αm (Set.range αf)
    have hS_card : Cardinal.lift.{u, v} #S ≤ Cardinal.lift.{v, u} κ := by
      let g : Option Dm → S := fun
        | none => ⟨αm, mem_insert _ _⟩
        | some f => ⟨αf f, mem_insert_of_mem _ (mem_range_self f)⟩
      have hg_surj : Function.Surjective g := by
        rintro ⟨i, rfl | ⟨f, rfl⟩⟩
        · exact ⟨none, rfl⟩
        · exact ⟨some f, rfl⟩
      have hcard_opt : Cardinal.lift.{u, v} #S ≤ Cardinal.lift.{v, u} #(Option Dm) :=
        Cardinal.lift_mk_le_lift_mk_of_injective (Function.injective_surjInv hg_surj)
      have hopt_le : #(Option Dm) ≤ κ := by
        rw [Cardinal.mk_option]
        exact Cardinal.add_le_of_le hκ hDm_card (Cardinal.one_le_aleph0.trans hκ)
      exact hcard_opt.trans (Cardinal.lift_le.{v, u}.mpr hopt_le)
    obtain ⟨α', hα'⟩ := p.isKappaLong S hS_card
    have hαm_le : αm ≤ α' := hα' (mem_insert _ _)
    obtain ⟨E', hE'A, hE'card, hE'cl⟩ := htight_E α'
    have hD'_sub : Dm ∪ E' ⊆ A := Set.union_subset hDm_sub hE'A
    have hD'_card : #((Dm ∪ E' : Set G)) ≤ κ :=
      (Cardinal.mk_union_le Dm E').trans (Cardinal.add_le_of_le hκ hDm_card hE'card)
    have hD'_cl : βp α' ∈ closure (Phi α' '' (Dm ∪ E')) :=
      closure_mono (Set.image_mono Set.subset_union_right) hE'cl
    refine ⟨⟨(Dm ∪ E', α'), hD'_sub, hD'_card, hD'_cl⟩, hαm_le, fun f hf ↦ ?_⟩
    have hsub : f.ofTopology.1.topologicalSupport ⊆ K α' :=
      (hαf ⟨f, hf⟩).trans (p.compactSet_mono (hα' (mem_insert_of_mem _ (mem_range_self _))))
    exact (topologicalSupport_subset_iff_mem_rigidStabilizer (hKc α').isClosed).mp hsub
  let stepFn : State → State := fun s ↦ Classical.choose (hstep s)
  let seq : ℕ → State := Nat.rec s₀ (fun _ s ↦ stepFn s)
  let D_seq : ℕ → Set G := fun m ↦ (seq m).1.1
  let α : ℕ → I := fun m ↦ (seq m).1.2
  have hα_mono : Monotone α := monotone_nat_of_le_succ fun m ↦
    (Classical.choose_spec (hstep (seq m))).1
  have hD_rist : ∀ (m : ℕ) (f : G), f ∈ D_seq m →
      f.ofTopology.1 ∈ rigidStabilizer (K (α (m + 1))) := fun m f hf ↦
    (Classical.choose_spec (hstep (seq m))).2 f hf
  let D : Set G := ⋃ m : ℕ, D_seq m
  refine ⟨D, Set.iUnion_subset fun m ↦ (seq m).2.1, ?_, ?_⟩
  · let π : (Σ m : ℕ, D_seq m) → D := fun q ↦ ⟨q.2.1, mem_iUnion.mpr ⟨q.1, q.2.2⟩⟩
    have hπ_surj : Function.Surjective π := by
      rintro ⟨f, hf⟩
      obtain ⟨m, hfm⟩ := mem_iUnion.mp hf
      exact ⟨⟨m, ⟨f, hfm⟩⟩, rfl⟩
    calc
      #D ≤ #(Σ m : ℕ, D_seq m) := Cardinal.mk_le_of_surjective hπ_surj
      _ = Cardinal.sum (fun m : ℕ ↦ #(D_seq m)) := Cardinal.mk_sigma (fun m : ℕ ↦ ↥(D_seq m))
      _ ≤ Cardinal.sum (fun _ : ℕ ↦ κ) := Cardinal.sum_le_sum _ _ fun m ↦ (seq m).2.2.1
      _ = Cardinal.lift.{u, 0} #ℕ * Cardinal.lift.{0, u} κ := Cardinal.sum_const ℕ κ
      _ = Cardinal.aleph0 * κ := by
        rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
      _ = κ := Cardinal.mul_eq_right hκ hκ Cardinal.aleph0_ne_zero
  · obtain ⟨γ, hγ⟩ := p.isOmegaCpo α hα_mono
    let ι : G → C(StoneCech X, StoneCech X) := fun h ↦
      (stoneCechCompactSupportHom h.ofTopology).toContinuousMap
    have hι_ind : IsInducing ι := by
      have hof : @IsInducing G (compactSupportSubgroup X) _
          (compactSupportStoneCechTopology X) WithTopology.ofTopology := by
        refine @IsInducing.mk G (compactSupportSubgroup X) _
            (compactSupportStoneCechTopology X) _ ?_
        rw [WithTopology.topology_eq_coinduced]
        exact congrFun (WithTopology.equiv _ _).coinduced_symm _
      have hind_cm : IsInducing (Homeomorph.toContinuousMap :
          (StoneCech X ≃ₜ StoneCech X) → C(StoneCech X, StoneCech X)) := by
        rw [show (Homeomorph.instTopologicalSpace :
            TopologicalSpace (StoneCech X ≃ₜ StoneCech X)) = forwardCompactOpen from
          bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2]
        exact isInducing_toContinuousMap_forwardCompactOpen
      have hcomp_ind : @IsInducing (compactSupportSubgroup X) C(StoneCech X, StoneCech X)
          (compactSupportStoneCechTopology X) _
          (Homeomorph.toContinuousMap ∘ stoneCechCompactSupportHom) := by
        let _ : TopologicalSpace (compactSupportSubgroup X) :=
          compactSupportStoneCechTopology X
        exact hind_cm.comp isInducing_stoneCechCompactSupportHom
      change IsInducing ((Homeomorph.toContinuousMap ∘ stoneCechCompactSupportHom) ∘
        WithTopology.ofTopology)
      let _ : TopologicalSpace (compactSupportSubgroup X) :=
        compactSupportStoneCechTopology X
      exact hcomp_ind.comp hof
    rw [hι_ind.closure_eq_preimage_closure_image, mem_preimage]
    have hι_one : ι 1 = ContinuousMap.id (StoneCech X) := by
      ext z
      simp only [ι, ofTopology_one_withCompactSupportStoneCech, map_one,
        toContinuousMap_apply, Homeomorph.one_apply, ContinuousMap.id_apply]
    rw [hι_one]
    let : UniformSpace (StoneCech X) := uniformSpaceOfCompactR1
    let : UniformSpace C(StoneCech X, StoneCech X) :=
      ContinuousMap.compactConvergenceUniformSpace
    rw [mem_closure_iff_nhds_basis (nhds_basis_uniformity
      ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact)]
    intro U hU
    obtain ⟨W₁, hW₁, hW₁U⟩ := comp_mem_uniformity_sets hU
    obtain ⟨W₂, hW₂, hW₂W₁⟩ := comp_mem_uniformity_sets hW₁
    let W₀ := W₁ ∩ W₂
    have hW₀ : W₀ ∈ 𝓤 (StoneCech X) := inter_mem hW₁ hW₂
    let W := W₀ ∩ Prod.swap ⁻¹' W₀
    have hW : W ∈ 𝓤 (StoneCech X) := inter_mem hW₀ (symm_le_uniformity hW₀)
    have hW_symm : ∀ {a b : StoneCech X}, (a, b) ∈ W → (b, a) ∈ W := by
      intro a b hab
      exact ⟨hab.2, hab.1⟩
    have hW_triple : ∀ {a b c d : StoneCech X},
        (a, b) ∈ W → (b, c) ∈ W → (c, d) ∈ W → (a, d) ∈ U := by
      intro a b c d hab hbc hcd
      have hac : (a, c) ∈ W₁ := hW₂W₁ ⟨b, hab.1.2, hbc.1.2⟩
      exact hW₁U ⟨c, hac, hcd.1.1⟩
    have htend : Tendsto
        (fun k ↦ (⟨stoneCechUnit, continuous_stoneCechUnit⟩ :
          C(X, StoneCech X)).comp (p.toFun (α k)))
        atTop
        (𝓝 ((⟨stoneCechUnit, continuous_stoneCechUnit⟩ :
          C(X, StoneCech X)).comp (p.toFun γ))) :=
      (ContinuousMap.continuous_postcomp _).continuousAt.tendsto.comp
        (p.tendsto_isLUB α hα_mono γ hγ)
    have htend_unif :=
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp htend)
        (K γ) (hKc γ) W hW
    obtain ⟨m, hm⟩ := eventually_atTop.mp htend_unif
    have hEq1 : ∀ x ∈ K γ,
        (stoneCechUnit (p.toFun (α m) x), stoneCechUnit x) ∈ W := by
      intro x hx
      have hmx := hm m le_rfl x hx
      dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hmx
      rw [p.apply_eq_self_of_mem_compactSet hx] at hmx
      exact hW_symm hmx
    have : CompactSpace ↥(K (α m)) := hcompact (α m)
    let : UniformSpace ↥(K (α m)) := uniformSpaceOfCompactR1
    let : UniformSpace C(StoneCech X, ↥(K (α m))) :=
      ContinuousMap.compactConvergenceUniformSpace
    let j : ↥(K (α m)) → StoneCech X := fun y ↦ stoneCechUnit y.1
    have hj_cont : Continuous j := continuous_stoneCechUnit.comp continuous_subtype_val
    have hj_unif : UniformContinuous j := CompactSpace.uniformContinuous_of_continuous hj_cont
    let W' : Set (↥(K (α m)) × ↥(K (α m))) := (Prod.map j j) ⁻¹' W
    have hW' : W' ∈ 𝓤 ↥(K (α m)) := hj_unif hW
    have hcl_m : βp (α m) ∈ closure (Phi (α m) '' D_seq m) := (seq m).2.2.2
    rw [mem_closure_iff_nhds_basis (nhds_basis_uniformity
      ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact)] at hcl_m
    obtain ⟨_, ⟨f, hfDm, rfl⟩, hW'f⟩ := hcl_m W' hW'
    have hEq2 : ∀ x : X,
        (stoneCechUnit (p.toFun (α m) (f.ofTopology.1 x)),
          stoneCechUnit (p.toFun (α m) x)) ∈ W := by
      intro x
      have hz := hW'f (stoneCechUnit x)
      dsimp only at hz
      change (j (Phi (α m) f (stoneCechUnit x)),
        j (βp (α m) (stoneCechUnit x))) ∈ W at hz
      have hl : j (Phi (α m) f (stoneCechUnit x)) =
          stoneCechUnit (p.toFun (α m) (f.ofTopology.1 x)) := by
        simp only [j, Phi, ContinuousMap.comp_apply, toContinuousMap_apply,
          stoneCechCompactSupportHom_apply, stoneCechCongr_stoneCechUnit]
        rw [hβp_unit (α m) (f.ofTopology.1 x)]
      have hr : j (βp (α m) (stoneCechUnit x)) =
          stoneCechUnit (p.toFun (α m) x) := by
        change stoneCechUnit (βp (α m) (stoneCechUnit x) : X) = _
        rw [hβp_unit (α m) x]
      rwa [hl, hr] at hz
    have hf_rist : f.ofTopology.1 ∈ rigidStabilizer (K γ) :=
      rigidStabilizer_mono (p.compactSet_mono (hγ.1 ⟨m + 1, rfl⟩)) (hD_rist m f hfDm)
    refine ⟨ι f, ⟨f, mem_iUnion.mpr ⟨m, hfDm⟩, rfl⟩, fun z ↦ ?_⟩
    simp only [ι, toContinuousMap_apply, stoneCechCompactSupportHom_apply, ContinuousMap.id_apply]
    by_cases hz : z ∈ stoneCechUnit '' K γ
    · obtain ⟨x, hxK, rfl⟩ := hz
      have hfxK : f.ofTopology.1 x ∈ K γ := by
        rw [← image_eq_self_of_mem_rigidStabilizer hf_rist]
        exact mem_image_of_mem f.ofTopology.1 hxK
      rw [stoneCechCongr_stoneCechUnit]
      exact hW_triple
        (hW_symm (hEq1 (f.ofTopology.1 x) hfxK))
        (hEq2 x)
        (hEq1 x hxK)
    · rw [stoneCechCongr_eq_self_of_mem_rigidStabilizer (hKc γ) hf_rist hz]
      exact refl_mem_uniformity hU

/-- The topological group `Homeomorph.WithCompactSupportStoneCech X` is $\kappa$-tight whenever
$X$ is a Tychonoff space admitting a $\kappa$-sock ($\aleph_0 \le \kappa$) with
$kw(X) \le \kappa$. -/
theorem tightness_withCompactSupportStoneCech_of_kappaSock {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [T35Space X] {I : Type v} [PartialOrder I]
    (hκ : Cardinal.aleph0 ≤ κ) (p : KappaSock κ X I) (hkw : compactWeight X ≤ κ) :
    topologicalTightness (WithCompactSupportStoneCech X) ≤ κ := by
  rw [topologicalTightness_le_iff]
  intro A g hg
  let L_inv : WithCompactSupportStoneCech X ≃ₜ WithCompactSupportStoneCech X :=
    Homeomorph.mulLeft g⁻¹
  let A₀ : Set (WithCompactSupportStoneCech X) := L_inv '' A
  have h1 : (1 : WithCompactSupportStoneCech X) ∈ closure A₀ := by
    have hmem : L_inv g ∈ L_inv '' closure A := mem_image_of_mem L_inv hg
    have h1eq : L_inv g = 1 := inv_mul_cancel g
    rw [h1eq, L_inv.image_closure A] at hmem
    exact hmem
  obtain ⟨D₀, hD₀A₀, hD₀card, h1D₀⟩ :=
    exists_subset_card_le_one_mem_closure hκ p hkw h1
  let L : WithCompactSupportStoneCech X ≃ₜ WithCompactSupportStoneCech X :=
    Homeomorph.mulLeft g
  refine ⟨L '' D₀, ?_, Cardinal.mk_image_le.trans hD₀card, ?_⟩
  · rintro _ ⟨y, hyD₀, rfl⟩
    obtain ⟨a, haA, rfl⟩ := hD₀A₀ hyD₀
    change g * (g⁻¹ * a) ∈ A
    simpa [mul_inv_cancel_left] using haA
  · have hmem : L 1 ∈ L '' closure D₀ := mem_image_of_mem L h1D₀
    have hgeq : L 1 = g := mul_one g
    rwa [hgeq, L.image_closure D₀] at hmem

private theorem topologicalTightness_compactSupportStoneCech_le_of_with {X : Type u}
    [TopologicalSpace X] {κ : Cardinal.{u}}
    (h : topologicalTightness (WithCompactSupportStoneCech X) ≤ κ) :
    @topologicalTightness (compactSupportSubgroup X)
      (compactSupportStoneCechTopology X) ≤ κ := by
  let τ := compactSupportStoneCechTopology X
  rw [@topologicalTightness_le_iff (compactSupportSubgroup X) τ κ]
  intro A g hg
  let A' : Set (WithCompactSupportStoneCech X) := WithTopology.ofTopology ⁻¹' A
  let g' : WithCompactSupportStoneCech X := WithTopology.toTopology τ g
  have hg' : g' ∈ closure A' := by
    rw [mem_closure_iff]
    intro V hV hg'V
    have hUopen : IsOpen[τ] (WithTopology.toTopology τ ⁻¹' V) :=
      (WithTopology.isOpen_iff τ).mp hV
    obtain ⟨z, hzU, hzA⟩ := (@mem_closure_iff (compactSupportSubgroup X) τ g A).mp hg
      (WithTopology.toTopology τ ⁻¹' V) hUopen hg'V
    exact ⟨WithTopology.toTopology τ z, hzU, hzA⟩
  obtain ⟨B', hB'A', hB'card, hg'B'⟩ := topologicalTightness_le_iff.mp h hg'
  let B : Set (compactSupportSubgroup X) := WithTopology.ofTopology '' B'
  refine ⟨B, ?_, Cardinal.mk_image_le.trans hB'card, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact hB'A' hb
  · rw [@mem_closure_iff (compactSupportSubgroup X) τ g B]
    intro U hU hgU
    let V : Set (WithCompactSupportStoneCech X) := WithTopology.ofTopology ⁻¹' U
    have hVopen : IsOpen V :=
      (WithTopology.isOpen_iff τ).mpr (by
        simpa [V, WithTopology.toTopology_ofTopology, preimage_preimage] using hU)
    have hg'V : g' ∈ V := hgU
    obtain ⟨y, hyV, hyB'⟩ := mem_closure_iff.mp hg'B' V hVopen hg'V
    exact ⟨y.ofTopology, hyV, y, hyB', rfl⟩

/-- If a Tychonoff space $X$ admits a $\kappa$-sock with $\aleph_0 \le \kappa$ and
$kw(X) \le \kappa$, then $X$ has the Compactly Supported Homeomorphism Property
(`TopologicalSpace.HasCSHP X`) and `Homeomorph.compactSupportStoneCechTopology X` is
$\kappa$-tight. -/
theorem main_thm_sock_of_kappaSock {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    [T35Space X] {I : Type v} [PartialOrder I] (hκ : Cardinal.aleph0 ≤ κ)
    (p : KappaSock κ X I) (hkw : compactWeight X ≤ κ) :
    HasCSHP X ∧ @topologicalTightness _ (compactSupportStoneCechTopology X) ≤ κ := by
  have htight : @topologicalTightness _ (compactSupportStoneCechTopology X) ≤ κ :=
    topologicalTightness_compactSupportStoneCech_le_of_with
      (tightness_withCompactSupportStoneCech_of_kappaSock hκ p hkw)
  exact ⟨hasCSHP_of_compacts_long_of_tightness hκ
    (fun C hC ↦ p.isKappaLong_compacts C (Cardinal.lift_le.mpr hC)) htight, htight⟩

/-- If a Tychonoff space $X$ has a $\kappa$-sock ($\aleph_0 \le \kappa$) and $kw(X) \le \kappa$,
then $X$ has the Compactly Supported Homeomorphism Property (`TopologicalSpace.HasCSHP X`) and
`Homeomorph.compactSupportStoneCechTopology X` is $\kappa$-tight. -/
theorem main_thm_sock {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] [T35Space X]
    (hκ : Cardinal.aleph0 ≤ κ) (hsock : HasKappaSock κ X) (hkw : compactWeight X ≤ κ) :
    HasCSHP X ∧ @topologicalTightness _ (compactSupportStoneCechTopology X) ≤ κ := by
  rcases hasKappaSock_iff.mp hsock with ⟨I, _, ⟨p⟩⟩
  exact main_thm_sock_of_kappaSock hκ p hkw

end Papers.arxiv_2109_02092
