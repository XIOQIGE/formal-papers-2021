module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09047.LinearSep

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Section 3: Sharpness Counterexample for Theorem 3 (`arXiv:2105.09047`)

This module constructs a concrete `k = 4, d = 5` counterexample showing that the bound
`min (m_F (k - 1) - k) (d - k + 1)` stated in Theorem 3 (`thm:Helly`, `main.tex:284-287`) of
*Obstructing Classification via Projection* (`arXiv:2105.09047`) requires the monotonicity
condition `∀ j ≤ k - 1, m_F j - j - 1 ≤ m_F (k - 1) - k` (proved in `GeneralizedSep.lean`).

## Main results

- `thm_helly_counterexample`: exhibits a well-behaved separation predicate `F` with exact Helly
  number `m_F(3) = 4` (so `m_F(k - 1) - k = 0`), a 16-point set `P ⊆ ℝ^5` in general position with
  all `2^4 = 16` labels and 4 strictly separating hyperplanes `H`, such that `F(P_-, P_+)` holds
  initially (so `0` projections do not suffice) while `1` separation-preserving projection
  eliminates `F(P_-, P_+)`.
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset

section HellyCounterexample

/-- Segment-crossing predicate: `F(P, Q)` holds iff no segment between two points of `P` intersects
any segment between two points of `Q`. -/
private def segDisjointPred : SepPred :=
  fun {d} P Q ↦
    ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      Disjoint (convexHull ℝ ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin d))))
        (convexHull ℝ ({q₁, q₂} : Set (EuclideanSpace ℝ (Fin d))))

private lemma segDisjointPred_wellBehaved : IsWellBehaved segDisjointPred where
  proj_preserved := by
    intro d P Q w _ hnot hproj
    apply hnot
    intro p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂
    have hd := hproj (projAlong w p₁) ⟨p₁, hp₁, rfl⟩ (projAlong w p₂) ⟨p₂, hp₂, rfl⟩
      (projAlong w q₁) ⟨q₁, hq₁, rfl⟩ (projAlong w q₂) ⟨q₂, hq₂, rfl⟩
    rw [Set.disjoint_left] at hd ⊢
    intro x hxP hxQ
    have h1 : projAlong w x ∈ convexHull ℝ ({projAlong w p₁, projAlong w p₂} : Set _) := by
      rw [show ({projAlong w p₁, projAlong w p₂} : Set _) = projAlong w '' {p₁, p₂} by simp,
        ← projAlong_image_convexHull]
      exact ⟨x, hxP, rfl⟩
    have h2 : projAlong w x ∈ convexHull ℝ ({projAlong w q₁, projAlong w q₂} : Set _) := by
      rw [show ({projAlong w q₁, projAlong w q₂} : Set _) = projAlong w '' {q₁, q₂} by simp,
        ← projAlong_image_convexHull]
      exact ⟨x, hxQ, rfl⟩
    exact hd h1 h2
  mono := fun hP' hQ' h p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ ↦
    h p₁ (hP' hp₁) p₂ (hP' hp₂) q₁ (hQ' hq₁) q₂ (hQ' hq₂)
  affine_invariant := by
    intro d₁ d₂ A hA P Q
    constructor
    · intro h
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
      have h1 : ({A p₁, A p₂} : Set _) = A '' {p₁, p₂} := by simp
      have h2 : ({A q₁, A q₂} : Set _) = A '' {q₁, q₂} := by simp
      rw [h1, h2, ← A.image_convexHull, ← A.image_convexHull, Set.disjoint_image_iff hA]
      exact h p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂
    · intro h p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂
      have hd := h (A p₁) ⟨p₁, hp₁, rfl⟩ (A p₂) ⟨p₂, hp₂, rfl⟩
        (A q₁) ⟨q₁, hq₁, rfl⟩ (A q₂) ⟨q₂, hq₂, rfl⟩
      have h1 : ({A p₁, A p₂} : Set _) = A '' {p₁, p₂} := by simp
      have h2 : ({A q₁, A q₂} : Set _) = A '' {q₁, q₂} := by simp
      rw [h1, h2, ← A.image_convexHull, ← A.image_convexHull, Set.disjoint_image_iff hA] at hd
      exact hd

private lemma segDisjointPred_helly_four (d : ℕ) : HasHellyBound segDisjointPred d 4 := by
  classical
  rw [hasHellyBound_iff]
  intro P Q hnot
  simp only [segDisjointPred, not_forall] at hnot
  obtain ⟨p₁, hp₁, p₂, hp₂, q₁, hq₁, q₂, hq₂, hnd⟩ := hnot
  refine ⟨{p₁, p₂}, {q₁, q₂}, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp₁
    · rcases Finset.mem_singleton.mp hx with rfl; exact hp₂
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq₁
    · rcases Finset.mem_singleton.mp hx with rfl; exact hq₂
  · intro hF
    exact hnd (hF p₁ (by simp) p₂ (by simp) q₁ (by simp) q₂ (by simp))
  · have h1 : ({p₁, p₂} : Finset _).card ≤ 2 := Finset.card_le_two
    have h2 : ({q₁, q₂} : Finset _).card ≤ 2 := Finset.card_le_two
    omega

private lemma segDisjointPred_not_helly_three : ¬ HasHellyBound segDisjointPred 3 3 := by
  intro h3
  rw [hasHellyBound_iff] at h3
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 0]
  let q₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := {p₁, p₂}
  let Q : Finset (EuclideanSpace ℝ (Fin 3)) := {q₁, q₂}
  have h0_P : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ ({p₁, p₂} : Set _) := by
    rw [convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp [p₁, p₂]
  have h0_Q : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ ({q₁, q₂} : Set _) := by
    rw [convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp [q₁, q₂]
  have hnot : ¬ segDisjointPred (P : Set (EuclideanSpace ℝ (Fin 3)))
      (Q : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro hF
    have hd := hF p₁ (by simp [P]) p₂ (by simp [P]) q₁ (by simp [Q]) q₂ (by simp [Q])
    exact Set.disjoint_left.mp hd h0_P h0_Q
  obtain ⟨P', Q', hP', hQ', hnot', hcard'⟩ := h3 P Q hnot
  have hpne : p₁ ≠ p₂ := by
    intro h; have := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) h
    norm_num [p₁, p₂] at this
  have hqne : q₁ ≠ q₂ := by
    intro h; have := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) h
    norm_num [q₁, q₂] at this
  have hPcard : P.card = 2 := Finset.card_pair hpne
  have hQcard : Q.card = 2 := Finset.card_pair hqne
  have hlt : P'.card < 2 ∨ Q'.card < 2 := by omega
  apply hnot'
  have hsegP_y0 : ∀ a ∈ P', ∀ b ∈ P', ∀ x ∈ convexHull ℝ ({a, b} : Set _), x.ofLp 1 = 0 := by
    intro a ha b hb x hx
    rw [convexHull_pair] at hx
    obtain ⟨t, s, _, _, _, rfl⟩ := hx
    have ha1 : a.ofLp 1 = 0 := by
      rcases Finset.mem_insert.mp (hP' ha) with rfl | h
      · simp [p₁]
      · rcases Finset.mem_singleton.mp h with rfl; simp [p₂]
    have hb1 : b.ofLp 1 = 0 := by
      rcases Finset.mem_insert.mp (hP' hb) with rfl | h
      · simp [p₁]
      · rcases Finset.mem_singleton.mp h with rfl; simp [p₂]
    simp [ha1, hb1]
  have hsegQ_x0 : ∀ a ∈ Q', ∀ b ∈ Q', ∀ x ∈ convexHull ℝ ({a, b} : Set _), x.ofLp 0 = 0 := by
    intro a ha b hb x hx
    rw [convexHull_pair] at hx
    obtain ⟨t, s, _, _, _, rfl⟩ := hx
    have ha0 : a.ofLp 0 = 0 := by
      rcases Finset.mem_insert.mp (hQ' ha) with rfl | h
      · simp [q₁]
      · rcases Finset.mem_singleton.mp h with rfl; simp [q₂]
    have hb0 : b.ofLp 0 = 0 := by
      rcases Finset.mem_insert.mp (hQ' hb) with rfl | h
      · simp [q₁]
      · rcases Finset.mem_singleton.mp h with rfl; simp [q₂]
    simp [ha0, hb0]
  intro a ha b hb c hc d' hd'
  rw [Set.disjoint_left]
  intro x hxP hxQ
  have hx0 : x.ofLp 0 = 0 := hsegQ_x0 c hc d' hd' x hxQ
  have hx1 : x.ofLp 1 = 0 := hsegP_y0 a ha b hb x hxP
  rcases hlt with hPlt | hQlt
  · have hab : a = b := Finset.card_le_one.mp (show P'.card ≤ 1 by omega) a ha b hb
    subst hab
    rw [pair_eq_singleton, convexHull_singleton, mem_singleton_iff] at hxP
    subst hxP
    rcases Finset.mem_insert.mp (hP' ha) with rfl | h
    · norm_num [p₁] at hx0
    · rcases Finset.mem_singleton.mp h with rfl; norm_num [p₂] at hx0
  · have hcd : c = d' := Finset.card_le_one.mp (show Q'.card ≤ 1 by omega) c hc d' hd'
    subst hcd
    rw [pair_eq_singleton, convexHull_singleton, mem_singleton_iff] at hxQ
    subst hxQ
    rcases Finset.mem_insert.mp (hQ' hc) with rfl | h
    · norm_num [q₁] at hx1
    · rcases Finset.mem_singleton.mp h with rfl; norm_num [q₂] at hx1

/-- The complement of any proper affine subspace in `ℝ^d` is open and dense. -/
private lemma isOpen_dense_compl_proper_affineSubspace {d : ℕ}
    (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (hs : s ≠ ⊤) :
    IsOpen (s : Set (EuclideanSpace ℝ (Fin d)))ᶜ ∧
      Dense (s : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
  have hcl : IsClosed (s : Set (EuclideanSpace ℝ (Fin d))) :=
    AffineSubspace.isClosed_of_finiteDimensional s
  refine ⟨hcl.isOpen_compl, ?_⟩
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hxs : x ∈ s
  · have hdir_ne : s.direction ≠ ⊤ := by
      intro htop
      apply hs
      ext y
      simp only [AffineSubspace.mem_top, iff_true]
      have : y -ᵥ x ∈ s.direction := htop ▸ Submodule.mem_top
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction this hxs
    have hex : ∃ v : EuclideanSpace ℝ (Fin d), v ∉ s.direction := by
      by_contra hall
      push Not at hall
      apply hdir_ne
      ext v; simp [hall v]
    obtain ⟨v, hv⟩ := hex
    have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Submodule.zero_mem _)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := by positivity
    refine ⟨x + t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      have : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp
      linarith
    · intro hmem
      have hsub : (x + t • v) -ᵥ x ∈ s.direction := AffineSubspace.vsub_mem_direction hmem hxs
      have hsmul : t • v ∈ s.direction := by simpa [vsub_eq_sub] using hsub
      have hv_mem : v ∈ s.direction := by
        simpa [ht_pos.ne'] using Submodule.smul_mem s.direction t⁻¹ hsmul
      exact hv hv_mem
  · exact ⟨x, Metric.mem_ball_self hr, hxs⟩

/-- Extending an `InGeneralPosition` tuple `pts : Fin n → ℝ^d` by one new point chosen inside any
nonempty open set `U`. -/
private lemma exists_mem_open_inGeneralPosition_snoc {d n : ℕ}
    {pts : Fin n → EuclideanSpace ℝ (Fin d)} (hgp : EuclideanSpace.InGeneralPosition pts)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ x ∈ U, EuclideanSpace.InGeneralPosition (Fin.snoc pts x) := by
  let badSets : Finset (Finset (Fin n)) := Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card ≤ d)
  let affSet : Finset (Fin n) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun T ↦ ((affineSpan ℝ (pts '' (T : Set (Fin n))) : AffineSubspace ℝ _) : Set _)
  have hbad_dense : ∀ S : Finset (Finset (Fin n)), S ⊆ badSets →
      IsOpen (⋂ T ∈ S, (affSet T)ᶜ) ∧ Dense (⋂ T ∈ S, (affSet T)ᶜ) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _; simp [isOpen_univ, dense_univ]
    | @insert T S hTS ih =>
      intro hsub
      have hS := ih (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx))
      have hT_card : T.card ≤ d := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self T S))).2
      have hne_top : affineSpan ℝ (pts '' (T : Set (Fin n))) ≠ ⊤ := by
        intro htop
        by_cases hTe : T.Nonempty
        · obtain ⟨i₀, hi₀⟩ := hTe
          have hdir : vectorSpan ℝ (pts '' (T : Set (Fin n))) = ⊤ := by
            rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
          have hfin : Module.finrank ℝ (vectorSpan ℝ (pts '' (T : Set (Fin n)))) = d := by
            rw [hdir, finrank_top, finrank_euclideanSpace_fin]
          let Te : Finset (Fin n) := T.erase i₀
          let f : Te → EuclideanSpace ℝ (Fin d) := fun j ↦ pts j.1 - pts i₀
          have hle : vectorSpan ℝ (pts '' (T : Set (Fin n))) ≤ Submodule.span ℝ (range f) := by
            rw [vectorSpan_def, Submodule.span_le]
            rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
            have hmem : ∀ z ∈ T, pts z - pts i₀ ∈ Submodule.span ℝ (range f) := by
              intro z hz
              by_cases hzi : z = i₀
              · subst hzi; simp
              · exact Submodule.subset_span ⟨⟨z, Finset.mem_erase.mpr ⟨hzi, hz⟩⟩, rfl⟩
            have heq : pts a -ᵥ pts b = (pts a - pts i₀) - (pts b - pts i₀) := by
              simp [vsub_eq_sub]
            dsimp only
            rw [heq]
            exact Submodule.sub_mem _ (hmem a ha) (hmem b hb)
          have hfin_le : Module.finrank ℝ (vectorSpan ℝ (pts '' (T : Set (Fin n)))) ≤
              T.card - 1 := by
            calc Module.finrank ℝ (vectorSpan ℝ (pts '' (T : Set (Fin n))))
                ≤ Module.finrank ℝ (Submodule.span ℝ (range f)) := Submodule.finrank_mono hle
              _ = Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ f)) := by
                  rw [Fintype.range_linearCombination]
              _ ≤ Module.finrank ℝ (Te → ℝ) := LinearMap.finrank_range_le _
              _ = Fintype.card Te := Module.finrank_fintype_fun_eq_card ℝ
              _ = Te.card := Fintype.card_coe _
              _ = T.card - 1 := Finset.card_erase_of_mem hi₀
          have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hTe
          subst hTe
          rw [Finset.coe_empty, Set.image_empty] at htop
          have hle : affineSpan ℝ (∅ : Set (EuclideanSpace ℝ (Fin d))) ≤ ⊥ :=
            affineSpan_le.mpr (Set.empty_subset _)
          have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (⊥ : AffineSubspace ℝ _) :=
            hle (htop ▸ AffineSubspace.mem_top ℝ _ 0)
          exact Set.notMem_empty (0 : EuclideanSpace ℝ (Fin d)) h0
      have hT := isOpen_dense_compl_proper_affineSubspace
        (affineSpan ℝ (pts '' (T : Set (Fin n)))) hne_top
      have heq : (⋂ A ∈ insert T S, (affSet A)ᶜ) = (affSet T)ᶜ ∩ (⋂ A ∈ S, (affSet A)ᶜ) := by
        ext y
        simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff, forall_eq_or_imp]
      rw [heq]
      refine ⟨hT.1.inter hS.1, ?_⟩
      rw [dense_iff_inter_open]
      intro V hV hVne
      obtain ⟨x, ⟨hxV, hxT⟩, hxS⟩ :=
        hS.2.inter_open_nonempty (V ∩ (affSet T)ᶜ) (hV.inter hT.1)
          (hT.2.inter_open_nonempty V hV hVne)
      exact ⟨x, hxV, hxT, hxS⟩
  have hG := hbad_dense badSets (Finset.Subset.refl _)
  obtain ⟨x, hxU, hxG⟩ := hG.2.inter_open_nonempty U hU_open hU_ne
  let pts' : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc pts x
  refine ⟨x, hxU, ?_⟩
  change EuclideanSpace.InGeneralPosition pts'
  rw [EuclideanSpace.inGeneralPosition_iff]
  intro S hS_card
  by_cases hlast : Fin.last n ∈ S
  · let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ S)
    have hT_card : T.card + 1 = S.card := by
      have hbi : S.erase (Fin.last n) = T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_filter, Finset.mem_univ, true_and, T]
        constructor
        · rintro ⟨hne, hjS⟩
          refine ⟨j.castPred hne, ?_, Fin.castSucc_castPred j hne⟩
          rwa [Fin.castSucc_castPred j hne]
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Fin.castSucc_ne_last i, hi⟩
      have h1 := Finset.card_erase_add_one hlast
      rw [hbi, Finset.card_map] at h1
      exact h1
    have hT_le : T.card ≤ d := by omega
    have hT_mem : T ∈ badSets := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_le⟩
    have hx_not : x ∉ affineSpan ℝ (pts '' (T : Set (Fin n))) := by
      have := Set.mem_iInter.mp hxG T
      exact Set.mem_iInter.mp this hT_mem
    have hT_ind : AffineIndependent ℝ (fun i : T ↦ pts i.1) := hgp.affineIndependent (by omega)
    let eS : Option T ≃ S :=
      { toFun := fun o ↦ match o with
          | none => ⟨Fin.last n, hlast⟩
          | some i => ⟨i.1.castSucc, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun j ↦
          if hj : j.1 = Fin.last n then none
          else some ⟨j.1.castPred hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [Fin.castSucc_castPred]⟩⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some i =>
            simp only [Fin.castSucc_ne_last, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff]
            exact Fin.castPred_castSucc
        right_inv := fun j ↦ by
          by_cases hj : j.1 = Fin.last n
          · simp [hj, Subtype.ext_iff]
          · simp [hj, Fin.castSucc_castPred] }
    have hopt_ind : AffineIndependent ℝ (Option.elim' x (fun i : T ↦ pts i.1)) := by
      rw [affineIndependent_iff_of_fintype]
      intro w hw_sum hw_vec
      rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_vec
      rw [Fintype.sum_option] at hw_sum hw_vec
      simp only [Option.elim'_none, Option.elim'_some] at hw_vec
      have hw_none : w none = 0 := by
        by_contra hne
        have hsum_some : ∑ i : T, -(w (some i) / w none) = 1 := by
          have : ∑ i : T, w (some i) = -w none := by linarith
          calc ∑ i : T, -(w (some i) / w none)
              = -(∑ i : T, w (some i)) / w none := by
                rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
            _ = -(-w none) / w none := by rw [this]
            _ = 1 := by field_simp [hne]
        have hx_eq : x = Finset.univ.affineCombination ℝ (fun i : T ↦ pts i.1)
            (fun i : T ↦ -(w (some i) / w none)) := by
          rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum_some]
          have hvec : w none • x = -(∑ i : T, w (some i) • pts i.1) :=
            eq_neg_of_add_eq_zero_left hw_vec
          have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ (w none)⁻¹ • v) hvec
          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at h1
          rw [h1, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← neg_smul, div_eq_inv_mul]
        have hx_mem : x ∈ affineSpan ℝ (pts '' (T : Set (Fin n))) := by
          have hrg : range (fun i : T ↦ pts i.1) = pts '' (T : Set (Fin n)) := by ext y; simp
          rw [← hrg, hx_eq]
          exact affineCombination_mem_affineSpan hsum_some (fun i : T ↦ pts i.1)
        exact hx_not hx_mem
      have hw_sum' : ∑ i : T, w (some i) = 0 := by linarith
      have hw_vec' : ∑ i : T, w (some i) • pts i.1 = 0 := by
        simpa [hw_none] using hw_vec
      have hsome0 : ∀ i : T, w (some i) = 0 := by
        rw [affineIndependent_iff_of_fintype] at hT_ind
        have h := hT_ind (fun i : T ↦ w (some i)) hw_sum'
        rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum'] at h
        exact h hw_vec'
      intro o
      cases o with
      | none => exact hw_none
      | some i => exact hsome0 i
    have hcomp : (fun j : S ↦ pts' j.1) ∘ eS = Option.elim' x (fun i : T ↦ pts i.1) := by
      funext o
      cases o with
      | none => simp [pts', eS]
      | some i => simp [pts', eS]
    rw [← hcomp] at hopt_ind
    exact (affineIndependent_equiv eS).mp hopt_ind
  · let emb : S → Fin n := fun j ↦ j.1.castPred (fun h ↦ hlast (h ▸ j.2))
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      apply Subtype.ext
      have h1 := congr_arg Fin.castSucc hab
      simpa [emb, Fin.castSucc_castPred] using h1
    have hcomp : (fun j : S ↦ pts' j.1) = pts ∘ emb := by
      funext j
      have hne : j.1 ≠ Fin.last n := fun h ↦ hlast (h ▸ j.2)
      have hcast : (emb j).castSucc = j.1 := Fin.castSucc_castPred j.1 hne
      rw [Function.comp_apply, ← hcast]
      simp [pts', Fin.snoc_castSucc]
    rw [hcomp]
    have hT : (Finset.univ.image emb).card ≤ d + 1 :=
      Finset.card_image_le.trans (by simpa using hS_card)
    have hind := hgp.affineIndependent hT
    let f : S → (Finset.univ.image emb) :=
      fun j ↦ ⟨emb j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hf_inj : Function.Injective f := fun a b h ↦ hemb_inj (congr_arg Subtype.val h)
    exact hind.comp_embedding ⟨f, hf_inj⟩

/-- **Counterexample to the unguarded bound of Theorem 3 (`thm:Helly`, `main.tex:284-287`)**:
for `k = 4`, `d = 5`, there exist a well-behaved separation predicate `F` with exact Helly number
`m_F(3) = 4` (so `m_F(k - 1) - k = 0`), a 16-point set `P ⊆ ℝ^5` in general position with all
`2^4 = 16` labels and 4 strictly separating hyperplanes `H`, such that `F(P_-, P_+)` holds
initially (so `0` projections do not suffice) while `1` separation-preserving projection eliminates
`F(P_-, P_+)`. -/
theorem thm_helly_counterexample :
    ∃ (F : SepPred) (pts : Fin 16 → EuclideanSpace ℝ (Fin 5))
      (a : Fin 4 → EuclideanSpace ℝ (Fin 5) → Bool)
      (H : Fin 4 → Hyperplane 5),
      IsWellBehaved F ∧
      HasHellyBound F 3 4 ∧ ¬ HasHellyBound F 3 3 ∧
      EuclideanSpace.InGeneralPosition pts ∧
      let P : Set (EuclideanSpace ℝ (Fin 5)) := range pts
      UsesAllLabels P a ∧
      (∀ i : Fin 4, (H i).StrictlySeparates (negSet P (a i)) (posSet P (a i))) ∧
      F (negSet P (a 0)) (posSet P (a 0)) ∧
      ∃ w : Fin 1 → EuclideanSpace ℝ (Fin 5),
        IsMultiSeparationPreserving H w ∧
        ¬ F (projAlongFamily w '' negSet P (a 0)) (projAlongFamily w '' posSet P (a 0)) := by
  classical
  let p₁ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1, -1, -1, -1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 1, 1, -1, 0]
  let q₁ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1, 1, 1, 1, 0]
  let q₂ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, -1, -1, 1, 0]
  let base4 : Fin 4 → EuclideanSpace ℝ (Fin 5) := ![p₁, p₂, q₁, q₂]
  have hbase4_ind : AffineIndependent ℝ base4 := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_vec
    rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_vec
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x.ofLp 0) hw_vec
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x.ofLp 1) hw_vec
    have h3 := congr_arg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x.ofLp 3) hw_vec
    simp [Fin.sum_univ_four, base4, p₁, p₂, q₁, q₂] at h0 h1 h3
    rw [Fin.sum_univ_four] at hw_sum
    have hw0 : w 0 = 0 := by linarith
    have hw1 : w 1 = 0 := by linarith
    have hw2 : w 2 = 0 := by linarith
    have hw3 : w 3 = 0 := by linarith
    intro i
    fin_cases i <;> simp [hw0, hw1, hw2, hw3]
  have hbase4_gp : EuclideanSpace.InGeneralPosition base4 := by
    rw [EuclideanSpace.inGeneralPosition_iff]
    intro S _
    exact hbase4_ind.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩
  let coordOf : Fin 4 → Fin 5 := ![3, 0, 1, 2]
  let a : Fin 4 → EuclideanSpace ℝ (Fin 5) → Bool :=
    fun i x ↦ decide (0 < x.ofLp (coordOf i))
  let orthant : (Fin 4 → Bool) → Set (EuclideanSpace ℝ (Fin 5)) := fun σ ↦
    {x | ∀ i : Fin 4, if σ i then 0 < x.ofLp (coordOf i) else x.ofLp (coordOf i) < 0}
  have horth_open : ∀ σ, IsOpen (orthant σ) := by
    intro σ
    have heq : orthant σ = ⋂ i : Fin 4,
        {x : EuclideanSpace ℝ (Fin 5) |
          if σ i then 0 < x.ofLp (coordOf i) else x.ofLp (coordOf i) < 0} := by
      ext x; simp [orthant]
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x.ofLp (coordOf i)) :=
      (PiLp.continuous_apply 2 _ (coordOf i))
    cases σ i <;> simp [isOpen_lt hcont continuous_const, isOpen_lt continuous_const hcont]
  have horth_ne : ∀ σ, (orthant σ).Nonempty := by
    intro σ
    refine ⟨WithLp.toLp 2 fun j : Fin 5 ↦
      if j = 3 then (if σ 0 then 1 else -1)
      else if j = 0 then (if σ 1 then 1 else -1)
      else if j = 1 then (if σ 2 then 1 else -1)
      else if j = 2 then (if σ 3 then 1 else -1)
      else 0, ?_⟩
    intro i
    fin_cases i
    · change if σ 0 then 0 < (if σ 0 then (1 : ℝ) else -1) else (if σ 0 then (1 : ℝ) else -1) < 0
      cases σ 0 <;> norm_num
    · change if σ 1 then 0 < (if σ 1 then (1 : ℝ) else -1) else (if σ 1 then (1 : ℝ) else -1) < 0
      cases σ 1 <;> norm_num
    · change if σ 2 then 0 < (if σ 2 then (1 : ℝ) else -1) else (if σ 2 then (1 : ℝ) else -1) < 0
      cases σ 2 <;> norm_num
    · change if σ 3 then 0 < (if σ 3 then (1 : ℝ) else -1) else (if σ 3 then (1 : ℝ) else -1) < 0
      cases σ 3 <;> norm_num
  have horth_label : ∀ σ x, x ∈ orthant σ → labelOf a x = σ := by
    intro σ x hx
    funext i
    rw [labelOf_apply]
    have hi := hx i
    cases h : σ i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hi
    · simp only [a, decide_eq_false_iff_not, not_lt]; linarith
    · simp only [a, decide_eq_true_iff]; exact hi
  let σList : Finset (Fin 4 → Bool) :=
    Finset.univ \ {labelOf a p₁, labelOf a p₂, labelOf a q₁, labelOf a q₂}
  have hbase_distinct : ({labelOf a p₁, labelOf a p₂, labelOf a q₁, labelOf a q₂} :
      Finset (Fin 4 → Bool)).card = 4 := by
    have h12 : labelOf a p₁ ≠ labelOf a p₂ := fun h ↦ by
      have := congr_fun h 1; simp [labelOf_apply, a, coordOf, p₁, p₂] at this; norm_num at this
    have h13 : labelOf a p₁ ≠ labelOf a q₁ := fun h ↦ by
      have := congr_fun h 0; simp [labelOf_apply, a, coordOf, p₁, q₁] at this; norm_num at this
    have h14 : labelOf a p₁ ≠ labelOf a q₂ := fun h ↦ by
      have := congr_fun h 0; simp [labelOf_apply, a, coordOf, p₁, q₂] at this; norm_num at this
    have h23 : labelOf a p₂ ≠ labelOf a q₁ := fun h ↦ by
      have := congr_fun h 0; simp [labelOf_apply, a, coordOf, p₂, q₁] at this; norm_num at this
    have h24 : labelOf a p₂ ≠ labelOf a q₂ := fun h ↦ by
      have := congr_fun h 0; simp [labelOf_apply, a, coordOf, p₂, q₂] at this; norm_num at this
    have h34 : labelOf a q₁ ≠ labelOf a q₂ := fun h ↦ by
      have := congr_fun h 1; simp [labelOf_apply, a, coordOf, q₁, q₂] at this; norm_num at this
    simp [h12, h13, h14, h23, h24, h34]
  have hσ_card : σList.card = 12 := by
    have hsub : ({labelOf a p₁, labelOf a p₂, labelOf a q₁, labelOf a q₂} :
        Finset (Fin 4 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, hbase_distinct]
    norm_num
  let σSeq : Fin 12 → (Fin 4 → Bool) := fun i ↦ (σList.equivFinOfCardEq hσ_card).symm i
  have hext : ∀ m : ℕ, (hm : m ≤ 12) →
      ∃ pts : Fin (4 + m) → EuclideanSpace ℝ (Fin 5),
        EuclideanSpace.InGeneralPosition pts ∧
        (∀ i : Fin 4, pts ⟨i.1, by omega⟩ = base4 i) ∧
        (∀ j : Fin m, pts ⟨4 + j.1, by omega⟩ ∈ orthant (σSeq ⟨j.1, by omega⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨base4, hbase4_gp, fun i ↦ rfl, fun j ↦ j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨prev, hgp_prev, hbase_prev, horth_prev⟩ := ih (by omega)
      obtain ⟨x, hx_orth, hgp_new⟩ := exists_mem_open_inGeneralPosition_snoc hgp_prev
        (horth_open (σSeq ⟨m, by omega⟩)) (horth_ne (σSeq ⟨m, by omega⟩))
      refine ⟨Fin.snoc prev x, hgp_new, ?_, ?_⟩
      · intro i
        have hlt : i.1 < 4 + m := by omega
        have h1 : (⟨i.1, by omega⟩ : Fin (4 + (m + 1))) = (⟨i.1, hlt⟩ : Fin (4 + m)).castSucc :=
          rfl
        rw [h1, Fin.snoc_castSucc, hbase_prev i]
      · intro j
        by_cases hjm : j.1 < m
        · have h1 : (⟨4 + j.1, by omega⟩ : Fin (4 + (m + 1))) =
              (⟨4 + j.1, by omega⟩ : Fin (4 + m)).castSucc := rfl
          rw [h1, Fin.snoc_castSucc]
          exact horth_prev ⟨j.1, hjm⟩
        · have hjeq : j.1 = m := by omega
          have h1 : (⟨4 + j.1, by omega⟩ : Fin (4 + (m + 1))) = Fin.last (4 + m) := by
            ext; simp [hjeq]
          rw [h1]
          simpa [Fin.snoc_last, hjeq] using hx_orth
  obtain ⟨pts, hgp, hbase_eq, horth_eq⟩ := hext 12 le_rfl
  let H : Fin 4 → Hyperplane 5 := fun i ↦
    ⟨EuclideanSpace.basisFun (Fin 5) ℝ (coordOf i), 0,
      (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.1 (coordOf i)⟩
  have hnonzero : ∀ (j : Fin 16) (i : Fin 4), (pts j).ofLp (coordOf i) ≠ 0 := by
    intro j i
    by_cases hj : j.1 < 4
    · have h1 : pts j = base4 ⟨j.1, hj⟩ := hbase_eq ⟨j.1, hj⟩
      rw [h1]
      generalize (⟨j.1, hj⟩ : Fin 4) = j4
      fin_cases j4 <;> fin_cases i <;> norm_num [base4, coordOf, p₁, p₂, q₁, q₂]
    · have h1 := horth_eq ⟨j.1 - 4, by omega⟩
      have hidx : (⟨4 + (j.1 - 4), by omega⟩ : Fin 16) = j := by ext; simp; omega
      rw [hidx] at h1
      have hi := h1 i
      cases hσ : σSeq ⟨j.1 - 4, by omega⟩ i <;>
        simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hi
      · exact ne_of_lt hi
      · exact ne_of_gt hi
  have hH_sep : ∀ i : Fin 4,
      (H i).StrictlySeparates (negSet (range pts) (a i)) (posSet (range pts) (a i)) := by
    intro i
    rw [Hyperplane.strictlySeparates_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [mem_negSet] at hx
      obtain ⟨⟨j, rfl⟩, ha_false⟩ := hx
      simp only [H, EuclideanSpace.basisFun_inner]
      have hle : (pts j).ofLp (coordOf i) ≤ 0 := by simpa [a] using ha_false
      exact lt_of_le_of_ne hle (hnonzero j i)
    · intro x hx
      rw [mem_posSet] at hx
      obtain ⟨⟨j, rfl⟩, ha_true⟩ := hx
      simp only [H, EuclideanSpace.basisFun_inner]
      simpa [a] using ha_true
  have hpts0 : pts 0 = p₁ := hbase_eq 0
  have hpts1 : pts 1 = p₂ := hbase_eq 1
  have hpts2 : pts 2 = q₁ := hbase_eq 2
  have hpts3 : pts 3 = q₂ := hbase_eq 3
  have hlabels : UsesAllLabels (range pts) a := by
    rw [usesAllLabels_iff]
    intro σ
    by_cases hσ : σ ∈ σList
    · let idx := (σList.equivFinOfCardEq hσ_card) ⟨σ, hσ⟩
      refine ⟨pts ⟨4 + idx.1, by omega⟩, ⟨_, rfl⟩, ?_⟩
      have hmem := horth_eq idx
      have hlbl := horth_label _ _ hmem
      have hseq : σSeq idx = σ := by simp [σSeq, idx]
      rwa [hseq] at hlbl
    · have hmem4 : σ ∈ ({labelOf a p₁, labelOf a p₂, labelOf a q₁, labelOf a q₂} :
          Finset (Fin 4 → Bool)) := by
        by_contra hnot4
        exact hσ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ σ, hnot4⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem4
      rcases hmem4 with rfl | rfl | rfl | rfl
      · exact ⟨pts 0, ⟨0, rfl⟩, by rw [hpts0]⟩
      · exact ⟨pts 1, ⟨1, rfl⟩, by rw [hpts1]⟩
      · exact ⟨pts 2, ⟨2, rfl⟩, by rw [hpts2]⟩
      · exact ⟨pts 3, ⟨3, rfl⟩, by rw [hpts3]⟩
  have hF_init : segDisjointPred (negSet (range pts) (a 0)) (posSet (range pts) (a 0)) := by
    have hdisjCH : Disjoint (convexHull ℝ (negSet (range pts) (a 0)))
        (convexHull ℝ (posSet (range pts) (a 0))) := by
      rw [← fac_convexlinsep_strict (by omega)
        ((Set.finite_range pts).subset fun _ h ↦ (mem_negSet.mp h).1)
        ((Set.finite_range pts).subset fun _ h ↦ (mem_posSet.mp h).1),
        strictlyLinearlySeparable_iff]
      have h0 := Hyperplane.strictlySeparates_iff.mp (hH_sep 0)
      exact ⟨(H 0).normal, (H 0).offset, (H 0).norm_eq_one, h0.1, h0.2⟩
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    refine hdisjCH.mono (convexHull_mono ?_) (convexHull_mono ?_)
    · intro z hz; rcases hz with rfl | rfl <;> assumption
    · intro z hz; rcases hz with rfl | rfl <;> assumption
  let w : Fin 1 → EuclideanSpace ℝ (Fin 5) := fun _ ↦ EuclideanSpace.basisFun (Fin 5) ℝ 3
  have hw_sp : IsMultiSeparationPreserving H w := by
    rw [isMultiSeparationPreserving_iff]
    refine ⟨⟨fun _ ↦ (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.1 3,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩, fun _ i hi ↦ ?_⟩
    simp only [H, w]
    have hne : coordOf i ≠ 3 := by
      fin_cases i
      · exact absurd rfl hi
      · decide
      · decide
      · decide
    exact (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.2 hne
  have hnot_proj : ¬ segDisjointPred (projAlongFamily w '' negSet (range pts) (a 0))
      (projAlongFamily w '' posSet (range pts) (a 0)) := by
    intro hF
    have hp1_neg : p₁ ∈ negSet (range pts) (a 0) := by
      rw [mem_negSet]; exact ⟨⟨0, hpts0⟩, by simp [a, coordOf, p₁]⟩
    have hp2_neg : p₂ ∈ negSet (range pts) (a 0) := by
      rw [mem_negSet]; exact ⟨⟨1, hpts1⟩, by simp [a, coordOf, p₂]⟩
    have hq1_pos : q₁ ∈ posSet (range pts) (a 0) := by
      rw [mem_posSet]; exact ⟨⟨2, hpts2⟩, by simp [a, coordOf, q₁]⟩
    have hq2_pos : q₂ ∈ posSet (range pts) (a 0) := by
      rw [mem_posSet]; exact ⟨⟨3, hpts3⟩, by simp [a, coordOf, q₂]⟩
    have hd := hF (projAlongFamily w p₁) ⟨p₁, hp1_neg, rfl⟩
      (projAlongFamily w p₂) ⟨p₂, hp2_neg, rfl⟩
      (projAlongFamily w q₁) ⟨q₁, hq1_pos, rfl⟩
      (projAlongFamily w q₂) ⟨q₂, hq2_pos, rfl⟩
    have hproj_eval : ∀ x : EuclideanSpace ℝ (Fin 5),
        projAlongFamily w x = x - x.ofLp 3 • EuclideanSpace.basisFun (Fin 5) ℝ 3 := by
      intro x
      rw [projAlongFamily_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, w,
        EuclideanSpace.basisFun_inner]
    have h0P : (0 : EuclideanSpace ℝ (Fin 5)) ∈
        convexHull ℝ ({projAlongFamily w p₁, projAlongFamily w p₂} : Set _) := by
      rw [convexHull_pair]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hproj_eval, hproj_eval]
      ext i; fin_cases i <;> simp [p₁, p₂]
    have h0Q : (0 : EuclideanSpace ℝ (Fin 5)) ∈
        convexHull ℝ ({projAlongFamily w q₁, projAlongFamily w q₂} : Set _) := by
      rw [convexHull_pair]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hproj_eval, hproj_eval]
      ext i; fin_cases i <;> simp [q₁, q₂]
    exact Set.disjoint_left.mp hd h0P h0Q
  exact ⟨segDisjointPred, pts, a, H, segDisjointPred_wellBehaved,
    segDisjointPred_helly_four 3, segDisjointPred_not_helly_three, hgp,
    hlabels, hH_sep, hF_init, w, hw_sp, hnot_proj⟩

end HellyCounterexample

end Papers.arxiv_2105_09047

end
