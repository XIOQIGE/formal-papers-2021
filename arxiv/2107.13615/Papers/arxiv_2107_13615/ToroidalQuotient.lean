module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13615.ToroidalGrid

/-!
# Toroidal Quotient Theorems for Periodic PTMCs in $\Lambda_n$

Formalization of the toroidal projection theorems from `Remark rem` (`dm051022.tex:153-156`) and
`Remark apptor` (`dm051022.tex:226-239`) of Dejter, Fuentes, and Araujo / Martinez
(`arXiv:2107.13615`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13615.toroidalQuotient_components`
- `Papers.arxiv_2107_13615.toroidalQuotient_of_isTPTMCWith`
- `Papers.arxiv_2107_13615.toroidalQuotient_of_isTwoRadiiPTMC`

## Source correspondence

- `dm051022.tex`:
  - `Remark rem` (lines 153–156): `toroidalQuotient_of_isTPTMCWith`,
    `toroidalQuotient_of_isTwoRadiiPTMC`.

## Formalization Notes

None in `Remark rem`; see `Papers/arxiv_2107_13615/ToroidalApplications.lean` and
`README.md#formalization-notes`
for the period typo in `Remark apptor` bullet 1.
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

section ToroidalQuotientSection

private def translate_induce_iso {n : ℕ} (A : Set (Fin n → ℤ)) (z : Fin n → ℤ) :
    (SimpleGraph.intLatticeGraph n).induce A ≃g
      (SimpleGraph.intLatticeGraph n).induce ((· + z) '' A) where
  toFun := fun ⟨v, hv⟩ ↦ ⟨v + z, ⟨v, hv, rfl⟩⟩
  invFun := fun ⟨v, hv⟩ ↦ ⟨v - z, by obtain ⟨w, hw, rfl⟩ := hv; simpa using hw⟩
  left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (add_sub_cancel_right v z)
  right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (sub_add_cancel v z)
  map_rel_iff' := by
    rintro ⟨u, _⟩ ⟨v, _⟩
    rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj,
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one]
    exact Iff.of_eq (congrArg (· = 1) (Combinatorics.Grid.intL1Dist_add_right u v z))

private def induce_eq_iso {V : Type*} (G : SimpleGraph V) {A B : Set V} (h : A = B) :
    G.induce A ≃g G.induce B where
  toFun := fun ⟨v, hv⟩ ↦ ⟨v, h ▸ hv⟩
  invFun := fun ⟨v, hv⟩ ↦ ⟨v, h.symm ▸ hv⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

private lemma eq_of_dvd_of_width_add_three_le {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i, 0 < m i) {u w w' c' : Fin n → ℤ}
    (hw_inf : Combinatorics.Grid.intLInfDist u w ≤ 1)
    (hw'_inf : Combinatorics.Grid.intLInfDist u w' ≤ 1)
    (hwidth : ∀ i : Fin n, (w i - c' i).natAbs + 3 ≤ m i)
    (hdvd : ∀ i : Fin n, (m i : ℤ) ∣ w' i - c' i) : w' = c' := by
  funext i
  have h1 := (Combinatorics.Grid.intLInfDist_le_iff.mp hw_inf) i
  have h2 := (Combinatorics.Grid.intLInfDist_le_iff.mp hw'_inf) i
  have hw_c := hwidth i
  have hmpos := hm i
  obtain ⟨k, hk⟩ := hdvd i
  have hmi : (0 : ℤ) < m i := by exact_mod_cast hmpos
  have hdiff_lt : -(m i : ℤ) < w' i - c' i ∧ w' i - c' i < m i := by omega
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rcases Int.lt_or_lt_of_ne hk0 with hneg | hpos <;> nlinarith
  rw [hk0, mul_zero] at hk
  omega

/-- Under `m`-periodicity (`∀ i, 3 ≤ m i`) and coordinate width strictly less than `m i` on every
component of `[S]`, the canonical projection `π_m` maps each connected component `C` of `[S]`
isomorphically onto a connected component `D` of `[π_m(S)]`, and every connected component `D` of
`[π_m(S)]` arises in this way. -/
theorem toroidalQuotient_components {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i)
    {S : Set (Fin n → ℤ)} (hp : IsPeriodic n m S)
    (hwidth : ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∀ u ∈ inducedCompVerts S C, ∀ v ∈ inducedCompVerts S C,
      ∀ i : Fin n, (u i - v i).natAbs < m i) :
    let hmpos : ∀ i, 0 < m i := fun i ↦ by have := hm i; omega
    let Sbar := toroidalProj hmpos '' S
    (∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∃ D : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
        inducedCompVerts Sbar D = toroidalProj hmpos '' inducedCompVerts S C ∧
        Nonempty ((SimpleGraph.intLatticeGraph n).induce (inducedCompVerts S C) ≃g
          (toroidalGrid n m).induce (inducedCompVerts Sbar D))) ∧
    (∀ D : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
      ∃ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        inducedCompVerts Sbar D = toroidalProj hmpos '' inducedCompVerts S C ∧
        Nonempty ((SimpleGraph.intLatticeGraph n).induce (inducedCompVerts S C) ≃g
          (toroidalGrid n m).induce (inducedCompVerts Sbar D))) := by
  intro hmpos Sbar
  have hfwd : ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∃ D : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
        inducedCompVerts Sbar D = toroidalProj hmpos '' inducedCompVerts S C ∧
        Nonempty ((SimpleGraph.intLatticeGraph n).induce (inducedCompVerts S C) ≃g
          (toroidalGrid n m).induce (inducedCompVerts Sbar D)) := fun C ↦ by
    obtain ⟨x₀, hx₀C⟩ := inducedCompVerts_nonempty (G := SimpleGraph.intLatticeGraph n) S C
    obtain ⟨hx₀S, hx₀Comp⟩ := mem_inducedCompVerts.mp hx₀C
    let y₀ : Sbar := ⟨toroidalProj hmpos x₀, ⟨x₀, hx₀S, rfl⟩⟩
    let D := ((toroidalGrid n m).induce Sbar).connectedComponentMk y₀
    have hD_eq : inducedCompVerts Sbar D = toroidalProj hmpos '' inducedCompVerts S C := by
      ext y; constructor
      · intro hyD
        obtain ⟨hyS, hyComp⟩ := mem_inducedCompVerts.mp hyD
        obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact hyComp.symm
        obtain ⟨w, hwS, hw_proj, ⟨wk'⟩⟩ := toroidalInducedWalk_lift hm hp hx₀S hyS wk
        have hwC : w ∈ inducedCompVerts S C :=
          mem_inducedCompVerts.mpr ⟨hwS,
            (SimpleGraph.ConnectedComponent.sound ⟨wk'.reverse⟩).trans hx₀Comp⟩
        exact ⟨w, hwC, hw_proj⟩
      · rintro ⟨u, huC, rfl⟩
        obtain ⟨huS, huComp⟩ := mem_inducedCompVerts.mp huC
        obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (huComp.trans hx₀Comp.symm)
        have hreach : ((toroidalGrid n m).induce Sbar).Reachable
            ⟨toroidalProj hmpos u, ⟨u, huS, rfl⟩⟩ y₀ :=
          ⟨(wk.map (toroidalProjInduceHom hm S)).copy rfl rfl⟩
        exact mem_inducedCompVerts.mpr ⟨⟨u, huS, rfl⟩, SimpleGraph.ConnectedComponent.sound hreach⟩
    have hinj : ∀ u ∈ inducedCompVerts S C, ∀ v ∈ inducedCompVerts S C,
        toroidalProj hmpos u = toroidalProj hmpos v → u = v := fun u hu v hv hEq ↦ by
      have hdvd := (toroidalProj_eq_iff hmpos u v).mp hEq
      funext i
      obtain ⟨k, hk⟩ := hdvd i
      have hlt := hwidth C u hu v hv i
      have hmi : (0 : ℤ) < m i := by exact_mod_cast hmpos i
      have hdiff_lt : -(m i : ℤ) < u i - v i ∧ u i - v i < m i := by omega
      have hk0 : k = 0 := by
        by_cases hk0 : k = 0
        · exact hk0
        · rcases Int.lt_or_lt_of_ne hk0 with hneg | hpos <;> nlinarith
      rw [hk0, mul_zero] at hk
      omega
    let f : inducedCompVerts S C → inducedCompVerts Sbar D :=
      fun ⟨u, hu⟩ ↦ ⟨toroidalProj hmpos u, hD_eq ▸ ⟨u, hu, rfl⟩⟩
    have hbij : Function.Bijective f :=
      ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ hEq ↦ Subtype.ext (hinj u hu v hv (congrArg Subtype.val hEq)),
       fun ⟨y, hy⟩ ↦ by
        obtain ⟨u, hu, rfl⟩ := hD_eq ▸ hy
        exact ⟨⟨u, hu⟩, rfl⟩⟩
    let eEqv := Equiv.ofBijective f hbij
    refine ⟨D, hD_eq, ⟨{
      toFun := eEqv
      invFun := eEqv.symm
      left_inv := eEqv.left_inv
      right_inv := eEqv.right_inv
      map_rel_iff' := by
        rintro ⟨u, huC⟩ ⟨v, hvC⟩
        have hf_u : (eEqv ⟨u, huC⟩).1 = toroidalProj hmpos u := rfl
        have hf_v : (eEqv ⟨v, hvC⟩).1 = toroidalProj hmpos v := rfl
        rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, Equiv.coe_fn_mk, hf_u, hf_v]
        constructor
        · intro hadj_tor
          obtain ⟨w, ⟨hw_proj, hw_adj⟩, -⟩ :=
            (toroidalGrid_adj_lift hm u (toroidalProj hmpos v)).mp hadj_tor
          have hwS : w ∈ S := (toroidalProj_mem_image_iff hmpos hp w).mp
            (hw_proj ▸ ⟨v, inducedCompVerts_subset S C hvC, rfl⟩)
          obtain ⟨huS, huComp⟩ := mem_inducedCompVerts.mp huC
          have hadjS : ((SimpleGraph.intLatticeGraph n).induce S).Adj ⟨u, huS⟩ ⟨w, hwS⟩ := hw_adj
          have hwC : w ∈ inducedCompVerts S C := mem_inducedCompVerts.mpr ⟨hwS,
            (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).symm.trans huComp⟩
          have hw_eq : w = v := hinj w hwC v hvC hw_proj
          exact hw_eq ▸ hw_adj
        · intro hadj_lat
          obtain ⟨huS, _⟩ := mem_inducedCompVerts.mp huC
          obtain ⟨hvS, _⟩ := mem_inducedCompVerts.mp hvC
          have hadjS : ((SimpleGraph.intLatticeGraph n).induce S).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj_lat
          exact (toroidalProjInduceHom hm S).map_rel hadjS }⟩⟩
  refine ⟨hfwd, fun D ↦ ?_⟩
  obtain ⟨y₀, hy₀D⟩ := inducedCompVerts_nonempty (G := toroidalGrid n m) Sbar D
  obtain ⟨hy₀S, hy₀Comp⟩ := mem_inducedCompVerts.mp hy₀D
  obtain ⟨x₀, hx₀S, rfl⟩ := hy₀S
  let C := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨x₀, hx₀S⟩
  obtain ⟨D', hD'_eq, hiso⟩ := hfwd C
  have hx₀C : x₀ ∈ inducedCompVerts S C := mem_inducedCompVerts.mpr ⟨hx₀S, rfl⟩
  have hy₀D' : toroidalProj hmpos x₀ ∈ inducedCompVerts Sbar D' := hD'_eq ▸ ⟨x₀, hx₀C, rfl⟩
  have hDD' : D = D' := by
    by_contra hne
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_inducedCompVerts (G := toroidalGrid n m) Sbar (Set.mem_univ D)
        (Set.mem_univ D') hne) hy₀D hy₀D'
  exact ⟨C, hDD' ▸ hD'_eq, hDD' ▸ hiso⟩

/-- Canonical projection for periodic single-radius PTMCs: if `0 < n`, `S` is a `p`-periodic
$t$-PTMC$[H]$ in $\Lambda_n$, and $m_i = p_i k_i$ with $k_i > 0$, then $\pi_m(S)$ is a toroidal
$t$-PTMC$[H]$ in `toroidalGrid n m`. -/
theorem toroidalQuotient_of_isTPTMCWith {n t : ℕ} (hn : 0 < n) {H S : Set (Fin n → ℤ)}
    {p k : Fin n → ℕ} (hS : IsTPTMCWith n t H S) (hp : IsPeriodic n p S)
    (hk : ∀ i, 0 < k i) :
    let m : Fin n → ℕ := fun i ↦ p i * k i
    let hmpos : ∀ i, 0 < m i := fun i ↦ Nat.mul_pos (hp.1 i) (hk i)
    IsToroidalTPTMCWith n t m H (toroidalProj hmpos '' S) := by
  intro m hmpos
  let Sbar := toroidalProj hmpos '' S
  have hpm : IsPeriodic n m S := isPeriodic_mul_of_isPeriodic hp hk
  have hm3 : ∀ i, 3 ≤ m i := fun i ↦ three_le_period_of_isTPTMCWith_periodic hS hpm i
  have htn : t ≤ n := t_le_dim_of_isTPTMCWith_periodic hn hS hpm
  have hwidth3 : ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∀ u ∈ inducedCompVerts S C, ∀ v ∈ inducedCompVerts S C,
      ∀ i : Fin n, (u i - v i).natAbs + 3 ≤ m i := fun C u hu v hv i ↦ by
    obtain ⟨a, b, hab, hC⟩ := exists_box_of_isTPTMCWith hS C
    have hle := le_period_of_isTPTMCWith_periodic hS hpm C hC i
    have hui := (hC ▸ hu) i (Set.mem_univ i)
    have hvi := (hC ▸ hv) i (Set.mem_univ i)
    have := hab i; simp only [Set.mem_Icc] at hui hvi; omega
  have hwidth_lt : ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∀ u ∈ inducedCompVerts S C, ∀ v ∈ inducedCompVerts S C,
      ∀ i : Fin n, (u i - v i).natAbs < m i := fun C u hu v hv i ↦ by
    have := hwidth3 C u hu v hv i; omega
  obtain ⟨hfwd, hbwd⟩ := toroidalQuotient_components hm3 hpm hwidth_lt
  refine ⟨hS.1.pos, hm3, hS.2.1, fun x ↦ ?_, fun x ↦ ?_, fun D ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := toroidalProj_surjective hmpos x
    obtain ⟨C₀, huC₀, -⟩ := hS.1.existsUnique_comp u
    obtain ⟨c₀, hc₀C₀, hdc₀⟩ := mem_truncSphere.mp huC₀
    obtain ⟨s, ⟨hsS, hsmin⟩, hsuniq⟩ := hS.1.existsUnique_closest u
    have hds_le_t : truncDist u s ≤ t := (hsmin c₀ (inducedCompVerts_subset S C₀ hc₀C₀)).trans hdc₀
    have hs_inf : Combinatorics.Grid.intLInfDist u s ≤ 1 :=
      ((truncDist_le_iff_of_le htn u s).mp hds_le_t).1
    have hds_eq : toroidalTruncDist m (toroidalProj hmpos u) (toroidalProj hmpos s) =
        truncDist u s := (toroidalTruncDist_lift hm3 u (toroidalProj hmpos s)).2 s hs_inf
    refine ⟨toroidalProj hmpos s, ⟨⟨s, hsS, rfl⟩, fun y hySbar ↦ ?_⟩, fun y ⟨hySbar, hymin⟩ ↦ ?_⟩
    · by_cases hle_n : toroidalTruncDist m (toroidalProj hmpos u) y ≤ n
      · obtain ⟨w, ⟨hw_proj, hw_inf⟩, -⟩ := (toroidalTruncDist_lift hm3 u y).1 hle_n
        have hwS : w ∈ S := (toroidalProj_mem_image_iff hmpos hpm w).mp (hw_proj.symm ▸ hySbar)
        have hdw_eq := (toroidalTruncDist_lift hm3 u y).2 w hw_inf
        rw [hw_proj] at hdw_eq; rw [hds_eq, hdw_eq]; exact hsmin w hwS
      · rw [hds_eq]; omega
    · have hle_s : toroidalTruncDist m (toroidalProj hmpos u) y ≤ truncDist u s :=
        hds_eq ▸ hymin (toroidalProj hmpos s) ⟨s, hsS, rfl⟩
      have hle_n : toroidalTruncDist m (toroidalProj hmpos u) y ≤ n :=
        hle_s.trans (hds_le_t.trans htn)
      obtain ⟨w, ⟨hw_proj, hw_inf⟩, -⟩ := (toroidalTruncDist_lift hm3 u y).1 hle_n
      have hwS : w ∈ S := (toroidalProj_mem_image_iff hmpos hpm w).mp (hw_proj.symm ▸ hySbar)
      have hdw_eq := (toroidalTruncDist_lift hm3 u y).2 w hw_inf
      rw [hw_proj] at hdw_eq
      have hw_eq_s : w = s := hsuniq w ⟨hwS, fun s' hs'S ↦ (hdw_eq ▸ hle_s).trans (hsmin s' hs'S)⟩
      exact hw_proj.symm.trans (congrArg (toroidalProj hmpos) hw_eq_s)
  · obtain ⟨u, rfl⟩ := toroidalProj_surjective hmpos x
    obtain ⟨C, huC, hCuniq⟩ := hS.1.existsUnique_comp u
    obtain ⟨D, hD_eq, -⟩ := hfwd C
    have huD : toroidalProj hmpos u ∈ toroidalTruncSphere m (inducedCompVerts Sbar D) t := by
      obtain ⟨c, hcC, hdc⟩ := mem_truncSphere.mp huC
      have hc_inf : Combinatorics.Grid.intLInfDist u c ≤ 1 :=
        ((truncDist_le_iff_of_le htn u c).mp hdc).1
      have hdc_eq := (toroidalTruncDist_lift hm3 u (toroidalProj hmpos c)).2 c hc_inf
      exact mem_toroidalTruncSphere.mpr ⟨toroidalProj hmpos c, hD_eq ▸ ⟨c, hcC, rfl⟩, hdc_eq ▸ hdc⟩
    refine ⟨D, huD, fun D' hD' ↦ ?_⟩
    obtain ⟨y, hyD', hdy⟩ := mem_toroidalTruncSphere.mp hD'
    obtain ⟨w, ⟨hw_proj, hw_inf⟩, -⟩ := (toroidalTruncDist_lift hm3 u y).1 (hdy.trans htn)
    have hySbar : y ∈ Sbar := inducedCompVerts_subset Sbar D' hyD'
    have hwS : w ∈ S := (toroidalProj_mem_image_iff hmpos hpm w).mp (hw_proj.symm ▸ hySbar)
    have hdw_eq := (toroidalTruncDist_lift hm3 u y).2 w hw_inf
    rw [hw_proj] at hdw_eq
    let Cw := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨w, hwS⟩
    have hwCw : w ∈ inducedCompVerts S Cw := mem_inducedCompVerts.mpr ⟨hwS, rfl⟩
    have huCw : u ∈ truncSphere (inducedCompVerts S Cw) t :=
      mem_truncSphere.mpr ⟨w, hwCw, hdw_eq ▸ hdy⟩
    have hCw_eq : Cw = C := hCuniq Cw huCw
    have hyD : y ∈ inducedCompVerts Sbar D := by
      rw [hD_eq, ← hCw_eq]; exact ⟨w, hwCw, hw_proj⟩
    by_contra hne
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_inducedCompVerts (G := toroidalGrid n m) Sbar (Set.mem_univ D')
        (Set.mem_univ D) hne) hyD' hyD
  · obtain ⟨C, -, ⟨eCD⟩⟩ := hbwd D
    obtain ⟨z, hz⟩ := hS.2.2 C
    exact ⟨((translate_induce_iso H z).trans
      (induce_eq_iso (SimpleGraph.intLatticeGraph n) hz.symm)).trans eCD⟩

/-- Canonical projection for periodic two-radii PTMCs: if `S` is an `m`-periodic
$(t_0, t_1)$-PTMC$[H_0, H_1]$ with `0 < t₀`, `0 < t₁`, `[H_0] ≄ [H_1]`, and every component
coordinate width satisfies `|u_i - v_i| + 3 ≤ m_i`, then $\pi_m(S)$ is a toroidal
$(t_0, t_1)$-PTMC$[H_0, H_1]$ in `toroidalGrid n m`. -/
theorem toroidalQuotient_of_isTwoRadiiPTMC {n t₀ t₁ : ℕ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    {H₀ H₁ S : Set (Fin n → ℤ)} {m : Fin n → ℕ}
    (hm : ∀ i, 3 ≤ m i) (hS : IsTwoRadiiPTMC n t₀ t₁ H₀ H₁ S) (hp : IsPeriodic n m S)
    (hnoniso : ¬ Nonempty ((SimpleGraph.intLatticeGraph n).induce H₀ ≃g
      (SimpleGraph.intLatticeGraph n).induce H₁))
    (hwidth : ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∀ u ∈ inducedCompVerts S C, ∀ v ∈ inducedCompVerts S C,
      ∀ i : Fin n, (u i - v i).natAbs + 3 ≤ m i) :
    let hmpos : ∀ i, 0 < m i := fun i ↦ by have := hm i; omega
    IsToroidalTwoRadiiPTMCWith n t₀ t₁ m H₀ H₁ (toroidalProj hmpos '' S) := by
  intro hmpos
  let Sbar := toroidalProj hmpos '' S
  have htn₀ : t₀ ≤ n := hS.2.1
  have htn₁ : t₁ ≤ n := hS.2.2.2.1
  have hcomp := hS.2.2.2.2.1
  have hwidth_lt : ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∀ u ∈ inducedCompVerts S C, ∀ v ∈ inducedCompVerts S C,
      ∀ i : Fin n, (u i - v i).natAbs < m i := fun C u hu v hv i ↦ by
    have := hwidth C u hu v hv i; omega
  obtain ⟨hfwd, hbwd⟩ := toroidalQuotient_components hm hp hwidth_lt
  have hiso_not_both : ∀ {C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent}
      {D : ((toroidalGrid n m).induce Sbar).ConnectedComponent} {i₁ i₂ : Fin 2} {z : Fin n → ℤ},
      inducedCompVerts S C = (· + z) '' (if i₁ = 0 then H₀ else H₁) →
      Nonempty ((SimpleGraph.intLatticeGraph n).induce (inducedCompVerts S C) ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar D)) →
      Nonempty ((SimpleGraph.intLatticeGraph n).induce (if i₂ = 0 then H₀ else H₁) ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar D)) →
      i₁ = i₂ := by
    intro C D i₁ i₂ z hz ⟨eCD⟩ ⟨eHD⟩
    have e1 : (SimpleGraph.intLatticeGraph n).induce (if i₁ = 0 then H₀ else H₁) ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar D) :=
      ((translate_induce_iso (if i₁ = 0 then H₀ else H₁) z).trans
        (induce_eq_iso (SimpleGraph.intLatticeGraph n) hz.symm)).trans eCD
    by_contra hne
    rcases (by omega : i₁ = 0 ∨ i₁ = 1) with rfl | rfl <;>
      rcases (by omega : i₂ = 0 ∨ i₂ = 1) with rfl | rfl
    · exact hne rfl
    · exact hnoniso ⟨e1.trans eHD.symm⟩
    · exact hnoniso ⟨eHD.trans e1.symm⟩
    · exact hne rfl
  have hcomp_tor : ∀ D : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
      Nonempty ((SimpleGraph.intLatticeGraph n).induce H₀ ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar D)) ∨
      Nonempty ((SimpleGraph.intLatticeGraph n).induce H₁ ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar D)) := fun D ↦ by
    obtain ⟨C, -, ⟨eCD⟩⟩ := hbwd D
    obtain ⟨i, z, hz⟩ := hcomp C
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl ⟨((translate_induce_iso H₀ z).trans
        (induce_eq_iso (SimpleGraph.intLatticeGraph n) hz.symm)).trans eCD⟩
    · exact Or.inr ⟨((translate_induce_iso H₁ z).trans
        (induce_eq_iso (SimpleGraph.intLatticeGraph n)
          (by simpa only [show ((1 : Fin 2) = 0) = False from by decide, ite_false]
            using hz.symm))).trans eCD⟩
  refine ⟨ht₀, ht₁, htn₀, htn₁, hm, hcomp_tor, fun x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := toroidalProj_surjective hmpos x
  refine ⟨?_, ?_⟩
  · obtain ⟨p, ⟨⟨z, hz⟩, hup⟩, hpuniq⟩ := (hS.2.2.2.2.2 u).1
    obtain ⟨D, hD_eq, ⟨eCD⟩⟩ := hfwd p.2
    have hisoD : Nonempty ((SimpleGraph.intLatticeGraph n).induce (if p.1 = 0 then H₀ else H₁) ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar D)) :=
      ⟨((translate_induce_iso (if p.1 = 0 then H₀ else H₁) z).trans
        (induce_eq_iso (SimpleGraph.intLatticeGraph n) hz.symm)).trans eCD⟩
    have htle : (if p.1 = 0 then t₀ else t₁) ≤ n := by split_ifs <;> assumption
    have huD : toroidalProj hmpos u ∈
        toroidalTruncSphere m (inducedCompVerts Sbar D) (if p.1 = 0 then t₀ else t₁) := by
      obtain ⟨c, hcC, hdc⟩ := mem_truncSphere.mp hup
      have hc_inf : Combinatorics.Grid.intLInfDist u c ≤ 1 :=
        ((truncDist_le_iff_of_le htle u c).mp hdc).1
      have hdc_eq := (toroidalTruncDist_lift hm u (toroidalProj hmpos c)).2 c hc_inf
      exact mem_toroidalTruncSphere.mpr ⟨toroidalProj hmpos c, hD_eq ▸ ⟨c, hcC, rfl⟩, hdc_eq ▸ hdc⟩
    refine ⟨⟨p.1, D⟩, ⟨hisoD, huD⟩, fun ⟨i', D'⟩ ⟨hiso', huD'⟩ ↦ ?_⟩
    have htle' : (if i' = 0 then t₀ else t₁) ≤ n := by split_ifs <;> assumption
    obtain ⟨y, hyD', hdy⟩ := mem_toroidalTruncSphere.mp huD'
    obtain ⟨w, ⟨hw_proj, hw_inf⟩, -⟩ := (toroidalTruncDist_lift hm u y).1 (hdy.trans htle')
    have hySbar : y ∈ Sbar := inducedCompVerts_subset Sbar D' hyD'
    have hwS : w ∈ S := (toroidalProj_mem_image_iff hmpos hp w).mp (hw_proj.symm ▸ hySbar)
    have hdw_eq := (toroidalTruncDist_lift hm u y).2 w hw_inf
    rw [hw_proj] at hdw_eq
    let Cw := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨w, hwS⟩
    have hwCw : w ∈ inducedCompVerts S Cw := mem_inducedCompVerts.mpr ⟨hwS, rfl⟩
    obtain ⟨D_w, hDw_eq, hiso_Cw⟩ := hfwd Cw
    have hyDw : y ∈ inducedCompVerts Sbar D_w := hDw_eq ▸ ⟨w, hwCw, hw_proj⟩
    have hD'_eq_Dw : D' = D_w := by
      by_contra hne
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_inducedCompVerts (G := toroidalGrid n m) Sbar (Set.mem_univ D')
          (Set.mem_univ D_w) hne) hyD' hyDw
    obtain ⟨iw, zw, hzw⟩ := hcomp Cw
    have hi_eq : iw = i' := hiso_not_both hzw hiso_Cw (hD'_eq_Dw ▸ hiso')
    have hzw' : inducedCompVerts S Cw = (· + zw) '' (if i' = 0 then H₀ else H₁) := hi_eq ▸ hzw
    have huCw : u ∈ truncSphere (inducedCompVerts S Cw) (if i' = 0 then t₀ else t₁) :=
      mem_truncSphere.mpr ⟨w, hwCw, hdw_eq ▸ hdy⟩
    have hp_eq := hpuniq ⟨i', Cw⟩ ⟨⟨zw, hzw'⟩, huCw⟩
    have hi'_eq : i' = p.1 := congrArg Prod.fst hp_eq
    have hCw_eq : Cw = p.2 := congrArg Prod.snd hp_eq
    have hyD : y ∈ inducedCompVerts Sbar D := by
      rw [hD_eq, ← hCw_eq]; exact ⟨w, hwCw, hw_proj⟩
    have hD'_eq_D : D' = D := by
      by_contra hne
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_inducedCompVerts (G := toroidalGrid n m) Sbar (Set.mem_univ D')
          (Set.mem_univ D) hne) hyD' hyD
    exact Prod.ext hi'_eq hD'_eq_D
  · rintro ⟨i, D⟩ hisoD huD
    have htle : (if i = 0 then t₀ else t₁) ≤ n := by split_ifs <;> assumption
    obtain ⟨y₀, hy₀D, hdy₀⟩ := mem_toroidalTruncSphere.mp huD
    obtain ⟨w₀, ⟨hw₀_proj, hw₀_inf⟩, -⟩ := (toroidalTruncDist_lift hm u y₀).1 (hdy₀.trans htle)
    have hy₀Sbar : y₀ ∈ Sbar := inducedCompVerts_subset Sbar D hy₀D
    have hw₀S : w₀ ∈ S := (toroidalProj_mem_image_iff hmpos hp w₀).mp (hw₀_proj.symm ▸ hy₀Sbar)
    have hdw₀_eq := (toroidalTruncDist_lift hm u y₀).2 w₀ hw₀_inf
    rw [hw₀_proj] at hdw₀_eq
    let Cw := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨w₀, hw₀S⟩
    have hw₀Cw : w₀ ∈ inducedCompVerts S Cw := mem_inducedCompVerts.mpr ⟨hw₀S, rfl⟩
    obtain ⟨D_w, hDw_eq, hiso_Cw⟩ := hfwd Cw
    have hy₀Dw : y₀ ∈ inducedCompVerts Sbar D_w := hDw_eq ▸ ⟨w₀, hw₀Cw, hw₀_proj⟩
    have hD_eq_Dw : D = D_w := by
      by_contra hne
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_inducedCompVerts (G := toroidalGrid n m) Sbar (Set.mem_univ D)
          (Set.mem_univ D_w) hne) hy₀D hy₀Dw
    have hD_proj : inducedCompVerts Sbar D = toroidalProj hmpos '' inducedCompVerts S Cw :=
      hD_eq_Dw ▸ hDw_eq
    obtain ⟨iw, zw, hzw⟩ := hcomp Cw
    have hi_eq : iw = i := hiso_not_both hzw hiso_Cw (hD_eq_Dw ▸ hisoD)
    have hzw' : inducedCompVerts S Cw = (· + zw) '' (if i = 0 then H₀ else H₁) := hi_eq ▸ hzw
    have huCw : u ∈ truncSphere (inducedCompVerts S Cw) (if i = 0 then t₀ else t₁) :=
      mem_truncSphere.mpr ⟨w₀, hw₀Cw, hdw₀_eq ▸ hdy₀⟩
    obtain ⟨s, ⟨hsCw, hsmin⟩, hsuniq⟩ := (hS.2.2.2.2.2 u).2 ⟨i, Cw⟩ ⟨zw, hzw'⟩ huCw
    have hds_le : truncDist u s ≤ (if i = 0 then t₀ else t₁) :=
      (hsmin w₀ hw₀Cw).trans (hdw₀_eq ▸ hdy₀)
    have hs_inf : Combinatorics.Grid.intLInfDist u s ≤ 1 :=
      ((truncDist_le_iff_of_le htle u s).mp hds_le).1
    have hds_eq : toroidalTruncDist m (toroidalProj hmpos u) (toroidalProj hmpos s) =
        truncDist u s := (toroidalTruncDist_lift hm u (toroidalProj hmpos s)).2 s hs_inf
    refine ⟨toroidalProj hmpos s, ⟨hD_proj ▸ ⟨s, hsCw, rfl⟩, fun y' hy'D ↦ ?_⟩,
      fun y' ⟨hy'D, hy'min⟩ ↦ ?_⟩
    · by_cases hle_n : toroidalTruncDist m (toroidalProj hmpos u) y' ≤ n
      · obtain ⟨w', ⟨hw'_proj, hw'_inf⟩, -⟩ := (toroidalTruncDist_lift hm u y').1 hle_n
        obtain ⟨c', hc'Cw, hc'_proj⟩ := hD_proj ▸ hy'D
        have hdvd := (toroidalProj_eq_iff hmpos w' c').mp (hw'_proj.trans hc'_proj.symm)
        have hw'_eq_c' : w' = c' := eq_of_dvd_of_width_add_three_le hmpos hs_inf hw'_inf
          (hwidth Cw s hsCw c' hc'Cw) hdvd
        have hdw'_eq := (toroidalTruncDist_lift hm u y').2 w' hw'_inf
        rw [hw'_proj] at hdw'_eq; rw [hds_eq, hdw'_eq, hw'_eq_c']
        exact hsmin c' hc'Cw
      · rw [hds_eq]; have := hds_le.trans htle; omega
    · have hle_s : toroidalTruncDist m (toroidalProj hmpos u) y' ≤ truncDist u s :=
        hds_eq ▸ hy'min (toroidalProj hmpos s) (hD_proj ▸ ⟨s, hsCw, rfl⟩)
      have hle_n : toroidalTruncDist m (toroidalProj hmpos u) y' ≤ n :=
        hle_s.trans (hds_le.trans htle)
      obtain ⟨w', ⟨hw'_proj, hw'_inf⟩, -⟩ := (toroidalTruncDist_lift hm u y').1 hle_n
      obtain ⟨c', hc'Cw, hc'_proj⟩ := hD_proj ▸ hy'D
      have hdvd := (toroidalProj_eq_iff hmpos w' c').mp (hw'_proj.trans hc'_proj.symm)
      have hw'_eq_c' : w' = c' := eq_of_dvd_of_width_add_three_le hmpos hs_inf hw'_inf
        (hwidth Cw s hsCw c' hc'Cw) hdvd
      have hdw'_eq := (toroidalTruncDist_lift hm u y').2 w' hw'_inf
      rw [hw'_proj, hw'_eq_c'] at hdw'_eq
      have hc'_eq_s : c' = s :=
        hsuniq c' ⟨hc'Cw, fun s' hs'Cw ↦ (hdw'_eq ▸ hle_s).trans (hsmin s' hs'Cw)⟩
      exact hc'_proj.symm.trans (congrArg (toroidalProj hmpos) hc'_eq_s)

end ToroidalQuotientSection

end Papers.arxiv_2107_13615
