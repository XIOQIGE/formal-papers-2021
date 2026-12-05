module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Salkinder, "$n \times n \times n$
   Rubik's Cubes and God's Number", arXiv:2112.08602, https://arxiv.org/abs/2112.08602. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08602.PureMoveWords

/-!
# Pure Subgroups of $\mathbf{G}_n$ and Sufficiency of the First Law (Theorems 10–18)

This module defines the seven pure permutation and orientation subgroups $\mathbf{C}, \mathbf{E}_S,
\mathbf{Z}_{C_i}, \mathbf{Z}_{E_{i,j}}, \mathbf{E}_{C_i}, \mathbf{O}_C, \mathbf{O}_E \le
\mathbf{G}_n$, proves pairwise commutation across distinct cubie orbits (`main.tex:522`), classifies
all seven pure subgroups up to group isomorphism (**Theorems 10–16**, including the sharp boundary
cases $n = 2$ for Theorem 10 and $n = 4$ vs. even $n \ge 6$ for Theorem 14), and establishes
sufficiency of the First Law of Cubology for odd and even cubes (**Theorems 17–18**,
 and ).
-/

@[expose] public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Section 3.2 Pure Subgroups of $\mathbf{G}_n$ and Pairwise Commutation -/

/-- Pure corner-permutation subgroup $\mathbf{C} \le \mathbf{G}_n$ (`main.tex:520-526`): all valid
cube moves permuting corners without twisting them and fixing all other orbits. -/
noncomputable def CornerOnlySubgroup {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (Sticker n)) :=
  CubeGroup n ⊓ (pureCornerPermHom hn).range

/-- Pure single-edge-permutation subgroup $\mathbf{E}_S \le \mathbf{G}_n$ (`main.tex:520, 583`). -/
noncomputable def SingleEdgeOnlySubgroup {n : ℕ} (hn : 2 ≤ n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  CubeGroup n ⊓ (pureSingleEdgePermHom hn).range

/-- Pure center-corner subgroup $\mathbf{Z}_{C_i} \le \mathbf{G}_n$ on internal slice `i`
(`main.tex:520, 629`). -/
noncomputable def CenterCornerOnlySubgroup {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  CubeGroup n ⊓ (embedCenterCornerPerm hn i).range

/-- Pure center-edge subgroup $\mathbf{Z}_{E_{i,j}} \le \mathbf{G}_n$ on chiral orbit `p = (i, j)`
(`main.tex:520, 692`). -/
noncomputable def CenterEdgeOnlySubgroup {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  CubeGroup n ⊓ (embedCenterEdgePerm hn p).range

/-- Pure coupled-edge-permutation subgroup $\mathbf{E}_{C_i} \le \mathbf{G}_n$ on internal slice `i`
(`main.tex:520, 768`). -/
noncomputable def CoupledEdgeOnlySubgroup {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  CubeGroup n ⊓ (pureCoupledEdgePermHom hn i).range

/-- Pure corner-orientation subgroup $\mathbf{O}_C \le \mathbf{G}_n$ (`main.tex:521, 838`). -/
noncomputable def CornerOrientSubgroup {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (Sticker n)) :=
  CubeGroup n ⊓ (pureCornerOrientHom hn).range

/-- Pure single-edge-orientation subgroup $\mathbf{O}_E \le \mathbf{G}_n$ (`main.tex:521, 899`). -/
noncomputable def SingleEdgeOrientSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Subgroup (Equiv.Perm (Sticker n)) :=
  CubeGroup n ⊓ (pureSingleEdgeOrientHom hn).range

/-- Scoped typeclass instance `instFintypeCornerOnlySubgroup`. -/
noncomputable scoped instance instFintypeCornerOnlySubgroup {n : ℕ} (hn : 2 ≤ n) :
    Fintype (CornerOnlySubgroup hn) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeSingleEdgeOnlySubgroup`. -/
noncomputable scoped instance instFintypeSingleEdgeOnlySubgroup {n : ℕ} (hn : 2 ≤ n) :
    Fintype (SingleEdgeOnlySubgroup hn) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeCenterCornerOnlySubgroup`. -/
noncomputable scoped instance instFintypeCenterCornerOnlySubgroup {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) : Fintype (CenterCornerOnlySubgroup hn i) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeCenterEdgeOnlySubgroup`. -/
noncomputable scoped instance instFintypeCenterEdgeOnlySubgroup {n : ℕ} (hn : 2 ≤ n)
    (p : CenterEdgeOrbitIdx n) : Fintype (CenterEdgeOnlySubgroup hn p) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeCoupledEdgeOnlySubgroup`. -/
noncomputable scoped instance instFintypeCoupledEdgeOnlySubgroup {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) : Fintype (CoupledEdgeOnlySubgroup hn i) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeCornerOrientSubgroup`. -/
noncomputable scoped instance instFintypeCornerOrientSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Fintype (CornerOrientSubgroup hn) := Fintype.ofFinite _

/-- Scoped typeclass instance `instFintypeSingleEdgeOrientSubgroup`. -/
noncomputable scoped instance instFintypeSingleEdgeOrientSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Fintype (SingleEdgeOrientSubgroup hn) := Fintype.ofFinite _

/-- Pairwise commutation across distinct cubie-orbit subgroups (`main.tex:522`): any two sticker
permutations supported on disjoint subsets of `OrbitSticker n` commute. -/
theorem commute_of_disjoint_orbitSticker {n : ℕ} (hn : 2 ≤ n) {u v : Equiv.Perm (Sticker n)}
    (hdisj : ∀ x : OrbitSticker n,
      (orbitPermEquiv hn).symm u x = x ∨ (orbitPermEquiv hn).symm v x = x) :
    Commute u v := by
  rw [commute_iff_eq]
  apply (orbitPermEquiv hn).symm.injective
  simp only [map_mul]
  let u' := (orbitPermEquiv hn).symm u
  let v' := (orbitPermEquiv hn).symm v
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply]
  rcases hdisj x with hux | hvx
  · rw [hux]
    rcases hdisj (v' x) with huv | hvv
    · exact huv
    · have hv : v' x = x := v'.injective hvv
      rw [hv, hux]
  · rw [hvx]
    rcases hdisj (u' x) with huu | hvu
    · have hu : u' x = x := u'.injective huu
      rw [hu, hvx]
    · exact hvu.symm

theorem commute_embedCorner_embedSingleEdge {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm CornerSticker) (τ : Equiv.Perm SingleEdgeSticker) :
    Commute (embedCornerPerm hn σ) (embedSingleEdgePerm hn τ) := by
  rw [commute_iff_eq, embedCornerPerm_apply, embedSingleEdgePerm_apply, ← map_mul, ← map_mul]
  apply congrArg (orbitPermEquiv hn)
  apply Equiv.Perm.ext
  intro x
  cases x
  all_goals simp

theorem commute_embedCoupledEdge_ne {n : ℕ} (hn : 2 ≤ n) {i j : CoupledSliceIdx n} (hij : i ≠ j)
    (σ : Equiv.Perm CoupledEdgeSticker) (τ : Equiv.Perm CoupledEdgeSticker) :
    Commute (embedCoupledEdgePerm hn i σ) (embedCoupledEdgePerm hn j τ) := by
  rw [commute_iff_eq, embedCoupledEdgePerm_apply, embedCoupledEdgePerm_apply, ← map_mul, ← map_mul]
  apply congrArg (orbitPermEquiv hn)
  apply Equiv.Perm.ext
  intro x
  cases x with
  | coupledEdge k s =>
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hij.symm]
      · simp [hki, hkj]
  | _ => simp

/-! ### General Subgroup Isomorphism Helpers -/

/-- General characterization of an intersection `N ⊓ φ.range` when `φ` is injective. -/
noncomputable def infRangeMulEquiv {A G : Type*} [Group A] [Group G]
    (φ : A →* G) (hφ : Function.Injective φ) (N : Subgroup G) (K : Subgroup A)
    (hsuff : ∀ a ∈ K, φ a ∈ N) (hnec : ∀ a : A, φ a ∈ N → a ∈ K) :
    (N ⊓ φ.range : Subgroup G) ≃* K := by
  have heq : N ⊓ φ.range = K.map φ := by
    ext g
    simp only [Subgroup.mem_inf, MonoidHom.mem_range, Subgroup.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨hgN, a, rfl⟩
      exact ⟨a, hnec a hgN, rfl⟩
    · rintro ⟨a, haK, rfl⟩
      exact ⟨hsuff a haK, a, rfl⟩
  exact (MulEquiv.subgroupCongr heq).trans (K.equivMapOfInjective φ hφ).symm

/-- Conjugation isomorphism between alternating groups induced by a bijection `e : α ≃ β`. -/
noncomputable def altCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) : alternatingGroup α ≃* alternatingGroup β where
  toFun σ := ⟨e.permCongr σ.1, by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp σ.2⟩
  invFun τ := ⟨e.symm.permCongr τ.1, by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp τ.2⟩
  left_inv σ := Subtype.ext (by ext a; simp)
  right_inv τ := Subtype.ext (by ext b; simp)
  map_mul' σ₁ σ₂ := Subtype.ext (map_mul e.permCongrHom σ₁.1 σ₂.1)

/-! ### Theorems 10–16: Isomorphism Classification of Pure Subgroups of $\mathbf{G}_n$ -/

/-- **Theorem 10** (`main.tex:524-526`): for every cube size
$n \ge 3$ (covering all odd $n \ge 3$ and all even $n \ge 4$), the pure corner-permutation subgroup
$\mathbf{C}$ is isomorphic to $\mathcal{A}_8$. -/
noncomputable def cornerOnlySubgroup_mulEquiv_alternating {n : ℕ} (hn : 3 ≤ n) :
    CornerOnlySubgroup (by omega : 2 ≤ n) ≃* alternatingGroup (Fin 8) := by
  have h2n : 2 ≤ n := by omega
  refine (infRangeMulEquiv (pureCornerPermHom h2n) (pureCornerPermHom_injective h2n) (CubeGroup n)
    (alternatingGroup CornerPos)
    (fun _ hσ ↦ pureCornerPerm_mem_cubeGroup_of_alternating h2n hσ) ?_).trans
    (altCongr (Fintype.equivFinOfCardEq card_cornerPos))
  intro σ hσ
  rw [Equiv.Perm.mem_alternatingGroup]
  have hcfg := configTupleOf_of_orbitTuple h2n (⟨1, σ⟩, 1, 1, 1, 1)
    (pureCornerPerm_eq_orbitTuple h2n σ) (cubeGroup_le_configGroup n hσ)
  rcases Nat.even_or_odd n with heven | hodd
  · have h4n : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
    let i₀ : CoupledSliceIdx n := ⟨⟨1, by omega⟩, le_rfl⟩
    have hinv := (cubeGroup_invariants h2n hσ).1 i₀
    rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg] at hinv
    simpa using hinv
  · have hinv := (firstLaw_necessary_odd hn hodd hσ).1
    rw [cornerPermHom_apply, singleEdgePermHom_apply, hcfg] at hinv
    simpa using hinv

/-- Odd-cube specialization $\mathbf{C}_{\mathrm{odd}} \cong \mathcal{A}_8$ of **Theorem 10**
(`main.tex:524-526`). -/
noncomputable def cornerOnlySubgroup_odd_mulEquiv {n : ℕ} (hn : 3 ≤ n) (_hodd : Odd n) :
    CornerOnlySubgroup (by omega : 2 ≤ n) ≃* alternatingGroup (Fin 8) :=
  cornerOnlySubgroup_mulEquiv_alternating hn

/-- Even-cube specialization $\mathbf{C}_{\mathrm{even}} \cong \mathcal{A}_8$ ($n \ge 4$) of
**Theorem 10** (`main.tex:524-526`). -/
noncomputable def cornerOnlySubgroup_even_ge_four_mulEquiv {n : ℕ} (hn : 4 ≤ n) (_heven : Even n) :
    CornerOnlySubgroup (by omega : 2 ≤ n) ≃* alternatingGroup (Fin 8) :=
  cornerOnlySubgroup_mulEquiv_alternating (by omega)

/-- Sharp boundary case $n = 2$ (Pocket Cube) for **Theorem 10**
(`main.tex:524-526, 1024`): because a $2 \times 2 \times 2$
cube has no edges or centers to lock corner parity, an outer quarter-turn induces an odd 4-cycle on
corners with zero Z-polar twist, giving $\mathbf{C}_2 \cong \mathbf{S}_8$. -/
noncomputable def cornerOnlySubgroup_two_mulEquiv_symm :
    CornerOnlySubgroup (by decide : 2 ≤ 2) ≃* Equiv.Perm (Fin 8) := by
  have hn2 : 2 ≤ 2 := by decide
  have hF_lift : liftCornerPosHom (cornerPosTurn .F) = cornerFaceTurn .F := by
    apply Equiv.Perm.ext
    rintro ⟨⟨bx, by_, bz⟩, o⟩
    cases bx
    all_goals cases by_
    all_goals cases bz
    all_goals fin_cases o
    all_goals rfl
  have hF_mem : pureCornerPermHom hn2 (cornerPosTurn .F) ∈ CubeGroup 2 := by
    have heq : pureCornerPermHom hn2 (cornerPosTurn .F) = sliceTurn 2 .F ⟨0, by decide⟩ := by
      rw [pureCornerPermHom_def, MonoidHom.comp_apply, hF_lift]
      obtain ⟨e1, _, _, _, _, _⟩ := embedCornerPerm_equiv hn2 (cornerFaceTurn .F)
      obtain ⟨o1, _, _, _, _, _⟩ := outerTurn_equiv hn2 .F
      refine perm_ext_of_orbitToSticker hn2
        (fun s ↦ (e1 s).trans (o1 s).symm)
        (fun hodd _ ↦ (Nat.not_odd_iff_even.mpr (by decide) hodd).elim)
        (fun i _ ↦ by have := i.2; have := i.1.2; omega)
        (fun i _ ↦ by have := i.2; have := i.1.2; omega)
        (fun p _ ↦ by have := p.1.1.2; have := p.1.1.1.2; omega)
        (fun hodd _ ↦ (Nat.not_odd_iff_even.mpr (by decide) hodd).elim)
    rw [heq]
    exact sliceTurn_mem_cubeGroup 2 .F ⟨0, by decide⟩
  have hsuff : ∀ σ ∈ (⊤ : Subgroup (Equiv.Perm CornerPos)),
      pureCornerPermHom hn2 σ ∈ CubeGroup 2 := by
    intro σ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · exact pureCornerPerm_mem_cubeGroup_of_alternating hn2
        (Equiv.Perm.mem_alternatingGroup.mpr hs)
    · have heven : σ * (cornerPosTurn .F)⁻¹ ∈ alternatingGroup CornerPos := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hs, cornerPosTurn_sign .F]
        decide
      have hmul : σ = (σ * (cornerPosTurn .F)⁻¹) * cornerPosTurn .F := by group
      rw [hmul, map_mul]
      exact (CubeGroup 2).mul_mem (pureCornerPerm_mem_cubeGroup_of_alternating hn2 heven) hF_mem
  exact ((infRangeMulEquiv (pureCornerPermHom hn2) (pureCornerPermHom_injective hn2) (CubeGroup 2)
    ⊤ hsuff (fun _ _ ↦ Subgroup.mem_top _)).trans Subgroup.topEquiv).trans
    (Fintype.equivFinOfCardEq card_cornerPos).permCongrHom

/-- **Theorem 11** (`main.tex:583-585`): on any odd
$n \times n \times n$ Rubik's Cube ($n \ge 3$), the pure single-edge subgroup $\mathbf{E}_S$ is
isomorphic to $\mathcal{A}_{12}$. -/
noncomputable def singleEdgeOnlySubgroup_mulEquiv_alternating {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    SingleEdgeOnlySubgroup (by omega : 2 ≤ n) ≃* alternatingGroup (Fin 12) := by
  have h2n : 2 ≤ n := by omega
  refine (infRangeMulEquiv (pureSingleEdgePermHom h2n) (pureSingleEdgePermHom_injective h2n hodd)
    (CubeGroup n) (alternatingGroup SingleEdgePos)
    (fun _ hτ ↦ pureSingleEdgePerm_mem_cubeGroup_of_alternating hn hodd hτ) ?_).trans
    (altCongr (Fintype.equivFinOfCardEq card_singleEdgePos))
  intro τ hτ
  rw [Equiv.Perm.mem_alternatingGroup]
  have hcfg := configTupleOf_of_orbitTuple h2n (1, fun _ ↦ ⟨1, τ⟩, 1, 1, 1)
    (pureSingleEdgePerm_eq_orbitTuple h2n τ) (cubeGroup_le_configGroup n hτ)
  have hinv := (firstLaw_necessary_odd hn hodd hτ).1
  rw [cornerPermHom_apply, singleEdgePermHom_apply, hcfg] at hinv
  simpa using hinv.symm

/-- **Theorem 12** (`main.tex:629-631`): for each
internal slice `i`, the pure center-corner subgroup $\mathbf{Z}_{C_i}$ is isomorphic to
$\mathcal{A}_{24}$. -/
noncomputable def centerCornerOnlySubgroup_mulEquiv_alternating {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) :
    CenterCornerOnlySubgroup hn i ≃* alternatingGroup (Fin 24) := by
  refine (infRangeMulEquiv (embedCenterCornerPerm hn i) (embedCenterCornerPerm_injective hn i)
    (CubeGroup n) (alternatingGroup CenterCornerPos)
    (fun _ hρ ↦ embedCenterCorner_mem_cubeGroup_of_alternating hn i hρ) ?_).trans
    (altCongr (Fintype.equivFinOfCardEq card_centerCornerPos))
  intro ρ hρ
  rw [Equiv.Perm.mem_alternatingGroup]
  have hcfg := configTupleOf_of_orbitTuple hn (1, 1, 1, Pi.mulSingle i ρ, 1)
    (embedCenterCornerPerm_eq_orbitTuple hn i ρ) (cubeGroup_le_configGroup n hρ)
  have hinv := (cubeGroup_invariants hn hρ).1 i
  rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg] at hinv
  simpa using hinv.symm

/-- **Theorem 13** (`main.tex:692-694`): for each
center-edge orbit `p = (i, j)`, the pure center-edge subgroup $\mathbf{Z}_{E_{i,j}}$ is isomorphic
to $\mathcal{A}_{24}$. -/
noncomputable def centerEdgeOnlySubgroup_mulEquiv_alternating {n : ℕ} (hn : 2 ≤ n)
    (p : CenterEdgeOrbitIdx n) :
    CenterEdgeOnlySubgroup hn p ≃* alternatingGroup (Fin 24) := by
  refine (infRangeMulEquiv (embedCenterEdgePerm hn p) (embedCenterEdgePerm_injective hn p)
    (CubeGroup n) (alternatingGroup CenterEdgePos)
    (fun _ hρ ↦ embedCenterEdge_mem_cubeGroup_of_alternating hn p hρ) ?_).trans
    (altCongr (Fintype.equivFinOfCardEq card_centerEdgePos))
  intro ρ hρ
  rw [Equiv.Perm.mem_alternatingGroup]
  let gc : ConfigGroup n := ⟨embedCenterEdgePerm hn p ρ, cubeGroup_le_configGroup n hρ⟩
  have hcfg : configTupleOf hn gc = (1, 1, 1, 1, Pi.mulSingle p ρ) :=
    configTupleOf_of_orbitTuple hn (1, 1, 1, 1, Pi.mulSingle p ρ)
      (embedCenterEdgePerm_eq_orbitTuple hn p ρ) (cubeGroup_le_configGroup n hρ)
  have hsj : coupledSliceSignHom hn p.1.2 gc = 1 := by
    by_cases hj : p.1.2.1.1 < n / 2
    · let ic : CoupledSliceIdx n := ⟨⟨p.1.2.1.1, hj⟩, p.1.2.2⟩
      rw [coupledSliceSignHom_apply_lt hn p.1.2 hj gc, coupledEdgePermHom_apply hn ic gc, hcfg]
      simp
    · exact coupledSliceSignHom_apply_not_lt hn p.1.2 hj gc
  have hinv := (cubeGroup_invariants hn hρ).2.1 p
  change Equiv.Perm.sign (centerEdgePermHom hn p gc) =
    Equiv.Perm.sign (cornerPermHom hn gc) *
      Equiv.Perm.sign (coupledEdgePermHom hn p.1.1 gc) *
      coupledSliceSignHom hn p.1.2 gc at hinv
  rw [hsj, centerEdgePermHom_apply, cornerPermHom_apply, coupledEdgePermHom_apply, hcfg] at hinv
  simpa using hinv

theorem coupledEdgeOnly_mem_alternating_of_exists_centerSlice {n : ℕ} (hn : 2 ≤ n)
    (i : CoupledSliceIdx n) (j : CenterSliceIdx n) (hne : i.1.1 ≠ j.1.1)
    {τ : Equiv.Perm CoupledEdgePos} (hτ : pureCoupledEdgePermHom hn i τ ∈ CubeGroup n) :
    τ ∈ alternatingGroup CoupledEdgePos := by
  rw [Equiv.Perm.mem_alternatingGroup]
  let p : CenterEdgeOrbitIdx n := ⟨(i, j), hne⟩
  let gc : ConfigGroup n := ⟨pureCoupledEdgePermHom hn i τ, cubeGroup_le_configGroup n hτ⟩
  have hcfg : configTupleOf hn gc = (1, 1, Pi.mulSingle i ⟨1, τ⟩, 1, 1) :=
    configTupleOf_of_orbitTuple hn _ (pureCoupledEdgePerm_eq_orbitTuple hn i τ) gc.2
  have hsj : coupledSliceSignHom hn p.1.2 gc = 1 := by
    by_cases hj : j.1.1 < n / 2
    · let ic : CoupledSliceIdx n := ⟨⟨j.1.1, hj⟩, j.2⟩
      have hic_ne : ic ≠ i := fun h ↦ hne (congrArg (fun x : CoupledSliceIdx n ↦ x.1.1) h).symm
      rw [coupledSliceSignHom_apply_lt hn j hj gc, coupledEdgePermHom_apply hn ic gc, hcfg]
      simp [hic_ne]
    · exact coupledSliceSignHom_apply_not_lt hn j hj gc
  have hinv := (cubeGroup_invariants hn hτ).2.1 p
  change Equiv.Perm.sign (centerEdgePermHom hn p gc) =
    Equiv.Perm.sign (cornerPermHom hn gc) *
      Equiv.Perm.sign (coupledEdgePermHom hn i gc) *
      coupledSliceSignHom hn p.1.2 gc at hinv
  rw [hsj, centerEdgePermHom_apply, cornerPermHom_apply, coupledEdgePermHom_apply, hcfg] at hinv
  simpa using hinv.symm

/-- **Theorem 14 (Odd Cubes)** (`main.tex:768-770`): on
any odd $n \times n \times n$ Rubik's Cube, for each internal slice `i`, the pure coupled-edge
subgroup $\mathbf{E}_{C_i,\mathrm{odd}}$ is isomorphic to $\mathcal{A}_{24}$. -/
noncomputable def coupledEdgeOnlySubgroup_odd_mulEquiv_alternating {n : ℕ} (hn : 2 ≤ n)
    (hodd : Odd n) (i : CoupledSliceIdx n) :
    CoupledEdgeOnlySubgroup hn i ≃* alternatingGroup (Fin 24) := by
  refine (infRangeMulEquiv (pureCoupledEdgePermHom hn i) (pureCoupledEdgePermHom_injective hn i)
    (CubeGroup n) (alternatingGroup CoupledEdgePos)
    (fun _ hτ ↦ pureCoupledEdgePerm_mem_cubeGroup_of_alternating hn i hτ) ?_).trans
    (altCongr (Fintype.equivFinOfCardEq card_coupledEdgePos))
  intro τ hτ
  have hlt : n / 2 < (n + 1) / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  have hge : 1 ≤ n / 2 := by have := i.2; have := i.1.2; omega
  let j : CenterSliceIdx n := ⟨⟨n / 2, hlt⟩, hge⟩
  exact coupledEdgeOnly_mem_alternating_of_exists_centerSlice hn i j (ne_of_lt i.1.2) hτ

/-- **Theorem 14 ($n = 4$ Cube)** (`main.tex:768-770`):
on the $4 \times 4 \times 4$ Rubik's Cube (where no center-edge orbits exist), the pure coupled-edge
subgroup $\mathbf{E}_{C_1}$ achieves the full symmetric group $\mathbf{S}_{24}$. -/
noncomputable def coupledEdgeOnlySubgroup_four_mulEquiv_symm (i : CoupledSliceIdx 4) :
    CoupledEdgeOnlySubgroup (by decide : 2 ≤ 4) i ≃* Equiv.Perm (Fin 24) := by
  have hn4 : 2 ≤ 4 := by decide
  have hi0 : i.1.1 ≠ 0 := by have := i.2; omega
  let outer : Face → Equiv.Perm (Sticker 4) := fun f ↦ sliceTurn 4 f ⟨0, by decide⟩
  let inner : Face → Equiv.Perm (Sticker 4) := fun f ↦
    sliceTurn 4 f ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.div_le_self 4 2)⟩
  have houter_mem : ∀ f, outer f ∈ CubeGroup 4 :=
    fun f ↦ sliceTurn_mem_cubeGroup 4 f ⟨0, by decide⟩
  have hinner_mem : ∀ f, inner f ∈ CubeGroup 4 := fun f ↦ sliceTurn_mem_cubeGroup 4 f i.1
  let τ_odd := oddCoupledWord coupledEdgeOuterPosTurn coupledEdgeSlicePosTurn
  let ρ_cc := oddCoupledWord centerCornerOuterTurn centerCornerSliceTurn
  have hw_mem : oddCoupledWord outer inner ∈ CubeGroup 4 := by
    rw [cubeGroup_eq_closure] at houter_mem hinner_mem ⊢
    rw [oddCoupledWord]
    refine seqConj_mem_closure ?_ ?_
    · refine seqPerm_mem_closure fun g hg ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact Subgroup.pow_mem _ (houter_mem .R) 2
      · exact Subgroup.pow_mem _ (hinner_mem .R) 2
      · exact Subgroup.pow_mem _ (houter_mem .B) 2
    · refine seqPerm_mem_closure fun g hg ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Subgroup.pow_mem _ (houter_mem .U) 2
      · exact hinner_mem .L
      · exact Subgroup.pow_mem _ (houter_mem .U) 2
      · exact Subgroup.inv_mem _ (hinner_mem .R)
      · exact Subgroup.pow_mem _ (houter_mem .U) 2
      · exact hinner_mem .R
      · exact Subgroup.pow_mem _ (houter_mem .U) 2
      · exact Subgroup.pow_mem _ (houter_mem .F) 2
      · exact hinner_mem .R
      · exact Subgroup.pow_mem _ (houter_mem .F) 2
      · exact Subgroup.inv_mem _ (hinner_mem .L)
  have hcc_inv_mem : embedCenterCornerPerm hn4 i ρ_cc⁻¹ ∈ CubeGroup 4 := by
    refine embedCenterCorner_mem_cubeGroup_of_alternating hn4 i ?_
    rw [Equiv.Perm.mem_alternatingGroup, map_inv, oddCoupledCenterCorner_sign, inv_one]
  have hodd_mem : pureCoupledEdgePermHom hn4 i τ_odd ∈ CubeGroup 4 := by
    have heq : pureCoupledEdgePermHom hn4 i τ_odd =
        oddCoupledWord outer inner * embedCenterCornerPerm hn4 i ρ_cc⁻¹ := by
      have huniq : ∀ j : CoupledSliceIdx 4, j = i := fun j ↦ by
        apply Subtype.ext; apply Fin.ext
        have := j.2; have := j.1.2; have := i.2; have := i.1.2; omega
      have hlift : liftCoupledEdgePosHom τ_odd = oddCoupledCoupled := by
        simp only [oddCoupledCoupled_def, τ_odd, oddCoupledWord_def, map_seqConj, map_seqPerm,
          List.map_cons, List.map_nil, map_pow, map_inv, coupledEdgeOuterTurn_eq_lift,
          coupledEdgeSliceTurn_eq_lift]
      rw [pureCoupledEdgePermHom_def, MonoidHom.comp_apply, hlift]
      obtain ⟨e1, _, e3, e4, _, _⟩ := embedCoupledEdgePerm_equiv hn4 i oddCoupledCoupled
      obtain ⟨c1, _, c3, c4, _, _⟩ := embedCenterCornerPerm_equiv hn4 i ρ_cc⁻¹
      refine perm_ext_of_orbitToSticker hn4
        (fun s ↦ (e1 s).trans (by
          have hw := ((IsEquivOn.oddCoupledWord (fun f ↦ (outerTurn_equiv hn4 f).1)
            (fun f ↦ (innerTurn_equiv hn4 f i.1 hi0).1)).mul c1) s
          rw [oddCoupledWord_corner, mul_one] at hw; exact hw.symm))
        (fun hodd _ ↦ (Nat.not_odd_iff_even.mpr (by decide) hodd).elim)
        (fun j s ↦ (e3 j s).trans (by
          have hw := ((IsEquivOn.oddCoupledWord (fun f ↦ (outerTurn_equiv hn4 f).2.2.1 j)
            (fun f ↦ (innerTurn_equiv hn4 f i.1 hi0).2.2.1 j)).mul (c3 j)) s
          rw [huniq j] at hw ⊢
          simp only [↓reduceIte, mul_one] at hw ⊢
          exact hw.symm))
        (fun j p ↦ (e4 j p).trans (by
          have hw := ((IsEquivOn.oddCoupledWord (fun f ↦ (outerTurn_equiv hn4 f).2.2.2.1 j)
            (fun f ↦ (innerTurn_equiv hn4 f i.1 hi0).2.2.2.1 j)).mul (c4 j)) p
          rw [huniq j] at hw ⊢
          simp only [↓reduceIte] at hw
          have hcanc : oddCoupledWord centerCornerOuterTurn
              (fun f ↦ centerCornerSliceTurn f) * ρ_cc⁻¹ = 1 := mul_inv_cancel ρ_cc
          rw [hcanc] at hw
          exact hw.symm))
        (fun p _ ↦ by
          have := p.1.1.2; have := p.1.1.1.2; have := p.1.2.2; have := p.1.2.1.2
          exact (p.2 (by omega)).elim)
        (fun hodd _ ↦ (Nat.not_odd_iff_even.mpr (by decide) hodd).elim)
    rw [heq]
    exact (CubeGroup 4).mul_mem hw_mem hcc_inv_mem
  have hsuff : ∀ τ ∈ (⊤ : Subgroup (Equiv.Perm CoupledEdgePos)),
      pureCoupledEdgePermHom hn4 i τ ∈ CubeGroup 4 := by
    intro τ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
    · exact pureCoupledEdgePerm_mem_cubeGroup_of_alternating hn4 i
        (Equiv.Perm.mem_alternatingGroup.mpr hs)
    · have heven : τ * τ_odd⁻¹ ∈ alternatingGroup CoupledEdgePos := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hs, oddCoupledPos_sign]
        decide
      have hmul : τ = (τ * τ_odd⁻¹) * τ_odd := by group
      rw [hmul, map_mul]
      exact (CubeGroup 4).mul_mem (pureCoupledEdgePerm_mem_cubeGroup_of_alternating hn4 i heven)
        hodd_mem
  exact ((infRangeMulEquiv (pureCoupledEdgePermHom hn4 i) (pureCoupledEdgePermHom_injective hn4 i)
    (CubeGroup 4) ⊤ hsuff (fun _ _ ↦ Subgroup.mem_top _)).trans Subgroup.topEquiv).trans
    (Fintype.equivFinOfCardEq card_coupledEdgePos).permCongrHom

/-- **Theorem 14 (Repaired Even Cubes $n \ge 6$)**
(`main.tex:504, 768-770`): for every even $n \ge 6$ and
internal slice `i`, a distinct slice `j ≠ i` exists, so Condition 2 of Theorem 9 locks
$\mathrm{sgn}(\tau_{c_i}) = +1$ on pure coupled-edge moves, yielding
$\mathbf{E}_{C_i,\mathrm{even}} \cong \mathcal{A}_{24}$. -/
noncomputable def coupledEdgeOnlySubgroup_even_ge_six_mulEquiv_alternating {n : ℕ} (hn : 6 ≤ n)
    (_heven : Even n) (i : CoupledSliceIdx n) :
    CoupledEdgeOnlySubgroup (by omega : 2 ≤ n) i ≃* alternatingGroup (Fin 24) := by
  have h2n : 2 ≤ n := by omega
  refine (infRangeMulEquiv (pureCoupledEdgePermHom h2n i) (pureCoupledEdgePermHom_injective h2n i)
    (CubeGroup n) (alternatingGroup CoupledEdgePos)
    (fun _ hτ ↦ pureCoupledEdgePerm_mem_cubeGroup_of_alternating h2n i hτ) ?_).trans
    (altCongr (Fintype.equivFinOfCardEq card_coupledEdgePos))
  intro τ hτ
  by_cases hi1 : i.1.1 = 1
  · have hlt : 2 < (n + 1) / 2 := by omega
    have hge : 1 ≤ 2 := by decide
    let j : CenterSliceIdx n := ⟨⟨2, hlt⟩, hge⟩
    have hne : i.1.1 ≠ j.1.1 := by change i.1.1 ≠ 2; omega
    exact coupledEdgeOnly_mem_alternating_of_exists_centerSlice h2n i j hne hτ
  · have hlt : 1 < (n + 1) / 2 := by omega
    let j : CenterSliceIdx n := ⟨⟨1, hlt⟩, le_rfl⟩
    exact coupledEdgeOnly_mem_alternating_of_exists_centerSlice h2n i j hi1 hτ

/-- Zero-sum subgroup of `Multiplicative (α → ZMod m)`. -/
def zeroSumSubgroup {α : Type*} [Fintype α] (m : ℕ) :
    Subgroup (Multiplicative (α → ZMod m)) where
  carrier := {x | ∑ a : α, Multiplicative.toAdd x a = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ∑ a : α, (Multiplicative.toAdd x a + Multiplicative.toAdd y a) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  inv_mem' {x} hx := by
    change ∑ a : α, -(Multiplicative.toAdd x a) = 0
    rw [Finset.sum_neg_distrib, hx, neg_zero]

/-- Group isomorphism identifying the zero-sum orientation subgroup on $k + 1$ positions with
unconstrained vectors on `Fin k → ZMod m` by solving for the last coordinate. -/
noncomputable def zeroSumMulEquiv {α : Type*} [Fintype α] (k m : ℕ)
    (hcard : Fintype.card α = k + 1) :
    zeroSumSubgroup (α := α) m ≃* Multiplicative (Fin k → ZMod m) := by
  let e : Fin (k + 1) ≃ α := (Fintype.equivFinOfCardEq hcard).symm
  let toF : zeroSumSubgroup (α := α) m → Multiplicative (Fin k → ZMod m) := fun x ↦
    Multiplicative.ofAdd fun j : Fin k ↦ Multiplicative.toAdd x.1 (e j.castSucc)
  let extendVec : (Fin k → ZMod m) → (Fin (k + 1) → ZMod m) := fun f i ↦
    if hi : i.1 < k then f ⟨i.1, hi⟩ else -∑ j : Fin k, f j
  have hext_sum : ∀ f : Fin k → ZMod m, ∑ i : Fin (k + 1), extendVec f i = 0 := fun f ↦ by
    rw [Fin.sum_univ_castSucc]
    have hc : ∀ j : Fin k, extendVec f j.castSucc = f j := fun j ↦ by
      simp [extendVec, j.2]
    have hl : extendVec f (Fin.last k) = -∑ j : Fin k, f j := by
      simp [extendVec]
    simp [hc, hl]
  let invF : Multiplicative (Fin k → ZMod m) → zeroSumSubgroup (α := α) m := fun y ↦
    ⟨Multiplicative.ofAdd fun a ↦ extendVec (Multiplicative.toAdd y) (e.symm a), by
      change ∑ a : α, extendVec (Multiplicative.toAdd y) (e.symm a) = 0
      rw [Equiv.sum_comp e.symm (extendVec (Multiplicative.toAdd y))]
      exact hext_sum (Multiplicative.toAdd y)⟩
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        apply Multiplicative.toAdd.injective
        funext a
        dsimp only [toF, invF, toAdd_ofAdd]
        obtain ⟨i, rfl⟩ := e.surjective a
        simp only [Equiv.symm_apply_apply, extendVec]
        by_cases hi : i.1 < k
        · simp only [hi, ↓reduceDIte]
          rfl
        · simp only [hi, ↓reduceDIte]
          have hil : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; have := i.2; omega)
          subst hil
          have hsum : ∑ i' : Fin (k + 1), Multiplicative.toAdd x (e i') = 0 :=
            (Equiv.sum_comp e (Multiplicative.toAdd x)).trans hx
          rw [Fin.sum_univ_castSucc] at hsum
          exact (eq_neg_of_add_eq_zero_right hsum).symm
      right_inv := fun y ↦ by
        apply Multiplicative.toAdd.injective
        funext j
        dsimp only [toF, invF, toAdd_ofAdd, extendVec]
        simp [Equiv.symm_apply_apply, j.2]
      map_mul' := fun _ _ ↦ by
        apply Multiplicative.toAdd.injective
        funext _
        rfl }

/-- **Theorem 15** (`main.tex:838-840`): for every cube size
$n \ge 2$, the pure corner-orientation subgroup $\mathbf{O}_C$ is isomorphic to $\mathbb{Z}_3^7$. -/
noncomputable def cornerOrientSubgroup_mulEquiv {n : ℕ} (hn : 2 ≤ n) :
    CornerOrientSubgroup hn ≃* Multiplicative (Fin 7 → ZMod 3) := by
  refine (infRangeMulEquiv (pureCornerOrientHom hn) (pureCornerOrientHom_injective hn) (CubeGroup n)
    (zeroSumSubgroup 3)
    (fun x hx ↦ by
      rw [← ofAdd_toAdd x]
      exact pureCornerOrient_mem_cubeGroup_of_sum_eq_zero hn hx) ?_).trans
    (zeroSumMulEquiv 7 3 card_cornerPos)
  intro x hx
  change ∑ c : CornerPos, Multiplicative.toAdd x c = 0
  let gc : ConfigGroup n := ⟨pureCornerOrientHom hn x, cubeGroup_le_configGroup n hx⟩
  have hcfg := configTupleOf_of_orbitTuple hn _ (pureCornerOrient_eq_orbitTuple hn x) gc.2
  have hinv := (cubeGroup_invariants hn hx).2.2.1
  change ∑ c : CornerPos, cornerOrient hn gc c = 0 at hinv
  rw [cornerOrient_def, hcfg] at hinv
  simpa using hinv

theorem card_cornerOrientSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (CornerOrientSubgroup hn) = 3 ^ 7 := by
  rw [Fintype.card_congr (cornerOrientSubgroup_mulEquiv hn).toEquiv]
  simp

/-- **Theorem 16** (`main.tex:899-901`): on any odd
$n \times n \times n$ Rubik's Cube ($n \ge 3$), the pure single-edge-orientation subgroup
$\mathbf{O}_E$ is isomorphic to $\mathbb{Z}_2^{11}$. -/
noncomputable def singleEdgeOrientSubgroup_mulEquiv {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    SingleEdgeOrientSubgroup (by omega : 2 ≤ n) ≃* Multiplicative (Fin 11 → ZMod 2) := by
  have h2n : 2 ≤ n := by omega
  refine (infRangeMulEquiv (pureSingleEdgeOrientHom h2n)
    (pureSingleEdgeOrientHom_injective h2n hodd) (CubeGroup n) (zeroSumSubgroup 2)
    (fun z hz ↦ by
      rw [← ofAdd_toAdd z]
      exact pureSingleEdgeOrient_mem_cubeGroup_of_sum_eq_zero hn hodd hz) ?_).trans
    (zeroSumMulEquiv 11 2 card_singleEdgePos)
  intro z hz
  change ∑ e : SingleEdgePos, Multiplicative.toAdd z e = 0
  let gc : ConfigGroup n := ⟨pureSingleEdgeOrientHom h2n z, cubeGroup_le_configGroup n hz⟩
  have hcfg := configTupleOf_of_orbitTuple h2n _ (pureSingleEdgeOrient_eq_orbitTuple h2n z) gc.2
  have hinv := (firstLaw_necessary_odd hn hodd hz).2.2.2.2.1
  change ∑ e : SingleEdgePos, singleEdgeOrient h2n hodd gc e = 0 at hinv
  rw [singleEdgeOrient_def, hcfg] at hinv
  simpa using hinv

theorem card_singleEdgeOrientSubgroup {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Fintype.card (SingleEdgeOrientSubgroup (by omega : 2 ≤ n)) = 2 ^ 11 := by
  rw [Fintype.card_congr (singleEdgeOrientSubgroup_mulEquiv hn hodd).toEquiv]
  simp

/-! ### Theorems 17–18: Sufficiency of the First Law of Cubology -/

private lemma list_prod_mulSingle_apply {ι G : Type*} [DecidableEq ι] [Monoid G]
    (f : ι → G) :
    ∀ (l : List ι), l.Nodup → ∀ j : ι,
      ((l.map fun i ↦ Pi.mulSingle i (f i)).prod) j = if j ∈ l then f j else 1
  | [], _, j => by simp
  | a :: l, hl, j => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, list_prod_mulSingle_apply f l hl' j]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private lemma pi_eq_univ_list_prod {ι G : Type*} [Fintype ι] [DecidableEq ι] [Monoid G]
    (f : ι → G) :
    (Finset.univ.toList.map fun i ↦ Pi.mulSingle i (f i)).prod = f := by
  funext j
  rw [list_prod_mulSingle_apply f _ (Finset.nodup_toList _)]
  simp

private lemma mem_cubeGroup_of_even_parities {n : ℕ} (hn : 2 ≤ n) (g : ConfigGroup n)
    (hσ : Equiv.Perm.sign (cornerPermHom hn g) = 1)
    (hτs : ∀ hodd : Odd n, Equiv.Perm.sign (singleEdgePermHom hn hodd g) = 1)
    (hτc : ∀ i : CoupledSliceIdx n, Equiv.Perm.sign (coupledEdgePermHom hn i g) = 1)
    (hρc : ∀ i : CoupledSliceIdx n, Equiv.Perm.sign (centerCornerPermHom hn i g) = 1)
    (hρe : ∀ p : CenterEdgeOrbitIdx n, Equiv.Perm.sign (centerEdgePermHom hn p g) = 1)
    (hx : ∑ c : CornerPos, cornerOrient hn g c = 0)
    (hz : ∀ hodd : Odd n, ∑ e : SingleEdgePos, singleEdgeOrient hn hodd g e = 0)
    (hy : ∀ i : CoupledSliceIdx n, coupledEdgeOrient hn i g = 0) :
    g.1 ∈ CubeGroup n := by
  let t := configTupleOf hn g
  rw [← orbitTupleToStickerPerm_configTupleOf hn g]
  change orbitTupleToStickerPerm hn t ∈ CubeGroup n
  have ht_decomp : t =
      (t.1, 1, 1, 1, 1) * (1, t.2.1, 1, 1, 1) * (1, 1, t.2.2.1, 1, 1) *
        (1, 1, 1, t.2.2.2.1, 1) * (1, 1, 1, 1, t.2.2.2.2) := by
    simp
  rw [ht_decomp, map_mul, map_mul, map_mul, map_mul]
  refine (CubeGroup n).mul_mem
    ((CubeGroup n).mul_mem ((CubeGroup n).mul_mem ((CubeGroup n).mul_mem ?_ ?_) ?_) ?_) ?_
  · have ht1 : (t.1, (1 : { _u : Fin 1 // Odd n } → SingleEdgeWreath),
        (1 : CoupledSliceIdx n → CoupledEdgeWreath),
        (1 : CoupledSliceIdx n → Equiv.Perm CenterCornerPos),
        (1 : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos)) =
        (⟨fun c ↦ Multiplicative.ofAdd (cornerOrient hn g c), 1⟩, 1, 1, 1, 1) *
          (⟨1, cornerPermHom hn g⟩, 1, 1, 1, 1) := by
      simp only [Prod.mk_mul_mk, mul_one, Prod.mk.injEq, and_true]
      apply SemidirectProduct.ext
      · funext c
        rw [TauCeti.PermutationWreathProduct.mul_left]
        simp [cornerOrient_apply, t]
      · simp [cornerPermHom_apply, t]
    have hco := pureCornerOrient_eq_orbitTuple hn (Multiplicative.ofAdd (cornerOrient hn g))
    simp only [toAdd_ofAdd] at hco
    rw [ht1, map_mul, ← hco, ← pureCornerPerm_eq_orbitTuple hn (cornerPermHom hn g)]
    exact (CubeGroup n).mul_mem (pureCornerOrient_mem_cubeGroup_of_sum_eq_zero hn hx)
      (pureCornerPerm_mem_cubeGroup_of_alternating hn (Equiv.Perm.mem_alternatingGroup.mpr hσ))
  · rcases Nat.even_or_odd n with heven | hodd
    · have hempty : IsEmpty { _u : Fin 1 // Odd n } :=
        ⟨fun u ↦ Nat.not_odd_iff_even.mpr heven u.2⟩
      have ht2 : t.2.1 = 1 := Subsingleton.elim _ _
      change orbitTupleToStickerPerm hn ((1 : CornerWreath), t.2.1, 1, 1, 1) ∈ CubeGroup n
      rw [ht2]
      change orbitTupleToStickerPerm hn 1 ∈ CubeGroup n
      rw [map_one]
      exact (CubeGroup n).one_mem
    · have h3n : 3 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
      have ht2 : ((1 : CornerWreath), t.2.1, (1 : CoupledSliceIdx n → CoupledEdgeWreath),
          (1 : CoupledSliceIdx n → Equiv.Perm CenterCornerPos),
          (1 : CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos)) =
          (1, fun _ ↦ ⟨fun e ↦ Multiplicative.ofAdd (singleEdgeOrient hn hodd g e), 1⟩, 1, 1, 1) *
            (1, fun _ ↦ ⟨1, singleEdgePermHom hn hodd g⟩, 1, 1, 1) := by
        simp only [Prod.mk_mul_mk, mul_one, Prod.mk.injEq, true_and, and_true]
        funext ⟨u, hu⟩
        fin_cases u
        apply SemidirectProduct.ext
        · funext e
          rw [Pi.mul_apply, TauCeti.PermutationWreathProduct.mul_left]
          simp [singleEdgeOrient_apply, t]
        · simp [singleEdgePermHom_apply, t]
      have hseo := pureSingleEdgeOrient_eq_orbitTuple hn
        (Multiplicative.ofAdd (singleEdgeOrient hn hodd g))
      simp only [toAdd_ofAdd] at hseo
      change orbitTupleToStickerPerm hn ((1 : CornerWreath), t.2.1, 1, 1, 1) ∈ CubeGroup n
      rw [ht2, map_mul, ← hseo, ← pureSingleEdgePerm_eq_orbitTuple hn (singleEdgePermHom hn hodd g)]
      exact (CubeGroup n).mul_mem
        (pureSingleEdgeOrient_mem_cubeGroup_of_sum_eq_zero h3n hodd (hz hodd))
        (pureSingleEdgePerm_mem_cubeGroup_of_alternating h3n hodd
          (Equiv.Perm.mem_alternatingGroup.mpr (hτs hodd)))
  · let hom3 : (CoupledSliceIdx n → CoupledEdgeWreath) →* Equiv.Perm (Sticker n) :=
      (orbitTupleToStickerPerm hn).comp
        { toFun := fun f ↦ (1, 1, f, 1, 1)
          map_one' := rfl
          map_mul' := fun _ _ ↦ by simp }
    change hom3 t.2.2.1 ∈ CubeGroup n
    rw [← pi_eq_univ_list_prod t.2.2.1, map_list_prod, List.map_map]
    refine (CubeGroup n).list_prod_mem fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
    have hyi : (t.2.2.1 i).left = 1 := (coupledEdgeOrient_eq_zero_iff hn i g).mp (hy i)
    have hti : t.2.2.1 i = ⟨1, coupledEdgePermHom hn i g⟩ := by
      apply SemidirectProduct.ext
      · exact hyi
      · simp [coupledEdgePermHom_apply, t]
    change orbitTupleToStickerPerm hn (1, 1, Pi.mulSingle i (t.2.2.1 i), 1, 1) ∈ CubeGroup n
    rw [hti, ← pureCoupledEdgePerm_eq_orbitTuple hn i]
    exact pureCoupledEdgePerm_mem_cubeGroup_of_alternating hn i
      (Equiv.Perm.mem_alternatingGroup.mpr (hτc i))
  · let hom4 : (CoupledSliceIdx n → Equiv.Perm CenterCornerPos) →* Equiv.Perm (Sticker n) :=
      (orbitTupleToStickerPerm hn).comp
        { toFun := fun f ↦ (1, 1, 1, f, 1)
          map_one' := rfl
          map_mul' := fun _ _ ↦ by simp }
    change hom4 t.2.2.2.1 ∈ CubeGroup n
    rw [← pi_eq_univ_list_prod t.2.2.2.1, map_list_prod, List.map_map]
    refine (CubeGroup n).list_prod_mem fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
    change orbitTupleToStickerPerm hn (1, 1, 1, Pi.mulSingle i (centerCornerPermHom hn i g), 1) ∈
      CubeGroup n
    rw [← embedCenterCornerPerm_eq_orbitTuple hn i]
    exact embedCenterCorner_mem_cubeGroup_of_alternating hn i
      (Equiv.Perm.mem_alternatingGroup.mpr (hρc i))
  · let hom5 : (CenterEdgeOrbitIdx n → Equiv.Perm CenterEdgePos) →* Equiv.Perm (Sticker n) :=
      (orbitTupleToStickerPerm hn).comp
        { toFun := fun f ↦ (1, 1, 1, 1, f)
          map_one' := rfl
          map_mul' := fun _ _ ↦ by simp }
    change hom5 t.2.2.2.2 ∈ CubeGroup n
    rw [← pi_eq_univ_list_prod t.2.2.2.2, map_list_prod, List.map_map]
    refine (CubeGroup n).list_prod_mem fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨p, _, rfl⟩
    change orbitTupleToStickerPerm hn (1, 1, 1, 1, Pi.mulSingle p (centerEdgePermHom hn p g)) ∈
      CubeGroup n
    rw [← embedCenterEdgePerm_eq_orbitTuple hn p]
    exact embedCenterEdge_mem_cubeGroup_of_alternating hn p
      (Equiv.Perm.mem_alternatingGroup.mpr (hρe p))

private noncomputable def corrSliceElem {n : ℕ} (i : CoupledSliceIdx n) : ConfigGroup n :=
  ⟨sliceTurn n .F ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.div_le_self n 2)⟩,
    cubeGroup_le_configGroup n (sliceTurn_mem_cubeGroup n .F i.1)⟩

private lemma sign_prod_corrSlices {n : ℕ} (hn : 2 ≤ n) (P : CoupledSliceIdx n → Bool) :
    ∀ (l : List (CoupledSliceIdx n)), l.Nodup →
      let cs : List (ConfigGroup n) := (l.filter P).map corrSliceElem
      (∀ u ∈ cs, u.1 ∈ CubeGroup n) ∧
      Equiv.Perm.sign (cornerPermHom hn cs.prod) = 1 ∧
      ∀ j : CoupledSliceIdx n,
        Equiv.Perm.sign (coupledEdgePermHom hn j cs.prod) = if j ∈ l ∧ P j then -1 else 1
  | [], _ => ⟨by simp, by simp, fun j ↦ by simp⟩
  | i :: l, hl => by
    obtain ⟨hi_not_mem, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨hmem_l, hcrn_l, hce_l⟩ := sign_prod_corrSlices hn P l hl'
    have hgi_mem : (corrSliceElem i).1 ∈ CubeGroup n := sliceTurn_mem_cubeGroup n .F i.1
    have hi0 : i.1.1 ≠ 0 := by have := i.2; omega
    have hgi_cfg : configTupleOf hn (corrSliceElem i) = sliceConfigTuple n .F i.1 :=
      configTupleOf_sliceTurn hn .F i.1
    have hgi_crn : Equiv.Perm.sign (cornerPermHom hn (corrSliceElem i)) = 1 := by
      rw [cornerPermHom_apply, hgi_cfg]
      simp [sliceConfigTuple_def, hi0]
    have hgi_ce : ∀ j : CoupledSliceIdx n,
        Equiv.Perm.sign (coupledEdgePermHom hn j (corrSliceElem i)) =
          if j = i then -1 else 1 := fun j ↦ by
      rw [coupledEdgePermHom_apply, hgi_cfg]
      by_cases hji : j = i
      · subst hji; simp [sliceConfigTuple_def, hi0, coupledEdgeSlicePosTurn_sign]
      · have hne : j.1.1 ≠ i.1.1 := fun h ↦ hji (Subtype.ext (Fin.ext h))
        simp [sliceConfigTuple_def, hi0, hji, hne]
    cases hP : P i
    · dsimp only
      rw [List.filter_cons_of_neg (by simp [hP])]
      refine ⟨hmem_l, hcrn_l, fun j ↦ ?_⟩
      rw [hce_l j]
      by_cases hji : j = i
      · subst hji; simp [hi_not_mem, hP]
      · simp [hji]
    · dsimp only
      rw [List.filter_cons_of_pos (by simp [hP]), List.map_cons, List.prod_cons]
      refine ⟨fun u hu ↦ ?_,
        by rw [map_mul, map_mul, hgi_crn, hcrn_l, one_mul], fun j ↦ ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact hgi_mem
        · exact hmem_l u hu'
      · rw [map_mul, map_mul, hgi_ce j, hce_l j]
        by_cases hji : j = i
        · subst hji; simp [hi_not_mem, hP]
        · simp [hji]

private lemma prod_invariants_mul {n : ℕ} (hn : 2 ≤ n) {a b : ConfigGroup n}
    (ha : (∀ i : CoupledSliceIdx n,
        Equiv.Perm.sign (cornerPermHom hn a) = Equiv.Perm.sign (centerCornerPermHom hn i a)) ∧
      (∀ p : CenterEdgeOrbitIdx n,
        Equiv.Perm.sign (centerEdgePermHom hn p a) =
          Equiv.Perm.sign (cornerPermHom hn a) *
            Equiv.Perm.sign (coupledEdgePermHom hn p.1.1 a) *
            coupledSliceSignHom hn p.1.2 a) ∧
      (∑ c : CornerPos, cornerOrient hn a c = 0) ∧
      (∀ i : CoupledSliceIdx n, coupledEdgeOrient hn i a = 0))
    (hb : b.1 ∈ CubeGroup n) :
    (∀ i : CoupledSliceIdx n,
      Equiv.Perm.sign (cornerPermHom hn (a * b)) =
        Equiv.Perm.sign (centerCornerPermHom hn i (a * b))) ∧
    (∀ p : CenterEdgeOrbitIdx n,
      Equiv.Perm.sign (centerEdgePermHom hn p (a * b)) =
        Equiv.Perm.sign (cornerPermHom hn (a * b)) *
          Equiv.Perm.sign (coupledEdgePermHom hn p.1.1 (a * b)) *
          coupledSliceSignHom hn p.1.2 (a * b)) ∧
    (∑ c : CornerPos, cornerOrient hn (a * b) c = 0) ∧
    (∀ i : CoupledSliceIdx n, coupledEdgeOrient hn i (a * b) = 0) := by
  have hb_inv := cubeGroup_invariants hn hb
  have hb_eq : (⟨b.1, cubeGroup_le_configGroup n hb⟩ : ConfigGroup n) = b := Subtype.ext rfl
  rw [hb_eq] at hb_inv
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  rcases hb_inv with ⟨hb1, hb2, hb3, hb4⟩
  refine ⟨fun i ↦ by rw [map_mul, map_mul, map_mul, map_mul, ha1 i, hb1 i],
    fun p ↦ by
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, ha2 p, hb2 p]
      ac_rfl,
    ?_, fun i ↦ ?_⟩
  · have hsum := map_mul (cornerOrientSumHom hn) a b
    rw [cornerOrientSumHom_apply, cornerOrientSumHom_apply, cornerOrientSumHom_apply,
      ha3, hb3, ofAdd_zero, one_mul] at hsum
    exact Multiplicative.ofAdd.injective hsum
  · have ha4' := (coupledEdgeOrient_eq_zero_iff hn i a).mp (ha4 i)
    have hb4' := (coupledEdgeOrient_eq_zero_iff hn i b).mp (hb4 i)
    rw [coupledEdgeOrient_eq_zero_iff]
    funext e
    rw [map_mul, Prod.snd_mul, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply,
      TauCeti.PermutationWreathProduct.mul_left, ha4', hb4']
    simp

/-- **Theorem 17** (`main.tex:949-958`): First Law of
Cubology (sufficiency for odd cubes). Every cubie-reassembly configuration
$g \in \mathcal{S}_{\mathrm{conf}}(n)$ ($n \ge 3$ odd) satisfying Conditions (1)–(5) of
`FirstLawOdd` belongs to `CubeGroup n`. -/
theorem firstLaw_sufficient_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (g : ConfigGroup n)
    (hg : FirstLawOdd hn hodd g) :
    g.1 ∈ CubeGroup n := by
  have h2n : 2 ≤ n := by omega
  let outerF : ConfigGroup n :=
    ⟨sliceTurn n .F ⟨0, Nat.lt_of_lt_of_le (Nat.div_pos h2n zero_lt_two) (Nat.div_le_self n 2)⟩,
      sliceTurn_isCubieReassembly n .F ⟨0, Nat.div_pos h2n zero_lt_two⟩⟩
  have houterF_mem : outerF.1 ∈ CubeGroup n :=
    sliceTurn_mem_cubeGroup n .F ⟨0, Nat.div_pos h2n zero_lt_two⟩
  let g₁ : ConfigGroup n := if Equiv.Perm.sign (cornerPermHom h2n g) = 1 then g else g * outerF
  have hg₁_step : ∃ m₁ ∈ CubeGroup n, g₁.1 = g.1 * m₁ := by
    by_cases hs : Equiv.Perm.sign (cornerPermHom h2n g) = 1
    · have hg₁_val : g₁ = g := by
        dsimp only [g₁]
        simp only [hs, ↓reduceIte]
      exact ⟨1, (CubeGroup n).one_mem, by rw [hg₁_val, mul_one]⟩
    · have hg₁_val : g₁ = g * outerF := by
        dsimp only [g₁]
        simp only [hs, ↓reduceIte]
      exact ⟨outerF.1, houterF_mem, by rw [hg₁_val]; rfl⟩
  have hg₁_crn : Equiv.Perm.sign (cornerPermHom h2n g₁) = 1 := by
    by_cases hs : Equiv.Perm.sign (cornerPermHom h2n g) = 1
    · have hg₁_val : g₁ = g := by
        dsimp only [g₁]
        simp only [hs, ↓reduceIte]
      rw [hg₁_val]
      exact hs
    · have hg₁_val : g₁ = g * outerF := by
        dsimp only [g₁]
        simp only [hs, ↓reduceIte]
      have hs' : Equiv.Perm.sign (cornerPermHom h2n g) = -1 :=
        (Int.units_eq_one_or _).resolve_left hs
      have hF_sign : Equiv.Perm.sign (cornerPermHom h2n outerF) = -1 := by
        rw [cornerPermHom_apply, configTupleOf_sliceTurn h2n .F ⟨0, Nat.div_pos h2n zero_lt_two⟩]
        simp [sliceConfigTuple_def, cornerPosTurn_sign]
      rw [hg₁_val, map_mul, map_mul, hs', hF_sign]
      decide
  let P : CoupledSliceIdx n → Bool := fun i ↦
    decide (Equiv.Perm.sign (coupledEdgePermHom h2n i g₁) = -1)
  let cs : List (ConfigGroup n) := (Finset.univ.toList.filter P).map corrSliceElem
  obtain ⟨hcs_mem, hcs_crn, hcs_ce⟩ :=
    sign_prod_corrSlices h2n P Finset.univ.toList (Finset.nodup_toList _)
  let g₂ : ConfigGroup n := g₁ * cs.prod
  have hcs_prod_mem : cs.prod.1 ∈ CubeGroup n := by
    have hcoe : cs.prod.1 = (cs.map Subtype.val).prod := map_list_prod (ConfigGroup n).subtype cs
    rw [hcoe]
    exact (CubeGroup n).list_prod_mem fun u hu ↦ by
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      exact hcs_mem v hv
  obtain ⟨m₁, hm₁, hg₁_eq⟩ := hg₁_step
  let m : ConfigGroup n := ⟨m₁ * cs.prod.1,
    (ConfigGroup n).mul_mem (cubeGroup_le_configGroup n hm₁) cs.prod.2⟩
  have hm_mem : m.1 ∈ CubeGroup n := (CubeGroup n).mul_mem hm₁ hcs_prod_mem
  have hg₂_eq : g₂ = g * m := Subtype.ext (by
    change g₁.1 * cs.prod.1 = g.1 * (m₁ * cs.prod.1)
    rw [hg₁_eq, mul_assoc])
  have hg₂_crn : Equiv.Perm.sign (cornerPermHom h2n g₂) = 1 := by
    rw [map_mul, map_mul, hg₁_crn, hcs_crn, one_mul]
  have hg₂_ce : ∀ j : CoupledSliceIdx n, Equiv.Perm.sign (coupledEdgePermHom h2n j g₂) = 1 := by
    intro j
    rw [map_mul, map_mul, hcs_ce j]
    have hmem : j ∈ Finset.univ.toList := Finset.mem_toList.mpr (Finset.mem_univ j)
    rcases Int.units_eq_one_or (Equiv.Perm.sign (coupledEdgePermHom h2n j g₁)) with hj | hj
    · have hPj : P j = false := by
        dsimp only [P]
        rw [hj]
        decide
      rw [hj, hPj]
      simp
    · have hPj : P j = true := by
        dsimp only [P]
        rw [hj]
        decide
      rw [hj, hPj]
      simp [hmem]
  rcases hg with ⟨hg_se, hg1, hg2, hg3, hg_seo, hg4⟩
  have hm_fl := firstLaw_necessary_odd hn hodd hm_mem
  have hm_sub : (⟨m.1, cubeGroup_le_configGroup n hm_mem⟩ : ConfigGroup n) = m := Subtype.ext rfl
  rw [hm_sub] at hm_fl
  have hg₂_inv := prod_invariants_mul h2n ⟨hg1, hg2, hg3, hg4⟩ hm_mem
  rw [← hg₂_eq] at hg₂_inv
  have hg₂_se : Equiv.Perm.sign (singleEdgePermHom h2n hodd g₂) = 1 := by
    rw [hg₂_eq, map_mul, map_mul, ← hg_se, ← hm_fl.1, ← map_mul, ← map_mul, ← hg₂_eq, hg₂_crn]
  have hg₂_seo : ∑ e : SingleEdgePos, singleEdgeOrient h2n hodd g₂ e = 0 := by
    have hsum := map_mul (singleEdgeOrientSumHom h2n hodd) g m
    rw [← hg₂_eq, singleEdgeOrientSumHom_apply, singleEdgeOrientSumHom_apply,
      singleEdgeOrientSumHom_apply, hg_seo, hm_fl.2.2.2.2.1, ofAdd_zero, one_mul] at hsum
    exact Multiplicative.ofAdd.injective hsum
  have hg₂_mem : g₂.1 ∈ CubeGroup n := mem_cubeGroup_of_even_parities h2n g₂ hg₂_crn
    (fun _ ↦ hg₂_se) hg₂_ce (fun i ↦ (hg₂_inv.1 i).symm.trans hg₂_crn)
    (fun p ↦ by
      have hsj : coupledSliceSignHom h2n p.1.2 g₂ = 1 := by
        by_cases hj : p.1.2.1.1 < n / 2
        · rw [coupledSliceSignHom_apply_lt h2n p.1.2 hj g₂]
          exact hg₂_ce _
        · exact coupledSliceSignHom_apply_not_lt h2n p.1.2 hj g₂
      rw [hg₂_inv.2.1 p, hg₂_crn, hg₂_ce p.1.1, hsj]
      simp)
    hg₂_inv.2.2.1 (fun _ ↦ hg₂_seo) hg₂_inv.2.2.2
  have hg_recover : g.1 = g₂.1 * m.1⁻¹ := by
    have hval : g₂.1 = g.1 * m.1 := congrArg Subtype.val hg₂_eq
    rw [hval]
    group
  rw [hg_recover]
  exact (CubeGroup n).mul_mem hg₂_mem ((CubeGroup n).inv_mem hm_mem)

/-- **Theorem 18** (`main.tex:987-996`): First Law of
Cubology (sufficiency for even cubes). Every cubie-reassembly configuration
$g \in \mathcal{S}_{\mathrm{conf}}(n)$ ($n \ge 2$ even) satisfying Conditions (1)–(4) of
`FirstLawEven` belongs to `CubeGroup n`. -/
theorem firstLaw_sufficient_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (g : ConfigGroup n)
    (hg : FirstLawEven hn heven g) :
    g.1 ∈ CubeGroup n := by
  let outerF : ConfigGroup n :=
    ⟨sliceTurn n .F ⟨0, Nat.lt_of_lt_of_le (Nat.div_pos hn zero_lt_two) (Nat.div_le_self n 2)⟩,
      sliceTurn_isCubieReassembly n .F ⟨0, Nat.div_pos hn zero_lt_two⟩⟩
  have houterF_mem : outerF.1 ∈ CubeGroup n :=
    sliceTurn_mem_cubeGroup n .F ⟨0, Nat.div_pos hn zero_lt_two⟩
  let g₁ : ConfigGroup n := if Equiv.Perm.sign (cornerPermHom hn g) = 1 then g else g * outerF
  have hg₁_step : ∃ m₁ ∈ CubeGroup n, g₁.1 = g.1 * m₁ := by
    by_cases hs : Equiv.Perm.sign (cornerPermHom hn g) = 1
    · have hg₁_val : g₁ = g := by
        dsimp only [g₁]
        simp only [hs, ↓reduceIte]
      exact ⟨1, (CubeGroup n).one_mem, by rw [hg₁_val, mul_one]⟩
    · have hg₁_val : g₁ = g * outerF := by
        dsimp only [g₁]
        simp only [hs, ↓reduceIte]
      exact ⟨outerF.1, houterF_mem, by rw [hg₁_val]; rfl⟩
  have hg₁_crn : Equiv.Perm.sign (cornerPermHom hn g₁) = 1 := by
    by_cases hs : Equiv.Perm.sign (cornerPermHom hn g) = 1
    · have hg₁_val : g₁ = g := by
        dsimp only [g₁]
        simp only [hs, ↓reduceIte]
      rw [hg₁_val]
      exact hs
    · have hg₁_val : g₁ = g * outerF := by
        dsimp only [g₁]
        simp only [hs, ↓reduceIte]
      have hs' : Equiv.Perm.sign (cornerPermHom hn g) = -1 :=
        (Int.units_eq_one_or _).resolve_left hs
      have hF_sign : Equiv.Perm.sign (cornerPermHom hn outerF) = -1 := by
        rw [cornerPermHom_apply, configTupleOf_sliceTurn hn .F ⟨0, Nat.div_pos hn zero_lt_two⟩]
        simp [sliceConfigTuple_def, cornerPosTurn_sign]
      rw [hg₁_val, map_mul, map_mul, hs', hF_sign]
      decide
  let P : CoupledSliceIdx n → Bool := fun i ↦
    decide (Equiv.Perm.sign (coupledEdgePermHom hn i g₁) = -1)
  let cs : List (ConfigGroup n) := (Finset.univ.toList.filter P).map corrSliceElem
  obtain ⟨hcs_mem, hcs_crn, hcs_ce⟩ :=
    sign_prod_corrSlices hn P Finset.univ.toList (Finset.nodup_toList _)
  let g₂ : ConfigGroup n := g₁ * cs.prod
  have hcs_prod_mem : cs.prod.1 ∈ CubeGroup n := by
    have hcoe : cs.prod.1 = (cs.map Subtype.val).prod := map_list_prod (ConfigGroup n).subtype cs
    rw [hcoe]
    exact (CubeGroup n).list_prod_mem fun u hu ↦ by
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      exact hcs_mem v hv
  obtain ⟨m₁, hm₁, hg₁_eq⟩ := hg₁_step
  let m : ConfigGroup n := ⟨m₁ * cs.prod.1,
    (ConfigGroup n).mul_mem (cubeGroup_le_configGroup n hm₁) cs.prod.2⟩
  have hm_mem : m.1 ∈ CubeGroup n := (CubeGroup n).mul_mem hm₁ hcs_prod_mem
  have hg₂_eq : g₂ = g * m := Subtype.ext (by
    change g₁.1 * cs.prod.1 = g.1 * (m₁ * cs.prod.1)
    rw [hg₁_eq, mul_assoc])
  have hg₂_crn : Equiv.Perm.sign (cornerPermHom hn g₂) = 1 := by
    rw [map_mul, map_mul, hg₁_crn, hcs_crn, one_mul]
  have hg₂_ce : ∀ j : CoupledSliceIdx n, Equiv.Perm.sign (coupledEdgePermHom hn j g₂) = 1 := by
    intro j
    rw [map_mul, map_mul, hcs_ce j]
    have hmem : j ∈ Finset.univ.toList := Finset.mem_toList.mpr (Finset.mem_univ j)
    rcases Int.units_eq_one_or (Equiv.Perm.sign (coupledEdgePermHom hn j g₁)) with hj | hj
    · have hPj : P j = false := by
        dsimp only [P]
        rw [hj]
        decide
      rw [hj, hPj]
      simp
    · have hPj : P j = true := by
        dsimp only [P]
        rw [hj]
        decide
      rw [hj, hPj]
      simp [hmem]
  rcases hg with ⟨hg1, hg2, hg3, hg4⟩
  have hg2' : ∀ p : CenterEdgeOrbitIdx n,
      Equiv.Perm.sign (centerEdgePermHom hn p g) =
        Equiv.Perm.sign (cornerPermHom hn g) *
          Equiv.Perm.sign (coupledEdgePermHom hn p.1.1 g) *
          coupledSliceSignHom hn p.1.2 g := fun p ↦ by
    rw [coupledSliceSignHom_of_even hn heven p.1.2]
    exact hg2 p
  have hg₂_inv := prod_invariants_mul hn ⟨hg1, hg2', hg3, hg4⟩ hm_mem
  rw [← hg₂_eq] at hg₂_inv
  have hg₂_mem : g₂.1 ∈ CubeGroup n := mem_cubeGroup_of_even_parities hn g₂ hg₂_crn
    (fun hodd ↦ (Nat.not_odd_iff_even.mpr heven hodd).elim) hg₂_ce
    (fun i ↦ (hg₂_inv.1 i).symm.trans hg₂_crn)
    (fun p ↦ by
      have hsj : coupledSliceSignHom hn p.1.2 g₂ = 1 := by
        rw [coupledSliceSignHom_of_even hn heven p.1.2, MonoidHom.comp_apply]
        exact hg₂_ce _
      rw [hg₂_inv.2.1 p, hg₂_crn, hg₂_ce p.1.1, hsj]
      simp)
    hg₂_inv.2.2.1 (fun hodd ↦ (Nat.not_odd_iff_even.mpr heven hodd).elim) hg₂_inv.2.2.2
  have hg_recover : g.1 = g₂.1 * m.1⁻¹ := by
    have hval : g₂.1 = g.1 * m.1 := congrArg Subtype.val hg₂_eq
    rw [hval]
    group
  rw [hg_recover]
  exact (CubeGroup n).mul_mem hg₂_mem ((CubeGroup n).inv_mem hm_mem)

/-- Complete characterization of `CubeGroup n` inside `ConfigGroup n` for odd $n \ge 3$
(combining **Theorem 8** and **Theorem 17**). -/
theorem mem_cubeGroup_iff_firstLawOdd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (g : ConfigGroup n) :
    g.1 ∈ CubeGroup n ↔ FirstLawOdd hn hodd g :=
  ⟨fun hg ↦ by simpa using firstLaw_necessary_odd hn hodd hg,
    firstLaw_sufficient_odd hn hodd g⟩

/-- Complete characterization of `CubeGroup n` inside `ConfigGroup n` for even $n \ge 2$
(combining **Theorem 9** and **Theorem 18**). -/
theorem mem_cubeGroup_iff_firstLawEven {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (g : ConfigGroup n) :
    g.1 ∈ CubeGroup n ↔ FirstLawEven hn heven g :=
  ⟨fun hg ↦ by simpa using firstLaw_necessary_even hn heven hg,
    firstLaw_sufficient_even hn heven g⟩

/-- Joint-hypothesis non-vacuity witness on $n = 5$ (`Odd 5`): a non-identity configuration
synthesized from a zero-sum corner twist and zero-sum single-edge flip satisfies `FirstLawOdd`
and is certified in `CubeGroup 5` by `firstLaw_sufficient_odd`. -/
theorem exists_nontrivial_firstLawOdd_five :
    ∃ g : ConfigGroup 5, g ≠ 1 ∧ FirstLawOdd (by decide) (by decide) g ∧ g.1 ∈ CubeGroup 5 := by
  have h25 : 2 ≤ 5 := by decide
  let x₀ : CornerPos → ZMod 3 := fun c ↦
    if c = (true, true, true) then 1 else if c = (false, false, false) then 2 else 0
  let t : OrbitConfigTuple 5 := (⟨fun c ↦ Multiplicative.ofAdd (x₀ c), 1⟩, 1, 1, 1, 1)
  let g : ConfigGroup 5 := orbitConfigTupleMulEquiv h25 t
  have hcfg : configTupleOf h25 g = t := configTupleOf_orbitConfigTuple h25 t
  have hg_ne : g ≠ 1 := by
    intro h1
    have ht1 : t = 1 := by
      rw [← hcfg, h1, map_one]
    have hx1 := congrArg (fun u : OrbitConfigTuple 5 ↦
      Multiplicative.toAdd (u.1.left (true, true, true))) ht1
    dsimp only [t, x₀] at hx1
    revert hx1
    decide
  have hfl : FirstLawOdd (by decide) (by decide) g := by
    refine ⟨?_, fun i ↦ ?_, fun p ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
    · rw [cornerPermHom_apply, singleEdgePermHom_apply, hcfg]; simp [t]
    · rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg]; simp [t]
    · have hsj : coupledSliceSignHom h25 p.1.2 g = 1 := by
        by_cases hj : p.1.2.1.1 < 5 / 2
        · let ic : CoupledSliceIdx 5 := ⟨⟨p.1.2.1.1, hj⟩, p.1.2.2⟩
          rw [coupledSliceSignHom_apply_lt h25 p.1.2 hj g, coupledEdgePermHom_apply h25 ic g, hcfg]
          simp [t]
        · exact coupledSliceSignHom_apply_not_lt h25 p.1.2 hj g
      rw [hsj, centerEdgePermHom_apply, cornerPermHom_apply, coupledEdgePermHom_apply, hcfg]
      simp [t]
    · rw [cornerOrient_def, hcfg]
      simp only [t, toAdd_ofAdd]
      decide
    · rw [singleEdgeOrient_def, hcfg]
      simp [t]
    · rw [coupledEdgeOrient_eq_zero_iff, hcfg]; simp [t]
  exact ⟨g, hg_ne, hfl, firstLaw_sufficient_odd (by decide) (by decide) g hfl⟩

/-- Joint-hypothesis non-vacuity witness on $n = 6$ (`Even 6`): a non-identity configuration
synthesized in `OrbitConfigTuple 6` satisfies `FirstLawEven` and is certified in `CubeGroup 6` by
`firstLaw_sufficient_even`. -/
theorem exists_nontrivial_firstLawEven_six :
    ∃ g : ConfigGroup 6, g ≠ 1 ∧ FirstLawEven (by decide) (by decide) g ∧ g.1 ∈ CubeGroup 6 := by
  have h26 : 2 ≤ 6 := by decide
  let x₀ : CornerPos → ZMod 3 := fun c ↦
    if c = (true, true, true) then 1 else if c = (false, false, false) then 2 else 0
  let t : OrbitConfigTuple 6 := (⟨fun c ↦ Multiplicative.ofAdd (x₀ c), 1⟩, 1, 1, 1, 1)
  let g : ConfigGroup 6 := orbitConfigTupleMulEquiv h26 t
  have hcfg : configTupleOf h26 g = t := configTupleOf_orbitConfigTuple h26 t
  have hg_ne : g ≠ 1 := by
    intro h1
    have ht1 : t = 1 := by rw [← hcfg, h1, map_one]
    have hx1 := congrArg (fun u : OrbitConfigTuple 6 ↦
      Multiplicative.toAdd (u.1.left (true, true, true))) ht1
    dsimp only [t, x₀] at hx1
    revert hx1
    decide
  have hfl : FirstLawEven h26 (by decide) g := by
    refine ⟨fun i ↦ ?_, fun p ↦ ?_, ?_, fun i ↦ ?_⟩
    · rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg]; simp [t]
    · have hce_all : ∀ ic : CoupledSliceIdx 6,
          Equiv.Perm.sign (coupledEdgePermHom h26 ic g) = 1 := fun ic ↦ by
        rw [coupledEdgePermHom_apply h26 ic g, hcfg]
        rfl
      have hced : Equiv.Perm.sign (centerEdgePermHom h26 p g) = 1 := by
        rw [centerEdgePermHom_apply h26 p g, hcfg]
        rfl
      have hcrn : Equiv.Perm.sign (cornerPermHom h26 g) = 1 := by
        rw [cornerPermHom_apply h26 g, hcfg]
        rfl
      exact hced.trans
        (congrArg₂ (· * ·) (congrArg₂ (· * ·) hcrn (hce_all _)) (hce_all _)).symm
    · rw [cornerOrient_def, hcfg]
      simp only [t, toAdd_ofAdd]
      decide
    · rw [coupledEdgeOrient_eq_zero_iff, hcfg]; simp [t]
  exact ⟨g, hg_ne, hfl, firstLaw_sufficient_even h26 (by decide) g hfl⟩

end RubiksCube

end Papers.arxiv_2112_08602
