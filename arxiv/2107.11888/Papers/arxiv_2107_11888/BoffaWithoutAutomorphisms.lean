module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuhair Al-Johar, "Towards an untyped proof
   of Con(NF)", arXiv:2107.11888v1, https://arxiv.org/abs/2107.11888. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11888.InterpretingNF

/-!
# Boffa Models Without Automorphisms (§§5–6 of `arXiv:2107.11888v1`)

This module formalizes Section 5 (*Boffa models without automorphisms*, `main.tex:108–155`) and
Section 6 (*Significance*, `main.tex:156–158`) of Zuhair Al-Johar, *Towards an untyped proof of
Con(NF)* (`arXiv:2107.11888v1`) over an arbitrary first-order Zermelo model `(M : Type u)` with
`[Language.setTheory.Structure M]` and `hM : IsZermeloModel M`:

1. **Axioms for Boffa Models Without Automorphisms (`main.tex:111–123`)**:
   - `RestrictionAxiomM`: $f : \mathcal{P}_M(V_\alpha) \to V_\alpha$ (`main.tex:113`).
   - `InjectivityAxiomM f (powersetM hM Vα)`: $f(x) = f(y) \to x = y$ (`main.tex:115`).
   - `UpwardAxiomM`: $\forall x \subseteq_M V_\alpha \, \exists y \in M :
     y = \{\{z, u\}_M : z, u \in_M \mathcal{P}_M(V_\alpha) \land \{f(z), f(u)\}_M \in_M x\}$
     (`main.tex:117`).
   - `DownwardAxiomM`: $\forall x \subseteq_M \mathcal{P}_M(\mathcal{P}_M(V_\alpha)) \,
     \exists y \in M : y = \{\{f(z), f(u)\}_M : z, u \in_M \mathcal{P}_M(V_\alpha) \land
     \{z, u\}_M \in_M x\}$ (`main.tex:119`).
   - Consistency from a rank-shifting automorphism (`main.tex:121`):
     `boffaWithoutAutomorphism_of_equiv`.

2. **Lemma 1 and Lemma 2 (`main.tex:136–143`)**:
   - `lemma1_exists_setPreimage_of_upwardAxiomM`: $\forall x \subseteq_M V_\alpha \,
     \exists y \in M : y = \{z \in_M \mathcal{P}_M(V_\alpha) : f(z) \in_M x\}$.
   - `lemma2_exists_setImage_of_downwardAxiomM`: $\forall x \subseteq_M \mathcal{P}_M(V_\alpha) \,
     \exists y \in M : y = \{f(z) : z \in_M x\}$.

3. **Interpretation of $\mathsf{NFU}$ over $\langle V_\alpha, \in^* \rangle$ without automorphisms
   (`main.tex:125–150`)**:
   - `complementsAxiom_memStarM_of_restriction`, `booleanUnionAxiom_memStarM_of_restriction`,
     `pairingAxiom_memStarM_of_restriction`, `singletonsAxiom_memStarM_of_restriction`
     (`main.tex:133`).
   - `setUnionAxiom_memStarM_of_upward` (`main.tex:145`),
     `unorderedCompositionAxiom_memStarM_of_upward_downward` (`main.tex:147`),
     `unorderedIntersectionAxiom_memStarM_of_downward` (`main.tex:149`),
     `finSF_memStarM_of_boffaWithoutAutomorphism`, and
     `nfuAxioms_memStarM_of_boffaWithoutAutomorphism` (with zero extra closure binders beyond
     `IsZermeloModel M` and `IsLimitStageM hM Vα`).

4. **Proof That $f$ Is Not Necessarily an Automorphism (`main.tex:151`)**:
   - Using the transposition $g = \mathrm{swapZeroOneM}\ hM$ of $0_M = \emptyset_M$ and
     $1_M = \{\emptyset_M\}_M$, we prove directly in Zermelo set theory (via
     `disjointZeroOnePairsM` and `swapPairImageM`, constructing $A \cup_M B$ verbatim as in
     `main.tex:151`) that $f = j \circ g$ satisfies all four Section 5 axioms
     (`boffaAxioms_comp_swapZeroOneM`) yet fails to preserve $\in_M$ on $\mathcal{P}_M(V_\alpha)$
     (`not_automorphism_comp_swapZeroOneM`).
-/

public section

universe u

namespace Papers.arxiv_2107_11888

open FirstOrder Language

/-! ### Section 5: Axioms for Boffa models without automorphisms (`main.tex:111–123`) -/

/-- **Restriction** axiom (`main.tex:113`): $f : V_{\alpha+1} \to V_\alpha$, where
$V_{\alpha+1} = \mathcal{P}_M(V_\alpha)$. -/
def RestrictionAxiomM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (f : M → M) : Prop :=
  ∀ x : M, memM x (powersetM hM Vα) → memM (f x) Vα

@[simp]
theorem restrictionAxiomM_iff {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M} :
    RestrictionAxiomM hM Vα f ↔ ∀ x : M, memM x (powersetM hM Vα) → memM (f x) Vα := by rfl

/-- **Upward** axiom (`main.tex:117`):
$$\forall x \subseteq_M V_\alpha \, \exists y \in M :
  y = \{\{z, u\}_M : z, u \in_M V_{\alpha+1} \land \{f(z), f(u)\}_M \in_M x\}.$$ -/
def UpwardAxiomM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (f : M → M) : Prop :=
  ∀ x : M, subsetM x Vα →
    ∃ y : M, ∀ p : M, memM p y ↔
      ∃ z u : M, memM z (powersetM hM Vα) ∧ memM u (powersetM hM Vα) ∧
        p = pairM hM z u ∧ memM (pairM hM (f z) (f u)) x

@[simp]
theorem upwardAxiomM_iff {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M} :
    UpwardAxiomM hM Vα f ↔
      ∀ x : M, subsetM x Vα →
        ∃ y : M, ∀ p : M, memM p y ↔
          ∃ z u : M, memM z (powersetM hM Vα) ∧ memM u (powersetM hM Vα) ∧
            p = pairM hM z u ∧ memM (pairM hM (f z) (f u)) x := by rfl

/-- **Downward** axiom (`main.tex:119`):
$$\forall x \subseteq_M V_{\alpha+2} \, \exists y \in M :
  y = \{\{f(z), f(u)\}_M : z, u \in_M V_{\alpha+1} \land \{z, u\}_M \in_M x\},$$
where $V_{\alpha+2} = \mathcal{P}_M(\mathcal{P}_M(V_\alpha))$. -/
def DownwardAxiomM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (f : M → M) : Prop :=
  ∀ x : M, subsetM x (powersetM hM (powersetM hM Vα)) →
    ∃ y : M, ∀ q : M, memM q y ↔
      ∃ z u : M, memM z (powersetM hM Vα) ∧ memM u (powersetM hM Vα) ∧
        q = pairM hM (f z) (f u) ∧ memM (pairM hM z u) x

@[simp]
theorem downwardAxiomM_iff {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M} :
    DownwardAxiomM hM Vα f ↔
      ∀ x : M, subsetM x (powersetM hM (powersetM hM Vα)) →
        ∃ y : M, ∀ q : M, memM q y ↔
          ∃ z u : M, memM z (powersetM hM Vα) ∧ memM u (powersetM hM Vα) ∧
            q = pairM hM (f z) (f u) ∧ memM (pairM hM z u) x := by rfl

/-! ### Stage closure helpers -/

theorem unorderedPairsM_subset_powersetM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (D : M) :
    subsetM (unorderedPairsM hM D) (powersetM hM D) := by
  rw [subsetM_iff]
  intro p hp
  obtain ⟨a, b, ha, hb, rfl⟩ := (memM_unorderedPairsM hM).mp hp
  exact pairM_mem_powersetM hM ha hb

theorem singletonsM_subset_of_isLimitStageM {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα x : M} (hLim : IsLimitStageM hM Vα) (hx : subsetM x Vα) :
    subsetM (singletonsM hM x) Vα := by
  rw [subsetM_iff]
  intro p hp
  obtain ⟨a, hax, rfl⟩ := (memM_singletonsM hM).mp hp
  exact singletonM_mem_of_isLimitStageM hLim ((subsetM_iff.mp hx) a hax)

/-! ### Consistency of the Section 5 axioms from a rank-shifting automorphism (`main.tex:121`) -/

theorem restrictionAxiomM_of_equiv {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    RestrictionAxiomM hM Vα j := by
  rw [restrictionAxiomM_iff]
  intro x hx
  exact (subsetM_iff.mp hjSub) (j x) ((equiv_map_memM j _ _).mpr hx)

theorem injectivityAxiomM_of_equiv {M : Type u} [Language.setTheory.Structure M]
    (D : M) (j : M ≃[Language.setTheory] M) :
    InjectivityAxiomM j D := by
  rw [injectivityAxiomM_iff]
  intro _ _ _ _ h
  exact j.injective h

theorem upwardAxiomM_of_equiv {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) :
    UpwardAxiomM hM Vα j := by
  rw [upwardAxiomM_iff]
  intro x _
  let Vα1 := powersetM hM Vα
  refine ⟨interM hM (j.symm x) (unorderedPairsM hM Vα1), fun p => ?_⟩
  rw [memM_interM, memM_unorderedPairsM]
  constructor
  · rintro ⟨hpj, z, u, hz, hu, rfl⟩
    refine ⟨z, u, hz, hu, rfl, ?_⟩
    rw [← equiv_map_pairM hM j]
    have h := (equiv_map_memM j (pairM hM z u) (j.symm x)).mpr hpj
    rwa [j.apply_symm_apply] at h
  · rintro ⟨z, u, hz, hu, rfl, hjx⟩
    refine ⟨?_, z, u, hz, hu, rfl⟩
    rw [← equiv_map_memM j, j.apply_symm_apply, equiv_map_pairM hM j]
    exact hjx

theorem downwardAxiomM_of_equiv {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) :
    DownwardAxiomM hM Vα j := by
  rw [downwardAxiomM_iff]
  intro x _
  let Vα1 := powersetM hM Vα
  refine ⟨j (interM hM x (unorderedPairsM hM Vα1)), fun q => ?_⟩
  rw [equiv_memM_apply_iff j, memM_interM, memM_unorderedPairsM]
  constructor
  · rintro ⟨hqx, z, u, hz, hu, hqEq⟩
    refine ⟨z, u, hz, hu, ?_, hqEq ▸ hqx⟩
    rw [← equiv_map_pairM hM j, ← hqEq, j.apply_symm_apply]
  · rintro ⟨z, u, hz, hu, rfl, hzx⟩
    have hq : j.symm (pairM hM (j z) (j u)) = pairM hM z u := by
      rw [← equiv_map_pairM hM j, j.symm_apply_apply]
    rw [hq]
    exact ⟨hzx, z, u, hz, hu, rfl⟩

/-- **Consistency from an external rank-shifting automorphism (`main.tex:121`)**:
Any automorphism $j : M \simeq M$ with $j(\mathcal{P}_M(V_\alpha)) \subseteq_M V_\alpha$ satisfies
`RestrictionAxiomM`, `InjectivityAxiomM`, `UpwardAxiomM`, and `DownwardAxiomM`. -/
theorem boffaWithoutAutomorphism_of_equiv {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    RestrictionAxiomM hM Vα j ∧
      InjectivityAxiomM j (powersetM hM Vα) ∧
      UpwardAxiomM hM Vα j ∧
      DownwardAxiomM hM Vα j :=
  ⟨restrictionAxiomM_of_equiv hM hjSub,
    injectivityAxiomM_of_equiv (powersetM hM Vα) j,
    upwardAxiomM_of_equiv hM Vα j,
    downwardAxiomM_of_equiv hM Vα j⟩

/-! ### Lemma 1 and Lemma 2 (`main.tex:136–143`) -/

/-- **Lemma 1 (`main.tex:136–138`)**:
$$\forall x \subseteq_M V_\alpha \, \exists y \in M :
  y = \{z \in_M V_{\alpha+1} : f(z) \in_M x\} = f^{-1}``x.$$
Proof (`main.tex:138`): form $\mathcal{P}_1(x) = \mathrm{singletonsM}\ hM\ x \subseteq_M V_\alpha$,
apply `UpwardAxiomM` to obtain $S = \{\{z\}_M : \{f(z)\}_M \in_M \mathcal{P}_1(x)\}$, and take
$y = \bigcup_M S$. -/
theorem lemma1_exists_setPreimage_of_upwardAxiomM {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hLim : IsLimitStageM hM Vα)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα))
    (hUp : UpwardAxiomM hM Vα f)
    {x : M} (hxSub : subsetM x Vα) :
    ∃ y : M, ∀ z : M, memM z y ↔ memM z (powersetM hM Vα) ∧ memM (f z) x := by
  have hP1Sub : subsetM (singletonsM hM x) Vα := singletonsM_subset_of_isLimitStageM hLim hxSub
  obtain ⟨S, hS⟩ := (upwardAxiomM_iff.mp hUp) (singletonsM hM x) hP1Sub
  refine ⟨sUnionM hM S, fun z => ?_⟩
  rw [memM_sUnionM]
  constructor
  · rintro ⟨p, hzp, hpS⟩
    obtain ⟨a, b, haV1, hbV1, rfl, hfab⟩ := (hS p).mp hpS
    obtain ⟨w, hwx, hfw⟩ := (memM_singletonsM hM).mp hfab
    obtain ⟨hfa, hfb⟩ := (pairM_eq_singletonM_iff hM).mp hfw
    have hab : a = b := (injectivityAxiomM_iff.mp hfInj) a b haV1 hbV1 (hfa.trans hfb.symm)
    subst hab
    have hza : z = a := by simpa using (memM_pairM hM).mp hzp
    subst hza
    exact ⟨haV1, hfa ▸ hwx⟩
  · rintro ⟨hzV1, hfz⟩
    refine ⟨singletonM hM z, (memM_singletonM hM).mpr rfl, (hS (singletonM hM z)).mpr ?_⟩
    exact ⟨z, z, hzV1, hzV1, singletonM_def hM z,
      (memM_singletonsM hM).mpr ⟨f z, hfz, (singletonM_def hM (f z)).symm⟩⟩

/-- **Lemma 2 (`main.tex:141–143`)**:
$$\forall x \subseteq_M V_{\alpha+1} \, \exists y \in M : y = \{f(z) : z \in_M x\} = f``x.$$
Proof (`main.tex:143`): form $\mathcal{P}_1(x) = \mathrm{singletonsM}\ hM\ x \subseteq_M
(V_{\alpha+1})^2 \subseteq_M V_{\alpha+2}$, apply `DownwardAxiomM` to obtain
$S = \{\{f(z)\}_M : \{z\}_M \in_M \mathcal{P}_1(x)\}$, and take $y = \bigcup_M S$. -/
theorem lemma2_exists_setImage_of_downwardAxiomM {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hDown : DownwardAxiomM hM Vα f)
    {x : M} (hxSub : subsetM x (powersetM hM Vα)) :
    ∃ y : M, ∀ w : M, memM w y ↔ ∃ z : M, memM z x ∧ f z = w := by
  have hP1Sub : subsetM (singletonsM hM x) (powersetM hM (powersetM hM Vα)) :=
    subsetM_trans (singletonsM_subset_unorderedPairsM hM hxSub)
      (unorderedPairsM_subset_powersetM hM (powersetM hM Vα))
  obtain ⟨S, hS⟩ := (downwardAxiomM_iff.mp hDown) (singletonsM hM x) hP1Sub
  refine ⟨sUnionM hM S, fun w => ?_⟩
  rw [memM_sUnionM]
  constructor
  · rintro ⟨q, hwq, hqS⟩
    obtain ⟨a, b, _, _, rfl, hab⟩ := (hS q).mp hqS
    obtain ⟨z, hzx, habz⟩ := (memM_singletonsM hM).mp hab
    obtain ⟨haz, hbz⟩ := (pairM_eq_singletonM_iff hM).mp habz
    rw [haz, hbz] at hwq
    have hwEq : w = f z := by simpa using (memM_pairM hM).mp hwq
    exact ⟨z, hzx, hwEq.symm⟩
  · rintro ⟨z, hzx, rfl⟩
    have hzV1 : memM z (powersetM hM Vα) := (subsetM_iff.mp hxSub) z hzx
    refine ⟨singletonM hM (f z), (memM_singletonM hM).mpr rfl, (hS (singletonM hM (f z))).mpr ?_⟩
    exact ⟨z, z, hzV1, hzV1, singletonM_def hM (f z),
      (memM_singletonsM hM).mpr ⟨z, hzx, (singletonM_def hM z).symm⟩⟩

/-! ### Interpreting $\mathsf{NFU}$ over $\langle V_\alpha, \in^* \rangle$ without automorphisms
(`main.tex:125–150`) -/

/-- The $\in^*$-extension of $x$ in $(V_\alpha, \in^*)$ for a general injective map
$f : \mathcal{P}_M(V_\alpha) \to V_\alpha$: returns the unique $a \in_M \mathcal{P}_M(V_\alpha)$
with $f(a) = x$ when $x \in f\mathcal{P}_M(V_\alpha)$, and $\emptyset_M$ otherwise
(`main.tex:128`). -/
noncomputable def extStarGeneralM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (f : M → M) (x : M) : M := by
  classical
  exact if h : ∃ a : M, memM a (powersetM hM Vα) ∧ f a = x then Classical.choose h else emptyM hM

theorem extStarGeneralM_mem_powersetM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (f : M → M) (x : M) :
    memM (extStarGeneralM hM Vα f x) (powersetM hM Vα) := by
  classical
  unfold extStarGeneralM
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · rw [memM_powersetM, subsetM_iff]
    intro z hz
    exact False.elim (not_memM_emptyM hM z hz)

theorem memM_extStarGeneralM_iff_memStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {f : M → M}
    (hfInj : InjectivityAxiomM f (powersetM hM Vα)) {y x : M} :
    memM y (extStarGeneralM hM Vα f x) ↔ memStarM f (powersetM hM Vα) y x := by
  classical
  unfold extStarGeneralM
  split_ifs with h
  · obtain ⟨haV1, hfa⟩ := Classical.choose_spec h
    have hstar := memStarM_apply (injectivityAxiomM_iff.mp hfInj) haV1 (y := y)
    rw [hfa] at hstar
    exact hstar.symm
  · rw [memStarM_iff]
    constructor
    · intro hy
      exact False.elim (not_memM_emptyM hM y hy)
    · rintro ⟨a, haV1, hfa, _⟩
      exact False.elim (h ⟨a, haV1, hfa⟩)

theorem isRelPair_memStarM_of_restriction {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα))
    {a b : M} (ha : memM a Vα) (hb : memM b Vα) :
    IsRelPair {w | memM w Vα} (memStarM f (powersetM hM Vα)) (pairStarM hM f a b) a b := by
  have hp : memM (pairM hM a b) (powersetM hM Vα) := pairM_mem_powersetM hM ha hb
  rw [isRelPair_iff]
  refine ⟨by
    change memM (pairStarM hM f a b) Vα
    rw [pairStarM_def]
    exact (restrictionAxiomM_iff.mp hRestr) _ hp, fun z _ => ?_⟩
  rw [pairStarM_def, memStarM_apply (injectivityAxiomM_iff.mp hfInj) hp, memM_pairM]

/-- Set-Extensionality on the set sort $f\mathcal{P}_M(V_\alpha)$ (`main.tex:128–130`). -/
theorem nfuSetExtensionalityAxiom_memStarM_of_injective {M : Type u}
    [Language.setTheory.Structure M] {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hfInj : InjectivityAxiomM f (powersetM hM Vα)) :
    NFUSetExtensionalityAxiom {w | memM w Vα}
      {w | ∃ a : M, memM a (powersetM hM Vα) ∧ f a = w}
      (memStarM f (powersetM hM Vα)) := by
  rw [nfuSetExtensionalityAxiom_iff]
  rintro _ ⟨a, haV1, rfl⟩ _ ⟨b, hbV1, rfl⟩ hab
  have haSub : subsetM a Vα := (memM_powersetM hM).mp haV1
  have hbSub : subsetM b Vα := (memM_powersetM hM).mp hbV1
  have habEq : a = b := by
    apply extM hM
    intro z
    constructor
    · intro hza
      have h1 := (memStarM_apply (injectivityAxiomM_iff.mp hfInj) haV1 (y := z)).mpr hza
      exact (memStarM_apply (injectivityAxiomM_iff.mp hfInj) hbV1 (y := z)).mp
        ((hab z ((subsetM_iff.mp haSub) z hza)).mp h1)
    · intro hzb
      have h1 := (memStarM_apply (injectivityAxiomM_iff.mp hfInj) hbV1 (y := z)).mpr hzb
      exact (memStarM_apply (injectivityAxiomM_iff.mp hfInj) haV1 (y := z)).mp
        ((hab z ((subsetM_iff.mp hbSub) z hzb)).mpr h1)
  rw [habEq]

/-- **Complements** in $(V_\alpha, \in^*)$ (`main.tex:133`). -/
theorem complementsAxiom_memStarM_of_restriction {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα)) :
    ComplementsAxiom {w | memM w Vα} (memStarM f (powersetM hM Vα)) := by
  rw [complementsAxiom_iff]
  intro x _
  let c := sdiffM hM Vα (extStarGeneralM hM Vα f x)
  have hc : memM c (powersetM hM Vα) :=
    (memM_powersetM hM).mpr (subsetM_iff.mpr fun z hz => ((memM_sdiffM hM).mp hz).1)
  refine ⟨f c, (restrictionAxiomM_iff.mp hRestr) c hc, fun z hz => ?_⟩
  rw [memStarM_apply (injectivityAxiomM_iff.mp hfInj) hc, memM_sdiffM,
    memM_extStarGeneralM_iff_memStarM hM hfInj, and_iff_right (show memM z Vα from hz)]

/-- **Boolean union** in $(V_\alpha, \in^*)$ (`main.tex:133`). -/
theorem booleanUnionAxiom_memStarM_of_restriction {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα)) :
    BooleanUnionAxiom {w | memM w Vα} (memStarM f (powersetM hM Vα)) := by
  rw [booleanUnionAxiom_iff]
  intro x _ y _
  let u := unionM hM (extStarGeneralM hM Vα f x) (extStarGeneralM hM Vα f y)
  have hu : memM u (powersetM hM Vα) := by
    rw [memM_powersetM, subsetM_iff]
    intro z hz
    rcases (memM_unionM hM).mp hz with hzx | hzy
    · exact (subsetM_iff.mp ((memM_powersetM hM).mp (extStarGeneralM_mem_powersetM hM Vα f x)))
        z hzx
    · exact (subsetM_iff.mp ((memM_powersetM hM).mp (extStarGeneralM_mem_powersetM hM Vα f y)))
        z hzy
  refine ⟨f u, (restrictionAxiomM_iff.mp hRestr) u hu, fun z _ => ?_⟩
  rw [memStarM_apply (injectivityAxiomM_iff.mp hfInj) hu, memM_unionM,
    memM_extStarGeneralM_iff_memStarM hM hfInj, memM_extStarGeneralM_iff_memStarM hM hfInj]

/-- **Pairing** in $(V_\alpha, \in^*)$ (`main.tex:133`). -/
theorem pairingAxiom_memStarM_of_restriction {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα)) :
    PairingAxiom {w | memM w Vα} (memStarM f (powersetM hM Vα)) := by
  rw [pairingAxiom_iff]
  intro a ha b hb
  obtain ⟨hpV, hp⟩ := isRelPair_iff.mp (isRelPair_memStarM_of_restriction hRestr hfInj ha hb)
  exact ⟨pairStarM hM f a b, hpV, hp⟩

/-- **Singletons** in $(V_\alpha, \in^*)$ (`main.tex:133`). -/
theorem singletonsAxiom_memStarM_of_restriction {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα)) :
    SingletonsAxiom {w | memM w Vα} (memStarM f (powersetM hM Vα)) :=
  singletonsAxiom_of_pairingAxiom (pairingAxiom_memStarM_of_restriction hRestr hfInj)

/-- **The proof of set unions (`main.tex:145`)**:
Let $x \in_M V_\alpha$ and $e_x = f^{-1}(x) \subseteq_M V_\alpha$. By **Lemma 1**
(`lemma1_exists_setPreimage_of_upwardAxiomM`), we obtain $k = \{z \in_M V_{\alpha+1} :
f(z) \in_M e_x\}$. Then $\bigcup_M k \in_M V_{\alpha+1}$, and $f(\bigcup_M k) \in_M V_\alpha$ is
the $\in^*$-set union of $x$. -/
theorem setUnionAxiom_memStarM_of_upward {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hLim : IsLimitStageM hM Vα)
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα))
    (hUp : UpwardAxiomM hM Vα f) :
    SetUnionAxiom {w | memM w Vα} (memStarM f (powersetM hM Vα)) := by
  rw [setUnionAxiom_iff]
  intro x _
  let Vα1 := powersetM hM Vα
  have heSub : subsetM (extStarGeneralM hM Vα f x) Vα :=
    (memM_powersetM hM).mp (extStarGeneralM_mem_powersetM hM Vα f x)
  obtain ⟨k, hk⟩ := lemma1_exists_setPreimage_of_upwardAxiomM hLim hfInj hUp heSub
  have hUkV1 : memM (sUnionM hM k) Vα1 := by
    rw [memM_powersetM, subsetM_iff]
    intro z hz
    obtain ⟨w, hzw, hwk⟩ := (memM_sUnionM hM).mp hz
    exact (subsetM_iff.mp ((memM_powersetM hM).mp ((hk w).mp hwk).1)) z hzw
  refine ⟨f (sUnionM hM k), (restrictionAxiomM_iff.mp hRestr) _ hUkV1, fun z _ => ?_⟩
  rw [memStarM_apply (injectivityAxiomM_iff.mp hfInj) hUkV1, memM_sUnionM]
  constructor
  · rintro ⟨a, hza, hak⟩
    obtain ⟨haV1, hfa⟩ := (hk a).mp hak
    exact ⟨f a, (restrictionAxiomM_iff.mp hRestr) a haV1,
      (memStarM_apply (injectivityAxiomM_iff.mp hfInj) haV1).mpr hza,
      (memM_extStarGeneralM_iff_memStarM hM hfInj).mp hfa⟩
  · rintro ⟨w, _, hzw, hwx⟩
    obtain ⟨a, haV1, rfl, hza⟩ := (memStarM_iff).mp hzw
    exact ⟨a, hza, (hk a).mpr ⟨haV1, (memM_extStarGeneralM_iff_memStarM hM hfInj).mpr hwx⟩⟩

/-- **Proof of Unordered Composition (`main.tex:147`)**:
For $R, S \in_M V_\alpha$, let $c = f^{-1}``e_R$ and $d = f^{-1}``e_S$ by **Lemma 1**, take
$K = (c \circ^* d) \cap_M V_\alpha^2 \subseteq_M V_{\alpha+1}$, take $f``K \in_M V_{\alpha+1}$ by
**Lemma 2**, and return $f(f``K) \in_M V_\alpha$. -/
theorem unorderedCompositionAxiom_memStarM_of_upward_downward {M : Type u}
    [Language.setTheory.Structure M] {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hLim : IsLimitStageM hM Vα)
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα))
    (hUp : UpwardAxiomM hM Vα f)
    (hDown : DownwardAxiomM hM Vα f) :
    UnorderedCompositionAxiom {w | memM w Vα} (memStarM f (powersetM hM Vα)) (pairStarM hM f) := by
  rw [unorderedCompositionAxiom_iff]
  intro R _ S _
  let Vα1 := powersetM hM Vα
  have heRSub : subsetM (extStarGeneralM hM Vα f R) Vα :=
    (memM_powersetM hM).mp (extStarGeneralM_mem_powersetM hM Vα f R)
  have heSSub : subsetM (extStarGeneralM hM Vα f S) Vα :=
    (memM_powersetM hM).mp (extStarGeneralM_mem_powersetM hM Vα f S)
  obtain ⟨c, hc⟩ := lemma1_exists_setPreimage_of_upwardAxiomM hLim hfInj hUp heRSub
  obtain ⟨d, hd⟩ := lemma1_exists_setPreimage_of_upwardAxiomM hLim hfInj hUp heSSub
  let K := interM hM (unorderedCompM hM c d) (unorderedPairsM hM Vα)
  have hKSub : subsetM K Vα1 := by
    rw [subsetM_iff]
    intro p hp
    obtain ⟨a, b, haV, hbV, rfl⟩ := (memM_unorderedPairsM hM).mp ((memM_interM hM).mp hp).2
    exact pairM_mem_powersetM hM haV hbV
  obtain ⟨fK, hfK⟩ := lemma2_exists_setImage_of_downwardAxiomM hDown hKSub
  have hfKV1 : memM fK Vα1 := by
    rw [memM_powersetM, subsetM_iff]
    intro w hw
    obtain ⟨z, hzK, rfl⟩ := (hfK w).mp hw
    exact (restrictionAxiomM_iff.mp hRestr) z ((subsetM_iff.mp hKSub) z hzK)
  refine ⟨f fK, (restrictionAxiomM_iff.mp hRestr) fK hfKV1, fun p _ => ?_⟩
  rw [memStarM_apply (injectivityAxiomM_iff.mp hfInj) hfKV1, hfK p]
  constructor
  · rintro ⟨w, hwK, rfl⟩
    obtain ⟨hwC, hwU⟩ := (memM_interM hM).mp hwK
    obtain ⟨x, z, rfl, y, hxyc, hyzd⟩ := (memM_unorderedCompM hM).mp hwC
    obtain ⟨a, b, haV, hbV, hab⟩ := (memM_unorderedPairsM hM).mp hwU
    have hxV : memM x Vα := by
      have : memM x (pairM hM a b) := by rw [← hab]; exact (memM_pairM hM).mpr (Or.inl rfl)
      rcases (memM_pairM hM).mp this with rfl | rfl <;> assumption
    have hzV : memM z Vα := by
      have : memM z (pairM hM a b) := by rw [← hab]; exact (memM_pairM hM).mpr (Or.inr rfl)
      rcases (memM_pairM hM).mp this with rfl | rfl <;> assumption
    obtain ⟨hxyV1, hxyR⟩ := (hc (pairM hM x y)).mp hxyc
    obtain ⟨_, hyzS⟩ := (hd (pairM hM y z)).mp hyzd
    have hyV : memM y Vα :=
      (subsetM_iff.mp ((memM_powersetM hM).mp hxyV1)) y ((memM_pairM hM).mpr (Or.inr rfl))
    exact ⟨x, hxV, z, hzV, (pairStarM_def hM f x z).symm, y, hyV,
      (pairStarM_def hM f x y).symm ▸ (memM_extStarGeneralM_iff_memStarM hM hfInj).mp hxyR,
      (pairStarM_def hM f y z).symm ▸ (memM_extStarGeneralM_iff_memStarM hM hfInj).mp hyzS⟩
  · rintro ⟨x, hxV, z, hzV, rfl, y, hyV, hxyR, hyzS⟩
    refine ⟨pairM hM x z, (memM_interM hM).mpr ⟨(memM_unorderedCompM hM).mpr ⟨x, z, rfl, y, ?_, ?_⟩,
      (memM_unorderedPairsM hM).mpr ⟨x, z, hxV, hzV, rfl⟩⟩, (pairStarM_def hM f x z).symm⟩
    · exact (hc (pairM hM x y)).mpr ⟨pairM_mem_powersetM hM hxV hyV,
        (memM_extStarGeneralM_iff_memStarM hM hfInj).mpr (pairStarM_def hM f x y ▸ hxyR)⟩
    · exact (hd (pairM hM y z)).mpr ⟨pairM_mem_powersetM hM hyV hzV,
        (memM_extStarGeneralM_iff_memStarM hM hfInj).mpr (pairStarM_def hM f y z ▸ hyzS)⟩

/-- **Proof of the Unordered Intersection Relation Set (`main.tex:149`)**:
Start from $\Pi = \mathrm{intersectingSubsetsM}\ hM\ V_{\alpha+1} \subseteq_M V_{\alpha+2}$.
By `DownwardAxiomM` we obtain $K = \{\{f(a), f(b)\}_M : \{a, b\}_M \in_M \Pi\} \subseteq_M
V_{\alpha+1}$, by **Lemma 2** we obtain $f``K \in_M V_{\alpha+1}$, and $f(f``K) \in_M V_\alpha$
is the $\in^*$-unordered intersection relation set. -/
theorem unorderedIntersectionAxiom_memStarM_of_downward {M : Type u}
    [Language.setTheory.Structure M] {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα))
    (hDown : DownwardAxiomM hM Vα f) :
    UnorderedIntersectionAxiom {w | memM w Vα} (memStarM f (powersetM hM Vα)) (pairStarM hM f) := by
  rw [unorderedIntersectionAxiom_iff]
  let Vα1 := powersetM hM Vα
  let Pi0 := intersectingSubsetsM hM Vα1
  have hPiSub : subsetM Pi0 (powersetM hM Vα1) :=
    subsetM_trans (intersectingSubsetsM_subset_unorderedPairsM hM Vα1)
      (unorderedPairsM_subset_powersetM hM Vα1)
  obtain ⟨K, hK⟩ := (downwardAxiomM_iff.mp hDown) Pi0 hPiSub
  have hKSub : subsetM K Vα1 := by
    rw [subsetM_iff]
    intro q hq
    obtain ⟨a, b, haV1, hbV1, rfl, _⟩ := (hK q).mp hq
    exact pairM_mem_powersetM hM
      ((restrictionAxiomM_iff.mp hRestr) a haV1)
      ((restrictionAxiomM_iff.mp hRestr) b hbV1)
  obtain ⟨fK, hfK⟩ := lemma2_exists_setImage_of_downwardAxiomM hDown hKSub
  have hfKV1 : memM fK Vα1 := by
    rw [memM_powersetM, subsetM_iff]
    intro w hw
    obtain ⟨z, hzK, rfl⟩ := (hfK w).mp hw
    exact (restrictionAxiomM_iff.mp hRestr) z ((subsetM_iff.mp hKSub) z hzK)
  refine ⟨f fK, (restrictionAxiomM_iff.mp hRestr) fK hfKV1, fun p _ => ?_⟩
  rw [memStarM_apply (injectivityAxiomM_iff.mp hfInj) hfKV1, hfK p]
  constructor
  · rintro ⟨w, hwK, rfl⟩
    obtain ⟨a, b, haV1, hbV1, rfl, habPi⟩ := (hK w).mp hwK
    obtain ⟨a', b', _, _, habEq, z, hza', hzb'⟩ := (memM_intersectingSubsetsM hM).mp habPi
    have hmem : ∀ u : M, memM u (pairM hM a b) → memM z u := by
      intro u hu
      rw [habEq] at hu
      rcases (memM_pairM hM).mp hu with rfl | rfl <;> assumption
    have hza : memM z a := hmem a ((memM_pairM hM).mpr (Or.inl rfl))
    have hzb : memM z b := hmem b ((memM_pairM hM).mpr (Or.inr rfl))
    have hzV : memM z Vα := (subsetM_iff.mp ((memM_powersetM hM).mp haV1)) z hza
    exact ⟨f a, (restrictionAxiomM_iff.mp hRestr) a haV1,
      f b, (restrictionAxiomM_iff.mp hRestr) b hbV1,
      (pairStarM_def hM f (f a) (f b)).symm, z, hzV,
      (memStarM_apply (injectivityAxiomM_iff.mp hfInj) haV1).mpr hza,
      (memStarM_apply (injectivityAxiomM_iff.mp hfInj) hbV1).mpr hzb⟩
  · rintro ⟨x, _, y, _, rfl, z, _, hzx, hzy⟩
    obtain ⟨a, haV1, rfl, hza⟩ := (memStarM_iff).mp hzx
    obtain ⟨b, hbV1, rfl, hzb⟩ := (memStarM_iff).mp hzy
    refine ⟨pairM hM (f a) (f b), (hK _).mpr ⟨a, b, haV1, hbV1, rfl, ?_⟩,
      (pairStarM_def hM f (f a) (f b)).symm⟩
    exact (memM_intersectingSubsetsM hM).mpr ⟨a, b, haV1, hbV1, rfl, z, hza, hzb⟩

/-- **Main Theorem of Section 5 (`main.tex:125–150`)**:
Under `IsZermeloModel M`, `IsLimitStageM hM Vα`, `RestrictionAxiomM`, `InjectivityAxiomM`,
`UpwardAxiomM`, and `DownwardAxiomM` (without assuming that $f$ is an automorphism),
$(V_\alpha, \in^*)$ models $\mathsf{Fin.SF}$. -/
theorem finSF_memStarM_of_boffaWithoutAutomorphism {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hLim : IsLimitStageM hM Vα)
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα))
    (hUp : UpwardAxiomM hM Vα f)
    (hDown : DownwardAxiomM hM Vα f) :
    FinSF {w | memM w Vα} (memStarM f (powersetM hM Vα)) (pairStarM hM f) :=
  finSF_iff.mpr
    ⟨fun _ ha _ hb => isRelPair_memStarM_of_restriction hRestr hfInj ha hb,
      complementsAxiom_memStarM_of_restriction hRestr hfInj,
      pairingAxiom_memStarM_of_restriction hRestr hfInj,
      setUnionAxiom_memStarM_of_upward hLim hRestr hfInj hUp,
      unorderedCompositionAxiom_memStarM_of_upward_downward hLim hRestr hfInj hUp hDown,
      unorderedIntersectionAxiom_memStarM_of_downward hRestr hfInj hDown⟩

/-- Under the Section 5 axioms without automorphisms,
$(V_\alpha, f``V_{\alpha+1}, \in^*)$ models $\mathsf{NFU}$ (`main.tex:130–150`). -/
theorem nfuAxioms_memStarM_of_boffaWithoutAutomorphism {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {f : M → M}
    (hLim : IsLimitStageM hM Vα)
    (hRestr : RestrictionAxiomM hM Vα f)
    (hfInj : InjectivityAxiomM f (powersetM hM Vα))
    (hUp : UpwardAxiomM hM Vα f)
    (hDown : DownwardAxiomM hM Vα f) :
    NFUAxioms {w | memM w Vα} {w | ∃ a : M, memM a (powersetM hM Vα) ∧ f a = w}
      (memStarM f (powersetM hM Vα)) (pairStarM hM f) :=
  nfuAxioms_iff.mpr
    ⟨fun _ ⟨a, haV1, hfa⟩ => hfa ▸ (restrictionAxiomM_iff.mp hRestr) a haV1,
      nfuSetExtensionalityAxiom_memStarM_of_injective hfInj,
      finSF_memStarM_of_boffaWithoutAutomorphism hLim hRestr hfInj hUp hDown⟩

/-! ### Proof that $f$ is not necessarily an automorphism (`main.tex:151`) -/

/-- Any `Language.setTheory` automorphism $j : M \simeq M$ commutes with `swapZeroOneM hM`
because $j(0_M) = 0_M$ and $j(1_M) = 1_M$. -/
theorem equiv_comp_swapZeroOneM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (j : M ≃[Language.setTheory] M) (x : M) :
    j (swapZeroOneM hM x) = swapZeroOneM hM (j x) := by
  have hj0 : j (emptyM hM) = emptyM hM := equiv_map_emptyM hM j
  have hj1 : j (singletonM hM (emptyM hM)) = singletonM hM (emptyM hM) := by
    rw [equiv_map_singletonM hM j, hj0]
  by_cases h0 : x = emptyM hM
  · subst h0; simp [hj0, hj1]
  · by_cases h1 : x = singletonM hM (emptyM hM)
    · subst h1; simp [hj0, hj1]
    · have hjx0 : j x ≠ emptyM hM := fun h => h0 (j.injective (h.trans hj0.symm))
      have hjx1 : j x ≠ singletonM hM (emptyM hM) := fun h => h1 (j.injective (h.trans hj1.symm))
      rw [swapZeroOneM_of_ne hM h0 h1, swapZeroOneM_of_ne hM hjx0 hjx1]

theorem empty_and_one_mem_powersetM_of_isLimitStageM {M : Type u}
    [Language.setTheory.Structure M] {hM : IsZermeloModel M} {Vα : M}
    (hLim : IsLimitStageM hM Vα) :
    memM (emptyM hM) (powersetM hM Vα) ∧
      memM (singletonM hM (emptyM hM)) (powersetM hM Vα) := by
  refine ⟨(memM_powersetM hM).mpr (subsetM_iff.mpr fun z hz =>
      False.elim (not_memM_emptyM hM z hz)), ?_⟩
  rw [singletonM_def]
  have h0V : memM (emptyM hM) Vα := (isLimitStageM_iff.mp hLim).1
  exact pairM_mem_powersetM hM h0V h0V

theorem swapZeroOneM_mem_powersetM_iff {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} (hLim : IsLimitStageM hM Vα) (x : M) :
    memM (swapZeroOneM hM x) (powersetM hM Vα) ↔ memM x (powersetM hM Vα) := by
  obtain ⟨h0V1, h1V1⟩ := empty_and_one_mem_powersetM_of_isLimitStageM hLim
  by_cases h0 : x = emptyM hM
  · subst h0; simp [h0V1, h1V1]
  · by_cases h1 : x = singletonM hM (emptyM hM)
    · subst h1; simp [h0V1, h1V1]
    · rw [swapZeroOneM_of_ne hM h0 h1]

private lemma pairM_eq_pairM_swap_map {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (g : M → M) {a b c d : M}
    (h : pairM hM a b = pairM hM c d) :
    pairM hM (g a) (g b) = pairM hM (g c) (g d) := by
  have ha : a = c ∨ a = d := (memM_pairM hM).mp (h ▸ (memM_pairM hM).mpr (Or.inl rfl))
  have hb : b = c ∨ b = d := (memM_pairM hM).mp (h ▸ (memM_pairM hM).mpr (Or.inr rfl))
  have hc : c = a ∨ c = b := (memM_pairM hM).mp (h.symm ▸ (memM_pairM hM).mpr (Or.inl rfl))
  have hd : d = a ∨ d = b := (memM_pairM hM).mp (h.symm ▸ (memM_pairM hM).mpr (Or.inr rfl))
  apply extM hM
  intro w
  rw [memM_pairM, memM_pairM]
  constructor
  · rintro (rfl | rfl)
    · rcases ha with rfl | rfl <;> [left; right] <;> rfl
    · rcases hb with rfl | rfl <;> [left; right] <;> rfl
  · rintro (rfl | rfl)
    · rcases hc with rfl | rfl <;> [left; right] <;> rfl
    · rcases hd with rfl | rfl <;> [left; right] <;> rfl

/-- **Theorem (`main.tex:151`)**:
In any `IsZermeloModel M` with a limit stage $V_\alpha$ and a rank-shifting automorphism
$j : M \simeq M$ satisfying $j(\mathcal{P}_M(V_\alpha)) \subseteq_M V_\alpha$, the composite
$f = j \circ \mathrm{swapZeroOneM}\ hM$ satisfies all four Section 5 axioms (`RestrictionAxiomM`,
`InjectivityAxiomM`, `UpwardAxiomM`, and `DownwardAxiomM`). For the downward direction we follow
`main.tex:151` verbatim: split $x' = x \cap_M (V_{\alpha+1})^2$ into $k$ (pairs disjoint from
$\{0_M, 1_M\}_M$) and $x' \setminus_M k$, take $A = j(k)$ and
$B = \mathrm{swapPairImageM}\ hM\ (j(V_{\alpha+1}))\ (j(x' \setminus_M k))$, and return
$A \cup_M B$. -/
theorem boffaAxioms_comp_swapZeroOneM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hLim : IsLimitStageM hM Vα)
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    RestrictionAxiomM hM Vα (j ∘ swapZeroOneM hM) ∧
      InjectivityAxiomM (j ∘ swapZeroOneM hM) (powersetM hM Vα) ∧
      UpwardAxiomM hM Vα (j ∘ swapZeroOneM hM) ∧
      DownwardAxiomM hM Vα (j ∘ swapZeroOneM hM) := by
  let Vα1 := powersetM hM Vα
  let g := swapZeroOneM hM
  have hInv : ∀ z : M, memM (g z) Vα1 ↔ memM z Vα1 := swapZeroOneM_mem_powersetM_iff hLim
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [restrictionAxiomM_iff]
    intro x hx
    exact (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr ((hInv x).mpr hx))
  · rw [injectivityAxiomM_iff]
    intro x _ y _ hxy
    exact swapZeroOneM_injective hM (j.injective hxy)
  · rw [upwardAxiomM_iff]
    intro x hxSub
    obtain ⟨y0, hy0⟩ := (upwardAxiomM_iff.mp (upwardAxiomM_of_equiv hM Vα j)) x hxSub
    refine ⟨swapPairImageM hM Vα1 y0, fun p => ?_⟩
    rw [memM_swapPairImageM]
    constructor
    · rintro ⟨a, b, haV1, hbV1, rfl, haby0⟩
      obtain ⟨z, u, hzV1, huV1, habEq, hjzu⟩ := (hy0 (pairM hM a b)).mp haby0
      refine ⟨g a, g b, (hInv a).mpr haV1, (hInv b).mpr hbV1, rfl, ?_⟩
      change memM (pairM hM (j (swapZeroOneM hM (swapZeroOneM hM a)))
        (j (swapZeroOneM hM (swapZeroOneM hM b)))) x
      rw [swapZeroOneM_involutive, swapZeroOneM_involutive,
        pairM_eq_pairM_swap_map hM j habEq]
      exact hjzu
    · rintro ⟨z, u, hzV1, huV1, rfl, hjgzu⟩
      refine ⟨g z, g u, (hInv z).mpr hzV1, (hInv u).mpr huV1, ?_, ?_⟩
      · simp [g]
      · exact (hy0 _).mpr ⟨g z, g u, (hInv z).mpr hzV1, (hInv u).mpr huV1, rfl, hjgzu⟩
  · rw [downwardAxiomM_iff]
    intro x _
    let x' := interM hM x (unorderedPairsM hM Vα1)
    let k := disjointZeroOnePairsM hM x'
    let r := sdiffM hM x' k
    let A := j k
    let B := swapPairImageM hM (j Vα1) (j r)
    refine ⟨unionM hM A B, fun q => ?_⟩
    rw [memM_unionM, memM_swapPairImageM]
    constructor
    · rintro (hqA | ⟨a, b, haVj, hbVj, rfl, habjr⟩)
      · have hqk : memM (j.symm q) k := (equiv_memM_apply_iff j q k).mp hqA
        obtain ⟨hqx', h0not, h1not⟩ := (memM_disjointZeroOnePairsM hM).mp hqk
        obtain ⟨hqx, hqU⟩ := (memM_interM hM).mp hqx'
        obtain ⟨z, u, hzV1, huV1, hqEq⟩ := (memM_unorderedPairsM hM).mp hqU
        have hz0 : z ≠ emptyM hM := fun h =>
          h0not (hqEq.symm ▸ h ▸ (memM_pairM hM).mpr (Or.inl rfl))
        have hz1 : z ≠ singletonM hM (emptyM hM) := fun h =>
          h1not (hqEq.symm ▸ h ▸ (memM_pairM hM).mpr (Or.inl rfl))
        have hu0 : u ≠ emptyM hM := fun h =>
          h0not (hqEq.symm ▸ h ▸ (memM_pairM hM).mpr (Or.inr rfl))
        have hu1 : u ≠ singletonM hM (emptyM hM) := fun h =>
          h1not (hqEq.symm ▸ h ▸ (memM_pairM hM).mpr (Or.inr rfl))
        refine ⟨z, u, hzV1, huV1, ?_, hqEq ▸ hqx⟩
        change q = pairM hM (j (swapZeroOneM hM z)) (j (swapZeroOneM hM u))
        rw [swapZeroOneM_of_ne hM hz0 hz1, swapZeroOneM_of_ne hM hu0 hu1,
          ← equiv_map_pairM hM j, ← hqEq, j.apply_symm_apply]
      · have habr : memM (pairM hM (j.symm a) (j.symm b)) r := by
          rw [← equiv_map_memM j, equiv_map_pairM hM j, j.apply_symm_apply, j.apply_symm_apply]
          exact habjr
        have habx : memM (pairM hM (j.symm a) (j.symm b)) x :=
          ((memM_interM hM).mp ((memM_sdiffM hM).mp habr).1).1
        refine ⟨j.symm a, j.symm b, (equiv_memM_apply_iff j a Vα1).mp haVj,
          (equiv_memM_apply_iff j b Vα1).mp hbVj, ?_, habx⟩
        change pairM hM (g a) (g b) = pairM hM (j (g (j.symm a))) (j (g (j.symm b)))
        rw [equiv_comp_swapZeroOneM hM j, equiv_comp_swapZeroOneM hM j,
          j.apply_symm_apply, j.apply_symm_apply]
    · rintro ⟨z, u, hzV1, huV1, rfl, hzux⟩
      have hzux' : memM (pairM hM z u) x' :=
        (memM_interM hM).mpr ⟨hzux, (memM_unorderedPairsM hM).mpr ⟨z, u, hzV1, huV1, rfl⟩⟩
      by_cases hkmem : memM (pairM hM z u) k
      · left
        obtain ⟨_, h0not, h1not⟩ := (memM_disjointZeroOnePairsM hM).mp hkmem
        have hz0 : z ≠ emptyM hM := fun h => h0not (h ▸ (memM_pairM hM).mpr (Or.inl rfl))
        have hz1 : z ≠ singletonM hM (emptyM hM) := fun h =>
          h1not (h ▸ (memM_pairM hM).mpr (Or.inl rfl))
        have hu0 : u ≠ emptyM hM := fun h => h0not (h ▸ (memM_pairM hM).mpr (Or.inr rfl))
        have hu1 : u ≠ singletonM hM (emptyM hM) := fun h =>
          h1not (h ▸ (memM_pairM hM).mpr (Or.inr rfl))
        change memM (pairM hM (j (swapZeroOneM hM z)) (j (swapZeroOneM hM u))) (j k)
        rw [swapZeroOneM_of_ne hM hz0 hz1, swapZeroOneM_of_ne hM hu0 hu1,
          ← equiv_map_pairM hM j, equiv_map_memM j]
        exact hkmem
      · right
        refine ⟨j z, j u, (equiv_map_memM j _ _).mpr hzV1, (equiv_map_memM j _ _).mpr huV1, ?_, ?_⟩
        · change pairM hM (j (g z)) (j (g u)) = pairM hM (g (j z)) (g (j u))
          rw [equiv_comp_swapZeroOneM hM j, equiv_comp_swapZeroOneM hM j]
        · rw [← equiv_map_pairM hM j, equiv_map_memM j]
          exact (memM_sdiffM hM).mpr ⟨hzux', hkmem⟩

/-- **Proof that $f = j \circ g$ is not an automorphism (`main.tex:151`)**:
Even restricted to $\mathcal{P}_M(V_\alpha)$, the composite $f = j \circ \mathrm{swapZeroOneM}\ hM$
fails to preserve $\in_M$, because $0_M \in_M 1_M$ whereas $f(0_M) = j(1_M) \notin_M j(0_M) =
f(1_M)$. -/
theorem not_automorphism_comp_swapZeroOneM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} (j : M ≃[Language.setTheory] M)
    (hLim : IsLimitStageM hM Vα) :
    ¬ (∀ x y : M, memM x (powersetM hM Vα) → memM y (powersetM hM Vα) →
      (memM x y ↔ memM ((j ∘ swapZeroOneM hM) x) ((j ∘ swapZeroOneM hM) y))) := by
  intro hfAut
  obtain ⟨h0V1, h1V1⟩ := empty_and_one_mem_powersetM_of_isLimitStageM hLim
  have h01 : memM (emptyM hM) (singletonM hM (emptyM hM)) := (memM_singletonM hM).mpr rfl
  have hf01 : memM ((j ∘ swapZeroOneM hM) (emptyM hM))
      ((j ∘ swapZeroOneM hM) (singletonM hM (emptyM hM))) :=
    (hfAut (emptyM hM) (singletonM hM (emptyM hM)) h0V1 h1V1).mp h01
  simp only [Function.comp, swapZeroOneM_empty, swapZeroOneM_one, equiv_map_memM] at hf01
  exact not_memM_emptyM hM (singletonM hM (emptyM hM)) hf01

end Papers.arxiv_2107_11888
