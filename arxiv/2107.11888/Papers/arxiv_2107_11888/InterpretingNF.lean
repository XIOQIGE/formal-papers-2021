module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuhair Al-Johar, "Towards an untyped proof
   of Con(NF)", arXiv:2107.11888, https://arxiv.org/abs/2107.11888. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11888.Defs

/-!
# The Ambient Theory and Interpreting $\mathsf{NF}$ (§§2–3 of `arXiv:2107.11888`)

This module formalizes Section 2 (*The ambient theory*, `main.tex:17–46`) and Section 3
(*Interpreting NF*, `main.tex:47–104`) of Zuhair Al-Johar, *Towards an untyped proof of Con(NF)*
(`arXiv:2107.11888`) over an arbitrary first-order Zermelo model `(M : Type u)` with
`[Language.setTheory.Structure M]` and `hM : IsZermeloModel M`:

1. **The Ambient Theory (§2, `main.tex:17–46`)**:
   - `IsLimitStageM`: stage $V_\alpha \in M$ containing $\emptyset_M$ and closed under unordered
     pairs $\{a, b\}_M$ (verified for every von Neumann limit stage `V_ α` in `ZFSet.{u}` via
     `isLimitStageM_vonNeumann`).
   - `InjectivityAxiomM`: $\forall x, y \in_M D, f(x) = f(y) \to x = y$ (`main.tex:28`).
   - External automorphism: canonical `j : M ≃[Language.setTheory] M` (`main.tex:34`).
   - `AmenabilityAxiomM` (`main.tex:37`) and `amenabilityAxiomM_of_equiv`, derived unconditionally
     from any `j : M ≃[Language.setTheory] M` without well-foundedness collapse.
   - `MovementAxiomM` (`main.tex:40`): $V_\alpha$ is a limit stage, $V_{j(\alpha)+1} =
     j(\mathcal{P}_M(V_\alpha)) \subset V_\alpha$, $f``V_\alpha = V_{j(\alpha)+1}$,
     image closure on subsets of $V_\alpha$, and pair-preimage closure on subsets of
     $(V_{j(\alpha)+1})^2$.

2. **Interpreting $\mathsf{NFU}$ and $\mathsf{NF}$ (§3, `main.tex:47–104`)**:
   - **Lemma (`main.tex:80–82`)** (`lemma_exists_setPreimage_of_movementAxiom`):
     $\forall x \subseteq V_{j(\alpha)+1} \, \exists y : y = \{z \in_M V_\alpha : f(z) \in_M x\}$.
   - **Proposition (`main.tex:84–86`)** (`proposition_finSF_memStar`, `nfuAxioms_memStar`):
     $(V_\alpha, \in^*) \models \mathsf{Fin.SF}$ and $(V_\alpha, V_{j(\alpha)+1}, \in^*) \models
     \mathsf{NFU}$, proved directly from `IsZermeloModel M` and `j : M ≃[Language.setTheory] M`
     with no extra binders.
   - **Full Stratified Comprehension for Boffa's Model** (`isNFUModel_boffaStage`):
     $(V_\alpha, \in^*)$ models full first-order `IsNFUModel` (Set-Extensionality plus Quine
     Stratified Comprehension for every stratified `Language.setTheory.BoundedFormula`), proved by
     the $j^{-k}$ type-level translation into pure `{∈}`-Separation in `M`.
   - **Interpretation of $\mathsf{NF}$ in $(V_\alpha, \in')$ (`main.tex:90–103`)**:
     `extensionalityAxiom_memPrime`, `isExtensional_subrel_memPrime`,
     `complementsAxiom_memPrime`, `pairingAxiom_memPrime`, `setUnionAxiom_memPrime`,
     `unorderedCompositionAxiom_memPrime`, `unorderedIntersectionAxiom_memPrime`,
     `finSF_memPrime`, and `nfAxioms_memPrime`.
-/

public section

universe u

namespace Papers.arxiv_2107_11888

open FirstOrder Language Order

/-! ### Section 2: The ambient theory (`main.tex:17–46`) -/

/-- A stage $V_\alpha$ in an `IsZermeloModel M` is a limit stage (for pairing and emptiness) if
$\emptyset_M \in_M V_\alpha$ and $V_\alpha$ is closed under unordered pairs $\{a, b\}_M$. -/
def IsLimitStageM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) : Prop :=
  memM (emptyM hM) Vα ∧ ∀ a b : M, memM a Vα → memM b Vα → memM (pairM hM a b) Vα

@[simp]
theorem isLimitStageM_iff {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} :
    IsLimitStageM hM Vα ↔
      memM (emptyM hM) Vα ∧ ∀ a b : M, memM a Vα → memM b Vα → memM (pairM hM a b) Vα := by rfl

/-- In `ZFSet.{u}`, every von Neumann stage `V_ α` at a limit ordinal `α` satisfies
`IsLimitStageM isZermeloModel_zfSet (V_ α)`. -/
theorem isLimitStageM_vonNeumann {α : Ordinal.{u}} (hα : IsSuccLimit α) :
    IsLimitStageM isZermeloModel_zfSet (ZFSet.vonNeumann α) := by
  have he : emptyM isZermeloModel_zfSet = (∅ : ZFSet.{u}) := by
    ext z
    have h := not_memM_emptyM isZermeloModel_zfSet z
    rw [memM_zfSet_iff] at h
    exact iff_of_false h (ZFSet.notMem_empty z)
  refine ⟨?_, ?_⟩
  · rw [he, memM_zfSet_iff, ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact hα.bot_lt
  · intro a b ha hb
    have hp : pairM isZermeloModel_zfSet a b = ({a, b} : ZFSet.{u}) := by
      ext z
      have h := memM_pairM isZermeloModel_zfSet (a := a) (b := b) (z := z)
      rw [memM_zfSet_iff] at h
      rw [h, ZFSet.mem_pair]
    rw [hp, memM_zfSet_iff, ZFSet.mem_vonNeumann]
    rw [memM_zfSet_iff, ZFSet.mem_vonNeumann] at ha hb
    have hsucc : Order.succ (max (ZFSet.rank a) (ZFSet.rank b)) < α := hα.succ_lt (max_lt ha hb)
    refine lt_of_le_of_lt ?_ hsucc
    rw [ZFSet.rank_le_iff]
    intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl | rfl
    · exact Order.lt_succ_of_le (le_max_left _ _)
    · exact Order.lt_succ_of_le (le_max_right _ _)

theorem singletonM_mem_of_isLimitStageM {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα a : M} (hLim : IsLimitStageM hM Vα) (ha : memM a Vα) :
    memM (singletonM hM a) Vα := by
  rw [singletonM_def]
  exact hLim.2 a a ha ha

theorem pairM_mem_powersetM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {D a b : M} (ha : memM a D) (hb : memM b D) :
    memM (pairM hM a b) (powersetM hM D) := by
  rw [memM_powersetM, subsetM_iff]
  intro z hz
  rcases (memM_pairM hM).mp hz with rfl | rfl <;> assumption

/-- **Injectivity** axiom (`main.tex:28, 115`) on a domain `D : M`:
$$\forall x, y \in_M D : f(x) = f(y) \to x = y.$$ -/
def InjectivityAxiomM {M : Type u} [Language.setTheory.Structure M] (f : M → M) (D : M) : Prop :=
  ∀ x y : M, memM x D → memM y D → f x = f y → x = y

@[simp]
theorem injectivityAxiomM_iff {M : Type u} [Language.setTheory.Structure M]
    {f : M → M} {D : M} :
    InjectivityAxiomM f D ↔ ∀ x y : M, memM x D → memM y D → f x = f y → x = y := by rfl

/-- **Amenability** axiom (`main.tex:37`) for $g : M \to M$:
$$\forall a \in M : \exists b \in M (b = \{g(x) : x \in_M a\}) \land
\exists d \in M (d = \{x \in M : g(x) \in_M a\}).$$ -/
def AmenabilityAxiomM {M : Type u} [Language.setTheory.Structure M] (g : M → M) : Prop :=
  (∀ a : M, ∃ b : M, ∀ y : M, memM y b ↔ ∃ x : M, memM x a ∧ g x = y) ∧
  (∀ a : M, ∃ d : M, ∀ x : M, memM x d ↔ memM (g x) a)

@[simp]
theorem amenabilityAxiomM_iff {M : Type u} [Language.setTheory.Structure M] {g : M → M} :
    AmenabilityAxiomM g ↔
      (∀ a : M, ∃ b : M, ∀ y : M, memM y b ↔ ∃ x : M, memM x a ∧ g x = y) ∧
      (∀ a : M, ∃ d : M, ∀ x : M, memM x d ↔ memM (g x) a) := by rfl

/-- Any `Language.setTheory` automorphism $j : M \simeq M$ satisfies `AmenabilityAxiomM j`,
witnessed unconditionally by $b = j(a)$ and $d = j^{-1}(a)$ (`main.tex:34–37`). -/
theorem amenabilityAxiomM_of_equiv {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) :
    AmenabilityAxiomM j := by
  refine ⟨fun a => ⟨j a, fun y => ?_⟩, fun a => ⟨j.symm a, fun x => ?_⟩⟩
  · rw [equiv_memM_apply_iff j]
    exact ⟨fun hy => ⟨j.symm y, hy, j.apply_symm_apply y⟩,
      fun ⟨x, hxa, hxy⟩ => hxy ▸ (by simpa using hxa)⟩
  · rw [← equiv_map_memM j, j.apply_symm_apply]

/-- **Movement** axiom (`main.tex:40`) at a limit stage $V_\alpha$ in an `IsZermeloModel M` with
external automorphism $j : M \simeq M$ and external map $f : M \to M$:
1. $V_\alpha$ is a limit stage (`IsLimitStageM hM Vα`).
2. $V_{j(\alpha)+1} = j(\mathcal{P}_M(V_\alpha)) \subset V_\alpha$ (strict inclusion).
3. $f``V_\alpha = V_{j(\alpha)+1}$.
4. $\forall x \subseteq_M V_\alpha \, \exists y \in M : y = f``x$.
5. $\forall x \subseteq_M (V_{j(\alpha)+1})^2 \, \exists y \in M :
   y = \{\{z, u\}_M : z, u \in_M V_\alpha \land \{f(z), f(u)\}_M \in_M x\}$. -/
def MovementAxiomM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) (f : M → M) : Prop :=
  let Vjα1 := j (powersetM hM Vα)
  IsLimitStageM hM Vα ∧
  (subsetM Vjα1 Vα ∧ Vjα1 ≠ Vα) ∧
  (∀ y : M, memM y Vjα1 ↔ ∃ x : M, memM x Vα ∧ f x = y) ∧
  (∀ x : M, subsetM x Vα → ∃ y : M, ∀ w : M, memM w y ↔ ∃ z : M, memM z x ∧ f z = w) ∧
  (∀ x : M, subsetM x (unorderedPairsM hM Vjα1) →
    ∃ y : M, ∀ p : M, memM p y ↔
      ∃ z u : M, memM z Vα ∧ memM u Vα ∧ p = pairM hM z u ∧
        memM (pairM hM (f z) (f u)) x)

theorem movementAxiomM_def {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) (f : M → M) :
    MovementAxiomM hM Vα j f =
      (let Vjα1 := j (powersetM hM Vα)
      IsLimitStageM hM Vα ∧
      (subsetM Vjα1 Vα ∧ Vjα1 ≠ Vα) ∧
      (∀ y : M, memM y Vjα1 ↔ ∃ x : M, memM x Vα ∧ f x = y) ∧
      (∀ x : M, subsetM x Vα → ∃ y : M, ∀ w : M, memM w y ↔ ∃ z : M, memM z x ∧ f z = w) ∧
      (∀ x : M, subsetM x (unorderedPairsM hM Vjα1) →
        ∃ y : M, ∀ p : M, memM p y ↔
          ∃ z u : M, memM z Vα ∧ memM u Vα ∧ p = pairM hM z u ∧
            memM (pairM hM (f z) (f u)) x)) := by rfl

/-! ### Section 3: Lemma (`main.tex:80–82`) -/

/-- **Lemma (`main.tex:80–82`)**:
$$\forall x \subseteq_M V_{j(\alpha)+1} \, \exists y \in M :
  y = \{z \in_M V_\alpha : f(z) \in_M x\}.$$
Proof (`main.tex:82`): form $\mathcal{P}_1(x) = \mathrm{singletonsM}\ hM\ x \subseteq_M
(V_{j(\alpha)+1})^2$, apply **Movement** to obtain $S = \{\{z\}_M : \{f(z)\}_M \in_M
\mathcal{P}_1(x)\}$, and take $y = \bigcup_M S$. -/
theorem lemma_exists_setPreimage_of_movementAxiom {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hfInj : InjectivityAxiomM f Vα)
    (hMove : MovementAxiomM hM Vα j f)
    {x : M} (hxSub : subsetM x (j (powersetM hM Vα))) :
    ∃ y : M, ∀ z : M, memM z y ↔ memM z Vα ∧ memM (f z) x := by
  have hP1Sub : subsetM (singletonsM hM x) (unorderedPairsM hM (j (powersetM hM Vα))) :=
    singletonsM_subset_unorderedPairsM hM hxSub
  obtain ⟨S, hS⟩ := hMove.2.2.2.2 (singletonsM hM x) hP1Sub
  refine ⟨sUnionM hM S, fun z => ?_⟩
  rw [memM_sUnionM]
  constructor
  · rintro ⟨p, hzp, hpS⟩
    obtain ⟨a, b, haV, hbV, rfl, hfab⟩ := (hS p).mp hpS
    obtain ⟨w, hwx, hfw⟩ := (memM_singletonsM hM).mp hfab
    obtain ⟨hfa, hfb⟩ := (pairM_eq_singletonM_iff hM).mp hfw
    have hab : a = b := hfInj a b haV hbV (hfa.trans hfb.symm)
    subst hab
    have hza : z = a := by simpa using (memM_pairM hM).mp hzp
    subst hza
    exact ⟨haV, hfa ▸ hwx⟩
  · rintro ⟨hzV, hfz⟩
    refine ⟨singletonM hM z, (memM_singletonM hM).mpr rfl, (hS (singletonM hM z)).mpr ?_⟩
    exact ⟨z, z, hzV, hzV, singletonM_def hM z,
      (memM_singletonsM hM).mpr ⟨f z, hfz, (singletonM_def hM (f z)).symm⟩⟩

/-! ### Section 3: Proposition (`main.tex:84–86`) — $(V_\alpha, \in^*) \models \mathsf{NFU}$ -/

/-- The $\in^*$-extension of $x$ in $(V_\alpha, \in^*)$ for a rank-shifting automorphism $j$:
equals $j^{-1}(x) \in_M \mathcal{P}_M(V_\alpha)$ when $x \in_M j(\mathcal{P}_M(V_\alpha))$, and
$\emptyset_M$ otherwise (`main.tex:50`). -/
noncomputable def extStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) (x : M) : M := by
  classical
  exact if memM x (j (powersetM hM Vα)) then j.symm x else emptyM hM

theorem extStarM_mem_powersetM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) (x : M) :
    memM (extStarM hM Vα j x) (powersetM hM Vα) := by
  classical
  unfold extStarM
  split_ifs with hx
  · exact (equiv_memM_apply_iff j x (powersetM hM Vα)).mp hx
  · rw [memM_powersetM, subsetM_iff]
    intro z hz
    exact False.elim (not_memM_emptyM hM z hz)

theorem memM_extStarM_iff_memStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) {y x : M} :
    memM y (extStarM hM Vα j x) ↔ memStarM j (powersetM hM Vα) y x := by
  classical
  unfold extStarM
  split_ifs with hx
  · have hax : memM (j.symm x) (powersetM hM Vα) :=
      (equiv_memM_apply_iff j x (powersetM hM Vα)).mp hx
    have hstar := memStarM_apply (fun _ _ _ _ h => j.injective h) hax (y := y)
    rw [j.apply_symm_apply] at hstar
    exact hstar.symm
  · rw [memStarM_iff]
    constructor
    · intro h
      exact False.elim (not_memM_emptyM hM y h)
    · rintro ⟨a, ha, rfl, _⟩
      exact False.elim (hx ((equiv_map_memM j _ _).mpr ha))

/-- The $\in^*$-unordered pair constructor $\{a, b\}_{\in^*} = j(\{a, b\}_M)$ (`main.tex:50, 60`).
-/
noncomputable def pairStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (g : M → M) (a b : M) : M :=
  g (pairM hM a b)

theorem pairStarM_def {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (g : M → M) (a b : M) :
    pairStarM hM g a b = g (pairM hM a b) := by rfl

theorem isRelPair_memStarM_of_equiv {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) {a b : M} (ha : memM a Vα) (hb : memM b Vα) :
    IsRelPair {w | memM w Vα} (memStarM j (powersetM hM Vα)) (pairStarM hM j a b) a b := by
  have hp : memM (pairM hM a b) (powersetM hM Vα) := pairM_mem_powersetM hM ha hb
  rw [isRelPair_iff]
  refine ⟨(subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr hp), fun z _ => ?_⟩
  rw [pairStarM_def, memStarM_apply (fun _ _ _ _ h => j.injective h) hp, memM_pairM]

/-- Set-Extensionality of $(V_\alpha, V_{j(\alpha)+1}, \in^*)$ (`main.tex:50, 84–86`). -/
theorem nfuSetExtensionalityAxiom_memStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M} :
    NFUSetExtensionalityAxiom {w | memM w Vα} {w | memM w (j (powersetM hM Vα))}
      (memStarM j (powersetM hM Vα)) := by
  rw [nfuSetExtensionalityAxiom_iff]
  intro x hx y hy hxy
  have hx' : memM (j.symm x) (powersetM hM Vα) := (equiv_memM_apply_iff j x _).mp hx
  have hy' : memM (j.symm y) (powersetM hM Vα) := (equiv_memM_apply_iff j y _).mp hy
  have hSubX : subsetM (j.symm x) Vα := (memM_powersetM hM).mp hx'
  have hSubY : subsetM (j.symm y) Vα := (memM_powersetM hM).mp hy'
  apply j.symm.injective
  apply extM hM
  intro z
  have hsx : memStarM j (powersetM hM Vα) z x ↔ memM z (j.symm x) := by
    have h := memStarM_apply (fun _ _ _ _ h => j.injective h) hx' (y := z)
    rwa [j.apply_symm_apply] at h
  have hsy : memStarM j (powersetM hM Vα) z y ↔ memM z (j.symm y) := by
    have h := memStarM_apply (fun _ _ _ _ h => j.injective h) hy' (y := z)
    rwa [j.apply_symm_apply] at h
  exact ⟨fun hz => hsy.mp ((hxy z ((subsetM_iff.mp hSubX) z hz)).mp (hsx.mpr hz)),
    fun hz => hsx.mp ((hxy z ((subsetM_iff.mp hSubY) z hz)).mpr (hsy.mpr hz))⟩

/-- **Complements** in $(V_\alpha, \in^*)$ (`main.tex:58, 84`). -/
theorem complementsAxiom_memStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    ComplementsAxiom {w | memM w Vα} (memStarM j (powersetM hM Vα)) := by
  rw [complementsAxiom_iff]
  intro x _
  let c := sdiffM hM Vα (extStarM hM Vα j x)
  have hc : memM c (powersetM hM Vα) :=
    (memM_powersetM hM).mpr (subsetM_iff.mpr fun z hz => ((memM_sdiffM hM).mp hz).1)
  refine ⟨j c, (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr hc), fun z hz => ?_⟩
  rw [memStarM_apply (fun _ _ _ _ h => j.injective h) hc, memM_sdiffM,
    memM_extStarM_iff_memStarM hM Vα j, and_iff_right (show memM z Vα from hz)]

/-- **Pairing** in $(V_\alpha, \in^*)$ (`main.tex:60, 84`). -/
theorem pairingAxiom_memStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    PairingAxiom {w | memM w Vα} (memStarM j (powersetM hM Vα)) := by
  rw [pairingAxiom_iff]
  intro a ha b hb
  obtain ⟨hpV, hp⟩ := isRelPair_iff.mp (isRelPair_memStarM_of_equiv hM hjSub ha hb)
  exact ⟨pairStarM hM j a b, hpV, hp⟩

/-- **Set Union** in $(V_\alpha, \in^*)$ (`main.tex:62, 84`). -/
theorem setUnionAxiom_memStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    SetUnionAxiom {w | memM w Vα} (memStarM j (powersetM hM Vα)) := by
  rw [setUnionAxiom_iff]
  intro x _
  let Vα1 := powersetM hM Vα
  let d := interM hM Vα1 (j.symm (extStarM hM Vα j x))
  have hUd : memM (sUnionM hM d) Vα1 := by
    rw [memM_powersetM, subsetM_iff]
    intro z hz
    obtain ⟨w, hzw, hwd⟩ := (memM_sUnionM hM).mp hz
    exact (subsetM_iff.mp ((memM_powersetM hM).mp ((memM_interM hM).mp hwd).1)) z hzw
  refine ⟨j (sUnionM hM d), (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr hUd),
    fun z _ => ?_⟩
  rw [memStarM_apply (fun _ _ _ _ h => j.injective h) hUd, memM_sUnionM]
  constructor
  · rintro ⟨a, hza, had⟩
    obtain ⟨haV1, hja⟩ := (memM_interM hM).mp had
    have hjax : memM (j a) (extStarM hM Vα j x) := by
      have := (equiv_map_memM j a (j.symm (extStarM hM Vα j x))).mpr hja
      rwa [j.apply_symm_apply] at this
    exact ⟨j a, (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr haV1),
      (memStarM_apply (fun _ _ _ _ h => j.injective h) haV1).mpr hza,
      (memM_extStarM_iff_memStarM hM Vα j).mp hjax⟩
  · rintro ⟨w, _, hzw, hwx⟩
    obtain ⟨a, haV1, rfl, hza⟩ := (memStarM_iff).mp hzw
    refine ⟨a, hza, (memM_interM hM).mpr ⟨haV1, ?_⟩⟩
    rw [← equiv_map_memM j, j.apply_symm_apply]
    exact (memM_extStarM_iff_memStarM hM Vα j).mpr hwx

/-- **Unordered Composition** in $(V_\alpha, \in^*)$ (`main.tex:64, 69, 84`). -/
theorem unorderedCompositionAxiom_memStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    UnorderedCompositionAxiom {w | memM w Vα} (memStarM j (powersetM hM Vα)) (pairStarM hM j) := by
  rw [unorderedCompositionAxiom_iff]
  intro R _ S _
  let Vα1 := powersetM hM Vα
  let c := interM hM Vα1 (j.symm (extStarM hM Vα j R))
  let d := interM hM Vα1 (j.symm (extStarM hM Vα j S))
  let C := interM hM (unorderedCompM hM c d) (unorderedPairsM hM Vα)
  have hCSub : subsetM C Vα1 := by
    rw [subsetM_iff]
    intro p hp
    obtain ⟨a, b, haV, hbV, rfl⟩ := (memM_unorderedPairsM hM).mp ((memM_interM hM).mp hp).2
    exact pairM_mem_powersetM hM haV hbV
  have hjCV1 : memM (j C) Vα1 := by
    rw [memM_powersetM, subsetM_iff]
    intro w hw
    have hwC : memM (j.symm w) C := (equiv_memM_apply_iff j w C).mp hw
    have hwV1 : memM (j.symm w) Vα1 := (subsetM_iff.mp hCSub) _ hwC
    exact (subsetM_iff.mp hjSub) w ((equiv_memM_apply_iff j w Vα1).mpr hwV1)
  refine ⟨j (j C), (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr hjCV1), fun p _ => ?_⟩
  rw [memStarM_apply (fun _ _ _ _ h => j.injective h) hjCV1, equiv_memM_apply_iff j p C]
  constructor
  · intro hpC
    obtain ⟨hpComp, hpU⟩ := (memM_interM hM).mp hpC
    obtain ⟨x, z, hpEq, y, hxyc, hyzd⟩ := (memM_unorderedCompM hM).mp hpComp
    obtain ⟨u, v, huV, hvV, huv⟩ := (memM_unorderedPairsM hM).mp hpU
    have hxV : memM x Vα := by
      have : memM x (pairM hM u v) := by
        rw [← huv, hpEq]; exact (memM_pairM hM).mpr (Or.inl rfl)
      rcases (memM_pairM hM).mp this with rfl | rfl <;> assumption
    have hzV : memM z Vα := by
      have : memM z (pairM hM u v) := by
        rw [← huv, hpEq]; exact (memM_pairM hM).mpr (Or.inr rfl)
      rcases (memM_pairM hM).mp this with rfl | rfl <;> assumption
    have hxyV1 := ((memM_interM hM).mp hxyc).1
    have hyV : memM y Vα :=
      (subsetM_iff.mp ((memM_powersetM hM).mp hxyV1)) y ((memM_pairM hM).mpr (Or.inr rfl))
    have hpStar : p = pairStarM hM j x z := by
      rw [pairStarM_def, ← hpEq, j.apply_symm_apply]
    have hxyR : memStarM j Vα1 (pairStarM hM j x y) R := by
      rw [← memM_extStarM_iff_memStarM hM Vα j, pairStarM_def]
      have := (equiv_map_memM j _ _).mpr ((memM_interM hM).mp hxyc).2
      rwa [j.apply_symm_apply] at this
    have hyzS : memStarM j Vα1 (pairStarM hM j y z) S := by
      rw [← memM_extStarM_iff_memStarM hM Vα j, pairStarM_def]
      have := (equiv_map_memM j _ _).mpr ((memM_interM hM).mp hyzd).2
      rwa [j.apply_symm_apply] at this
    exact ⟨x, hxV, z, hzV, hpStar, y, hyV, hxyR, hyzS⟩
  · rintro ⟨x, hxV, z, hzV, rfl, y, hyV, hxyR, hyzS⟩
    rw [pairStarM_def, j.symm_apply_apply, memM_interM]
    refine ⟨(memM_unorderedCompM hM).mpr ⟨x, z, rfl, y, ?_, ?_⟩,
      (memM_unorderedPairsM hM).mpr ⟨x, z, hxV, hzV, rfl⟩⟩
    · refine (memM_interM hM).mpr ⟨pairM_mem_powersetM hM hxV hyV, ?_⟩
      rw [← equiv_map_memM j, j.apply_symm_apply]
      exact (memM_extStarM_iff_memStarM hM Vα j).mpr hxyR
    · refine (memM_interM hM).mpr ⟨pairM_mem_powersetM hM hyV hzV, ?_⟩
      rw [← equiv_map_memM j, j.apply_symm_apply]
      exact (memM_extStarM_iff_memStarM hM Vα j).mpr hyzS

/-- **Unordered Intersection Relation Set** in $(V_\alpha, \in^*)$ (`main.tex:66, 71, 84`),
proved directly from `IsZermeloModel M` and `j : M ≃[Language.setTheory] M` with zero extra
binders: since $j$ is an $\in$-automorphism, $j(\Pi(V_{\alpha+1})) = \Pi(V_{j(\alpha)+1})
\subseteq_M V_{\alpha+1}$, so $j(j(\Pi(V_{\alpha+1}))) \in_M V_\alpha$ is the $\in^*$-unordered
intersection relation set. -/
theorem unorderedIntersectionAxiom_memStarM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    UnorderedIntersectionAxiom {w | memM w Vα}
      (memStarM j (powersetM hM Vα)) (pairStarM hM j) := by
  rw [unorderedIntersectionAxiom_iff]
  let Vα1 := powersetM hM Vα
  let k := j (intersectingSubsetsM hM Vα1)
  have hkSubV1 : subsetM k Vα1 := by
    rw [subsetM_iff]
    intro p hp
    dsimp only [k] at hp
    rw [equiv_map_intersectingSubsetsM hM j] at hp
    obtain ⟨x, y, hx, hy, rfl, _⟩ := (memM_intersectingSubsetsM hM).mp hp
    exact pairM_mem_powersetM hM ((subsetM_iff.mp hjSub) x hx) ((subsetM_iff.mp hjSub) y hy)
  have hjkV1 : memM (j k) Vα1 := by
    rw [memM_powersetM, subsetM_iff]
    intro w hw
    exact (subsetM_iff.mp hjSub) w ((equiv_memM_apply_iff j w Vα1).mpr
      ((subsetM_iff.mp hkSubV1) _ ((equiv_memM_apply_iff j w k).mp hw)))
  refine ⟨j (j k), (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr hjkV1), fun p _ => ?_⟩
  rw [memStarM_apply (fun _ _ _ _ h => j.injective h) hjkV1, equiv_memM_apply_iff j p k]
  change memM (j.symm p) (j (intersectingSubsetsM hM Vα1)) ↔ _
  rw [equiv_map_intersectingSubsetsM hM j, memM_intersectingSubsetsM]
  constructor
  · rintro ⟨x, y, hx, hy, hpEq, z, hzx, hzy⟩
    have hx' : memM (j.symm x) Vα1 := (equiv_memM_apply_iff j x Vα1).mp hx
    have hy' : memM (j.symm y) Vα1 := (equiv_memM_apply_iff j y Vα1).mp hy
    have hzx' : memM (j.symm z) (j.symm x) := by
      rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]; exact hzx
    have hzy' : memM (j.symm z) (j.symm y) := by
      rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]; exact hzy
    have hzV : memM (j.symm z) Vα := (subsetM_iff.mp ((memM_powersetM hM).mp hx')) _ hzx'
    have h1 : memStarM j Vα1 (j.symm z) x := by
      have h := memStarM_apply (fun _ _ _ _ h => j.injective h) hx' (y := j.symm z)
      rw [j.apply_symm_apply] at h; exact h.mpr hzx'
    have h2 : memStarM j Vα1 (j.symm z) y := by
      have h := memStarM_apply (fun _ _ _ _ h => j.injective h) hy' (y := j.symm z)
      rw [j.apply_symm_apply] at h; exact h.mpr hzy'
    have hpStar : p = pairStarM hM j x y := by
      rw [pairStarM_def, ← hpEq, j.apply_symm_apply]
    exact ⟨x, (subsetM_iff.mp hjSub) x hx, y, (subsetM_iff.mp hjSub) y hy, hpStar,
      j.symm z, hzV, h1, h2⟩
  · rintro ⟨x, _, y, _, rfl, z, _, hzx, hzy⟩
    obtain ⟨a, haV1, rfl, hza⟩ := (memStarM_iff).mp hzx
    obtain ⟨b, hbV1, rfl, hzb⟩ := (memStarM_iff).mp hzy
    rw [pairStarM_def, j.symm_apply_apply]
    exact ⟨j a, j b, (equiv_map_memM j _ _).mpr haV1, (equiv_map_memM j _ _).mpr hbV1, rfl,
      j z, (equiv_map_memM j _ _).mpr hza, (equiv_map_memM j _ _).mpr hzb⟩

/-- **Proposition (`main.tex:84–86`)**: For any `IsZermeloModel M` and rank-shifting automorphism
$j : M \simeq M$ with $j(\mathcal{P}_M(V_\alpha)) \subseteq_M V_\alpha$, $(V_\alpha, \in^*)
\models \mathsf{Fin.SF}$. -/
theorem proposition_finSF_memStar {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    FinSF {w | memM w Vα} (memStarM j (powersetM hM Vα)) (pairStarM hM j) :=
  finSF_iff.mpr
    ⟨fun _ ha _ hb => isRelPair_memStarM_of_equiv hM hjSub ha hb,
      complementsAxiom_memStarM hM hjSub,
      pairingAxiom_memStarM hM hjSub,
      setUnionAxiom_memStarM hM hjSub,
      unorderedCompositionAxiom_memStarM hM hjSub,
      unorderedIntersectionAxiom_memStarM hM hjSub⟩

/-- $(V_\alpha, V_{j(\alpha)+1}, \in^*)$ models $\mathsf{NFU}$ (`main.tex:50, 84–86`). -/
theorem nfuAxioms_memStar {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    NFUAxioms {w | memM w Vα} {w | memM w (j (powersetM hM Vα))}
      (memStarM j (powersetM hM Vα)) (pairStarM hM j) :=
  nfuAxioms_iff.mpr
    ⟨fun w hw => (subsetM_iff.mp hjSub) w hw, nfuSetExtensionalityAxiom_memStarM hM,
      proposition_finSF_memStar hM hjSub⟩

/-! ### Full Quine Stratified Comprehension (`IsNFUModel`) for Boffa's model $(V_\alpha, \in^*)$ -/

/-- The `Language.setTheory.Structure` on the subtype `BoffaCarrier Vα := {x : M // memM x Vα}`
whose membership relation is Boffa's $\in^*$ (`memStarM j (powersetM hM Vα)`). -/
@[instance_reducible]
def boffaStructure {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) :
    Language.setTheory.Structure {x : M // memM x Vα} where
  funMap f := isEmptyElim f
  RelMap
    | .mem, xs => memStarM j (powersetM hM Vα) (xs 0).1 (xs 1).1

private lemma boffaStructure_memM_iff {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M)
    (x y : {w : M // memM w Vα}) :
    @memM _ (boffaStructure hM Vα j) x y ↔ memStarM j (powersetM hM Vα) x.1 y.1 := by
  rw [@memM_def _ (boffaStructure hM Vα j)]
  rfl

private lemma equiv_iterate_symm_memM {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (k : ℕ) (x y : M) :
    memM ((j.symm^[k]) x) ((j.symm^[k]) y) ↔ memM x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have h1 : memM (j.symm ((j.symm^[k]) x)) (j.symm ((j.symm^[k]) y)) ↔
        memM ((j.symm^[k]) x) ((j.symm^[k]) y) := by
      rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]
    exact h1.trans (ih x y)

private lemma equiv_iterate_symm_inj {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (k : ℕ) :
    Function.Injective (j.symm^[k]) :=
  j.symm.injective.iterate k

private lemma equiv_iterate_apply_symm {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (k : ℕ) (x : M) :
    (j^[k]) ((j.symm^[k]) x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', j.apply_symm_apply, ih]

private lemma equiv_iterate_symm_apply {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (k : ℕ) (x : M) :
    (j.symm^[k]) ((j^[k]) x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', j.symm_apply_apply, ih]

/-- Term translation for the $j^{-k}$ type-level shift from Boffa's $(V_\alpha, \in^*)$ to `M`. -/
private def translateBoffaTerm {M : Type u} [Language.setTheory.Structure M]
    {Vα : M} (j : M ≃[Language.setTheory] M) {n : ℕ}
    (fv : {x : M // memM x Vα} → ℕ) :
    Language.setTheory.Term ({x : M // memM x Vα} ⊕ Fin n) →
      Language.setTheory.Term (M ⊕ Fin n)
  | .var (.inl a) => Term.var (Sum.inl ((j.symm^[fv a]) a.1))
  | .var (.inr i) => Term.var (Sum.inr i)
  | .func f _ => isEmptyElim f

private lemma realize_translateBoffaTerm {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} (j : M ≃[Language.setTheory] M) {n : ℕ}
    (fv : {x : M // memM x Vα} → ℕ) (bv : Fin n → ℕ)
    (xs : Fin n → {x : M // memM x Vα})
    (t : Language.setTheory.Term ({x : M // memM x Vα} ⊕ Fin n)) :
    (translateBoffaTerm j fv t).realize (Sum.elim id (fun i => (j.symm^[bv i]) (xs i).1)) =
      (j.symm^[termLevel fv bv t]) ((@Term.realize _ _ (boffaStructure hM Vα j) _
        (Sum.elim id xs) t).1) := by
  cases t with
  | var x =>
    cases x with
    | inl a => simp [translateBoffaTerm]
    | inr i => simp [translateBoffaTerm]
  | func f _ => exact isEmptyElim f

/-- Formula translation taking any stratified formula $\varphi$ over Boffa's $(V_\alpha, \in^*)$
to a pure $\{\in\}$-formula over `M` via the $j^{-k}$ level shift. -/
private noncomputable def translateBoffaFormula {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) :
    ∀ {n : ℕ} (φ : Language.setTheory.BoundedFormula {x : M // memM x Vα} n)
      (fv : {x : M // memM x Vα} → ℕ) (bv : Fin n → ℕ),
      IsStratified φ fv bv → Language.setTheory.BoundedFormula M n
  | _, .falsum, _, _, _ => ⊥
  | _, .equal t₁ t₂, fv, _, _ =>
      (translateBoffaTerm j fv t₁).bdEqual (translateBoffaTerm j fv t₂)
  | _, .rel Language.setTheoryRel.mem ts, fv, bv, _ =>
      let k := termLevel fv bv (ts 0)
      (memBF (translateBoffaTerm j fv (ts 1))
          (Term.var (Sum.inl ((j.symm^[k]) (powersetM hM Vα))))) ⊓
        (memBF (translateBoffaTerm j fv (ts 0)) (translateBoffaTerm j fv (ts 1)))
  | _, .imp φ ψ, fv, bv, h =>
      let h' := isStratified_imp.mp h
      (translateBoffaFormula hM Vα j φ fv bv h'.1).imp
        (translateBoffaFormula hM Vα j ψ fv bv h'.2)
  | n, .all φ, fv, bv, h => by
      classical
      have h' : ∃ k : ℕ, IsStratified φ fv (Fin.snoc bv k) := isStratified_all.mp h
      let k := Classical.choose h'
      have hk : IsStratified φ fv (Fin.snoc bv k) := Classical.choose_spec h'
      exact BoundedFormula.all
        ((memBF (Term.var (Sum.inr (Fin.last n)))
            (Term.var (Sum.inl ((j.symm^[k]) Vα)))).imp
          (translateBoffaFormula hM Vα j φ fv (Fin.snoc bv k) hk))

private lemma realize_translateBoffaFormula {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) :
    ∀ {n : ℕ} (φ : Language.setTheory.BoundedFormula {x : M // memM x Vα} n)
      (fv : {x : M // memM x Vα} → ℕ) (bv : Fin n → ℕ) (h : IsStratified φ fv bv)
      (xs : Fin n → {x : M // memM x Vα}),
      (translateBoffaFormula hM Vα j φ fv bv h).Realize id (fun i => (j.symm^[bv i]) (xs i).1) ↔
        @BoundedFormula.Realize _ _ (boffaStructure hM Vα j) _ _ φ id xs
  | _, .falsum, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, fv, bv, h, xs => by
      simp only [translateBoffaFormula, BoundedFormula.realize_bdEqual]
      change (translateBoffaTerm j fv t₁).realize
            (Sum.elim id (fun i => (j.symm^[bv i]) (xs i).1)) =
          (translateBoffaTerm j fv t₂).realize
            (Sum.elim id (fun i => (j.symm^[bv i]) (xs i).1)) ↔
        @Term.realize _ _ (boffaStructure hM Vα j) _ (Sum.elim id xs) t₁ =
          @Term.realize _ _ (boffaStructure hM Vα j) _ (Sum.elim id xs) t₂
      rw [realize_translateBoffaTerm hM j fv bv xs t₁,
        realize_translateBoffaTerm hM j fv bv xs t₂]
      have hlvl : termLevel fv bv t₁ = termLevel fv bv t₂ := isStratified_equal.mp h
      rw [hlvl, (equiv_iterate_symm_inj j (termLevel fv bv t₂)).eq_iff, Subtype.ext_iff]
  | _, .rel Language.setTheoryRel.mem ts, fv, bv, h, xs => by
      simp only [translateBoffaFormula, BoundedFormula.realize_inf, realize_memBF, Term.realize_var,
        Sum.elim_inl, id_eq]
      rw [realize_translateBoffaTerm hM j fv bv xs (ts 0),
        realize_translateBoffaTerm hM j fv bv xs (ts 1)]
      have hlvl : termLevel fv bv (ts 1) = termLevel fv bv (ts 0) + 1 := isStratified_rel_mem.mp h
      set k := termLevel fv bv (ts 0)
      set y := @Term.realize _ _ (boffaStructure hM Vα j) _ (Sum.elim id xs) (ts 0)
      set x := @Term.realize _ _ (boffaStructure hM Vα j) _ (Sum.elim id xs) (ts 1)
      rw [hlvl]
      change (memM ((j.symm^[k + 1]) x.1) ((j.symm^[k]) (powersetM hM Vα)) ∧
          memM ((j.symm^[k]) y.1) ((j.symm^[k + 1]) x.1)) ↔
        memStarM j (powersetM hM Vα) y.1 x.1
      rw [Function.iterate_succ_apply, equiv_iterate_symm_memM j k (j.symm x.1) (powersetM hM Vα),
        equiv_iterate_symm_memM j k y.1 (j.symm x.1), memStarM_iff]
      constructor
      · rintro ⟨hx, hyx⟩
        exact ⟨j.symm x.1, hx, j.apply_symm_apply x.1, hyx⟩
      · rintro ⟨a, ha, hja, hya⟩
        have haEq : a = j.symm x.1 := by rw [← hja, j.symm_apply_apply]
        exact ⟨haEq ▸ ha, haEq ▸ hya⟩
  | _, .imp φ ψ, fv, bv, h, xs => by
      simp only [translateBoffaFormula, BoundedFormula.realize_imp]
      have h' := isStratified_imp.mp h
      exact imp_congr (realize_translateBoffaFormula hM Vα j φ fv bv h'.1 xs)
        (realize_translateBoffaFormula hM Vα j ψ fv bv h'.2 xs)
  | n, .all φ, fv, bv, h, xs => by
      classical
      have h' : ∃ k : ℕ, IsStratified φ fv (Fin.snoc bv k) := isStratified_all.mp h
      let k := Classical.choose h'
      have hk : IsStratified φ fv (Fin.snoc bv k) := Classical.choose_spec h'
      rw [translateBoffaFormula, BoundedFormula.realize_all,
        @BoundedFormula.realize_all _ _ (boffaStructure hM Vα j)]
      simp only [BoundedFormula.realize_imp, realize_memBF, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, id_eq]
      constructor
      · intro hall a
        have haShift : memM ((j.symm^[k]) a.1) ((j.symm^[k]) Vα) :=
          (equiv_iterate_symm_memM j k a.1 Vα).mpr a.2
        have hsnoc : Fin.snoc (fun i => (j.symm^[bv i]) (xs i).1) ((j.symm^[k]) a.1) =
            fun i => (j.symm^[Fin.snoc (α := fun _ => ℕ) bv k i])
              (Fin.snoc (α := fun _ => {x : M // memM x Vα}) xs a i).1 := by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp
          · simp
        have hreal := hall ((j.symm^[k]) a.1) haShift
        rw [hsnoc] at hreal
        exact (realize_translateBoffaFormula hM Vα j φ fv (Fin.snoc bv k) hk (Fin.snoc xs a)).mp
          hreal
      · intro hall b hb
        have hbV : memM ((j^[k]) b) Vα := by
          rw [← equiv_iterate_symm_memM j k, equiv_iterate_symm_apply]
          exact hb
        let a : {x : M // memM x Vα} := ⟨(j^[k]) b, hbV⟩
        have hsnoc : Fin.snoc (fun i => (j.symm^[bv i]) (xs i).1) b =
            fun i => (j.symm^[Fin.snoc (α := fun _ => ℕ) bv k i])
              (Fin.snoc (α := fun _ => {x : M // memM x Vα}) xs a i).1 := by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp [a, equiv_iterate_symm_apply]
          · simp
        rw [hsnoc]
        exact (realize_translateBoffaFormula hM Vα j φ fv (Fin.snoc bv k) hk (Fin.snoc xs a)).mpr
          (hall a)

/-- **Boffa's Model Satisfies Full First-Order $\mathsf{NFU}$ (`IsNFUModel`)**:
For any `IsZermeloModel M` and rank-shifting automorphism $j : M \simeq M$ with
$j(\mathcal{P}_M(V_\alpha)) \subseteq_M V_\alpha$, the subtype `{x : M // memM x Vα}` with
`boffaStructure hM Vα j` satisfies `IsNFUModel` (Set-Extensionality plus Quine Stratified
Comprehension for all stratified formulas) with designated empty set $j(\emptyset_M)$. -/
theorem isNFUModel_boffaStage {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {Vα : M} {j : M ≃[Language.setTheory] M}
    (hjSub : subsetM (j (powersetM hM Vα)) Vα) :
    have hEmptyV : memM (j (emptyM hM)) Vα :=
      (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr
        ((memM_powersetM hM).mpr
          (subsetM_iff.mpr fun z hz => False.elim (not_memM_emptyM hM z hz))))
    @IsNFUModel {x : M // memM x Vα} (boffaStructure hM Vα j) ⟨j (emptyM hM), hEmptyV⟩ := by
  have hEmptyV1 : memM (emptyM hM) (powersetM hM Vα) :=
    (memM_powersetM hM).mpr (subsetM_iff.mpr fun z hz => False.elim (not_memM_emptyM hM z hz))
  have hEmptyV : memM (j (emptyM hM)) Vα :=
    (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr hEmptyV1)
  have hIsSetIff : ∀ a : {x : M // memM x Vα},
      @IsNFUSet _ (boffaStructure hM Vα j) ⟨j (emptyM hM), hEmptyV⟩ a ↔
        memM a.1 (j (powersetM hM Vα)) := by
    intro a
    rw [@isNFUSet_iff _ (boffaStructure hM Vα j)]
    constructor
    · rintro (h | ⟨z, hz⟩)
      · have ha : a.1 = j (emptyM hM) := congrArg Subtype.val h
        rw [ha]
        exact (equiv_map_memM j _ _).mpr hEmptyV1
      · rw [boffaStructure_memM_iff] at hz
        obtain ⟨s, hs, hsa, _⟩ := (memStarM_iff).mp hz
        rw [← hsa]
        exact (equiv_map_memM j _ _).mpr hs
    · intro ha
      have ha' : memM (j.symm a.1) (powersetM hM Vα) := (equiv_memM_apply_iff j a.1 _).mp ha
      by_cases hemp : j.symm a.1 = emptyM hM
      · left
        apply Subtype.ext
        change a.1 = j (emptyM hM)
        rw [← hemp, j.apply_symm_apply]
      · right
        have hex : ∃ z : M, memM z (j.symm a.1) := by
          by_contra hno
          push Not at hno
          apply hemp
          apply extM hM
          intro z
          exact ⟨fun h => False.elim (hno z h), fun h => False.elim (not_memM_emptyM hM z h)⟩
        obtain ⟨z, hz⟩ := hex
        have hzV : memM z Vα := (subsetM_iff.mp ((memM_powersetM hM).mp ha')) z hz
        refine ⟨⟨z, hzV⟩, (boffaStructure_memM_iff hM Vα j ⟨z, hzV⟩ a).mpr ?_⟩
        exact (memStarM_iff).mpr ⟨j.symm a.1, ha', j.apply_symm_apply a.1, hz⟩
  rw [@isNFUModel_def _ (boffaStructure hM Vα j)]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [boffaStructure_memM_iff] at hz
    rw [memStarM_apply (fun _ _ _ _ h => j.injective h) hEmptyV1] at hz
    exact not_memM_emptyM hM z.1 hz
  · intro a b ha hb hab
    apply Subtype.ext
    refine (nfuSetExtensionalityAxiom_iff.mp (nfuSetExtensionalityAxiom_memStarM hM))
      a.1 ((hIsSetIff a).mp ha) b.1 ((hIsSetIff b).mp hb) fun z hz => ?_
    have h := hab ⟨z, hz⟩
    rwa [boffaStructure_memM_iff, boffaStructure_memM_iff] at h
  · intro φ fv bv hStrat
    let k₀ := bv 0
    let ψ := translateBoffaFormula hM Vα j φ fv bv hStrat
    let sShift := sepM hM ((j.symm^[k₀]) Vα) ψ
    let s := (j^[k₀]) sShift
    have hsMem : ∀ z : M, memM z s ↔
        memM z Vα ∧ ψ.Realize id ![(j.symm^[k₀]) z] := by
      intro z
      rw [← equiv_iterate_symm_memM j k₀ z s, equiv_iterate_symm_apply, memM_sepM,
        equiv_iterate_symm_memM j k₀ z Vα]
    have hsV1 : memM s (powersetM hM Vα) :=
      (memM_powersetM hM).mpr (subsetM_iff.mpr fun z hz => ((hsMem z).mp hz).1)
    have hjsV : memM (j s) Vα := (subsetM_iff.mp hjSub) _ ((equiv_map_memM j _ _).mpr hsV1)
    refine ⟨⟨j s, hjsV⟩, (hIsSetIff ⟨j s, hjsV⟩).mpr ((equiv_map_memM j _ _).mpr hsV1), fun z => ?_⟩
    rw [boffaStructure_memM_iff]
    change memStarM j (powersetM hM Vα) z.1 (j s) ↔ _
    rw [memStarM_apply (fun _ _ _ _ h => j.injective h) hsV1, hsMem z.1, and_iff_right z.2]
    have hvec : ![(j.symm^[k₀]) z.1] = (fun i : Fin 1 => (j.symm^[bv i]) ((![z] i).1)) := by
      ext i
      match i with
      | ⟨0, _⟩ => rfl
    rw [hvec]
    exact realize_translateBoffaFormula hM Vα j φ fv bv hStrat ![z]

/-! ### Section 3: Interpreting $\mathsf{NF}$ in $(V_\alpha, \in')$ (`main.tex:90–103`) -/

/-- Inverse of $f$ on $V_\alpha$ under `MovementAxiomM`: returns the unique $a \in_M V_\alpha$
with $f(a) = y$ when $y \in_M V_{j(\alpha)+1}$. -/
noncomputable def invF {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) (f : M → M)
    (hMove : MovementAxiomM hM Vα j f) (y : M) (hy : memM y (j (powersetM hM Vα))) : M :=
  Classical.choose ((hMove.2.2.1 y).mp hy)

theorem invF_mem {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) {y : M} (hy : memM y (j (powersetM hM Vα))) :
    memM (invF hM Vα j f hMove y hy) Vα :=
  (Classical.choose_spec ((hMove.2.2.1 y).mp hy)).1

theorem apply_invF {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) {y : M} (hy : memM y (j (powersetM hM Vα))) :
    f (invF hM Vα j f hMove y hy) = y :=
  (Classical.choose_spec ((hMove.2.2.1 y).mp hy)).2

/-- Helper: under `MovementAxiomM`, every $x \in_M V_\alpha$ satisfies $f(x) \in_M V_{j(\alpha)+1}$
and $j^{-1}(f(x)) \in_M \mathcal{P}_M(V_\alpha)$. -/
theorem apply_mem_Vjα1_of_movementAxiom {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) {x : M} (hx : memM x Vα) :
    memM (f x) (j (powersetM hM Vα)) :=
  (hMove.2.2.1 (f x)).mpr ⟨x, hx, rfl⟩

/-- Coding map $k \mapsto f^{-1}(j(k)) \in_M V_\alpha$ for $k \in_M \mathcal{P}_M(V_\alpha)$
(`main.tex:90–96`). -/
noncomputable def codePrimeM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) (f : M → M)
    (hMove : MovementAxiomM hM Vα j f) (k : M) (hk : memM k (powersetM hM Vα)) : M :=
  invF hM Vα j f hMove (j k) ((equiv_map_memM j _ _).mpr hk)

theorem codePrimeM_mem {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) {k : M} (hk : memM k (powersetM hM Vα)) :
    memM (codePrimeM hM Vα j f hMove k hk) Vα :=
  invF_mem hMove ((equiv_map_memM j _ _).mpr hk)

theorem memPrimeM_codePrimeM_iff {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) {k z : M} (hk : memM k (powersetM hM Vα)) :
    memPrimeM j f z (codePrimeM hM Vα j f hMove k hk) ↔ memM z k := by
  rw [memPrimeM_iff, codePrimeM, apply_invF hMove, j.symm_apply_apply]

/-- **The proof of Extensionality (`main.tex:90`)**:
$(V_\alpha, \in')$ satisfies full Extensionality. -/
theorem extensionalityAxiom_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hfInj : InjectivityAxiomM f Vα)
    (hMove : MovementAxiomM hM Vα j f) :
    ExtensionalityAxiom {w | memM w Vα} (memPrimeM j f) := by
  rw [extensionalityAxiom_iff]
  intro x hx y hy hxy
  have hkx : subsetM (j.symm (f x)) Vα :=
    (memM_powersetM hM).mp
      ((equiv_memM_apply_iff j (f x) _).mp (apply_mem_Vjα1_of_movementAxiom hMove hx))
  have hky : subsetM (j.symm (f y)) Vα :=
    (memM_powersetM hM).mp
      ((equiv_memM_apply_iff j (f y) _).mp (apply_mem_Vjα1_of_movementAxiom hMove hy))
  have hjeq : j.symm (f x) = j.symm (f y) := by
    apply extM hM
    intro z
    exact ⟨fun hz => memPrimeM_iff.mp ((hxy z ((subsetM_iff.mp hkx) z hz)).mp
        (memPrimeM_iff.mpr hz)),
      fun hz => memPrimeM_iff.mp ((hxy z ((subsetM_iff.mp hky) z hz)).mpr
        (memPrimeM_iff.mpr hz))⟩
  exact hfInj x y hx hy (j.symm.injective hjeq)

/-- Corollary: `Subrel (memPrimeM j f) (memM · Vα)` satisfies `Relation.IsExtensional`
(`main.tex:90`). -/
theorem isExtensional_subrel_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hfInj : InjectivityAxiomM f Vα)
    (hMove : MovementAxiomM hM Vα j f) :
    Relation.IsExtensional (Subrel (memPrimeM j f) (fun w => memM w Vα)) :=
  extensionalityAxiom_iff_isExtensional_subrel.mp (extensionalityAxiom_memPrime hfInj hMove)

/-- **The proof of Complements (`main.tex:92`)**:
Witnessed by $f^{-1}(j(V_\alpha \setminus_M j^{-1}(f(x))))$. -/
theorem complementsAxiom_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) :
    ComplementsAxiom {w | memM w Vα} (memPrimeM j f) := by
  rw [complementsAxiom_iff]
  intro x _
  let kc := sdiffM hM Vα (j.symm (f x))
  have hkc : memM kc (powersetM hM Vα) :=
    (memM_powersetM hM).mpr (subsetM_iff.mpr fun z hz => ((memM_sdiffM hM).mp hz).1)
  refine ⟨codePrimeM hM Vα j f hMove kc hkc, codePrimeM_mem hMove hkc, fun z hz => ?_⟩
  rw [memPrimeM_codePrimeM_iff hMove hkc, memM_sdiffM, memPrimeM_iff,
    and_iff_right (show memM z Vα from hz)]

/-- The $\in'$-pair constructor $\{a, b\}_{\in'} = f^{-1}(j(\{a, b\}_M))$ on $V_\alpha$
(`main.tex:96`). -/
noncomputable def pairPrimeM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (Vα : M) (j : M ≃[Language.setTheory] M) (f : M → M)
    (a b : M) : M := by
  classical
  exact if h : ∃ p : M, memM p Vα ∧ f p = j (pairM hM a b) then Classical.choose h else emptyM hM

theorem apply_pairPrimeM {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) {a b : M} (ha : memM a Vα) (hb : memM b Vα) :
    memM (pairPrimeM hM Vα j f a b) Vα ∧ f (pairPrimeM hM Vα j f a b) = j (pairM hM a b) := by
  classical
  have hjp : memM (j (pairM hM a b)) (j (powersetM hM Vα)) :=
    (equiv_map_memM j _ _).mpr (pairM_mem_powersetM hM ha hb)
  have hex : ∃ p : M, memM p Vα ∧ f p = j (pairM hM a b) := (hMove.2.2.1 _).mp hjp
  unfold pairPrimeM
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

theorem isRelPair_memPrimeM {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) {a b : M} (ha : memM a Vα) (hb : memM b Vα) :
    IsRelPair {w | memM w Vα} (memPrimeM j f) (pairPrimeM hM Vα j f a b) a b := by
  obtain ⟨hpV, hfp⟩ := apply_pairPrimeM hMove ha hb
  rw [isRelPair_iff]
  refine ⟨hpV, fun z _ => ?_⟩
  rw [memPrimeM_iff, hfp, j.symm_apply_apply, memM_pairM]

/-- **The proof of Pairing (`main.tex:96`)**:
For all $a, b \in_M V_\alpha$, $f^{-1}(j(\{a, b\}_M)) \in_M V_\alpha$ is the $\in'$-pair of $a$
and $b$. -/
theorem pairingAxiom_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) :
    PairingAxiom {w | memM w Vα} (memPrimeM j f) := by
  rw [pairingAxiom_iff]
  intro a ha b hb
  obtain ⟨hpV, hp⟩ := isRelPair_iff.mp (isRelPair_memPrimeM hMove ha hb)
  exact ⟨pairPrimeM hM Vα j f a b, hpV, hp⟩

/-- **The proof of Set union (`main.tex:98–99`)**:
Given $l \in_M V_\alpha$, let $x = j^{-1}(f(l)) \subseteq_M V_\alpha$, form $f``x \subseteq_M
V_\alpha$ via `MovementAxiomM`, form $d = \mathcal{P}_M(V_\alpha) \cap_M j^{-1}(f``x)$, and take
$f^{-1}(j(\bigcup_M d)) \in_M V_\alpha$. -/
theorem setUnionAxiom_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hMove : MovementAxiomM hM Vα j f) :
    SetUnionAxiom {w | memM w Vα} (memPrimeM j f) := by
  rw [setUnionAxiom_iff]
  intro l hl
  let Vα1 := powersetM hM Vα
  let x := j.symm (f l)
  have hxSub : subsetM x Vα :=
    (memM_powersetM hM).mp
      ((equiv_memM_apply_iff j (f l) _).mp (apply_mem_Vjα1_of_movementAxiom hMove hl))
  obtain ⟨fx, hfx⟩ := hMove.2.2.2.1 x hxSub
  let d := interM hM Vα1 (j.symm fx)
  have hUdV1 : memM (sUnionM hM d) Vα1 := by
    rw [memM_powersetM, subsetM_iff]
    intro z hz
    obtain ⟨w, hzw, hwd⟩ := (memM_sUnionM hM).mp hz
    exact (subsetM_iff.mp ((memM_powersetM hM).mp ((memM_interM hM).mp hwd).1)) z hzw
  refine ⟨codePrimeM hM Vα j f hMove (sUnionM hM d) hUdV1, codePrimeM_mem hMove hUdV1,
    fun z _ => ?_⟩
  rw [memPrimeM_codePrimeM_iff hMove hUdV1, memM_sUnionM]
  constructor
  · rintro ⟨a, hza, had⟩
    obtain ⟨_, hja⟩ := (memM_interM hM).mp had
    have hjafx : memM (j a) fx := by
      have := (equiv_map_memM j a (j.symm fx)).mpr hja
      rwa [j.apply_symm_apply] at this
    obtain ⟨w, hwx, hfw⟩ := (hfx (j a)).mp hjafx
    refine ⟨w, (subsetM_iff.mp hxSub) w hwx, ?_, memPrimeM_iff.mpr hwx⟩
    rw [memPrimeM_iff, hfw, j.symm_apply_apply]
    exact hza
  · rintro ⟨w, hwV, hzw, hwl⟩
    have hfwV1 : memM (j.symm (f w)) Vα1 :=
      (equiv_memM_apply_iff j (f w) _).mp (apply_mem_Vjα1_of_movementAxiom hMove hwV)
    refine ⟨j.symm (f w), memPrimeM_iff.mp hzw, (memM_interM hM).mpr ⟨hfwV1, ?_⟩⟩
    rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]
    exact (hfx (f w)).mpr ⟨w, memPrimeM_iff.mp hwl, rfl⟩

/-- **The proof of Unordered Composition (`main.tex:101`)**:
For $x, y \in_M V_\alpha$, let $k = j^{-1}(f(x))$ and $l = j^{-1}(f(y))$ (noting the harmless
typographical slip $l = j^{-1}(f(x))$ at `main.tex:101`), form $f``k, f``l$ by `MovementAxiomM`,
take their $\in^*$-unordered composition $q$, apply **Lemma** (`main.tex:80`) to obtain
$r = f^{-1}(j^{-1}(q))$, and return $f^{-1}(j(r)) \in_M V_\alpha$. -/
theorem unorderedCompositionAxiom_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hfInj : InjectivityAxiomM f Vα)
    (hMove : MovementAxiomM hM Vα j f) :
    UnorderedCompositionAxiom {w | memM w Vα} (memPrimeM j f) (pairPrimeM hM Vα j f) := by
  rw [unorderedCompositionAxiom_iff]
  intro x hx y hy
  let Vα1 := powersetM hM Vα
  let k := j.symm (f x)
  let l := j.symm (f y)
  have hkSub : subsetM k Vα :=
    (memM_powersetM hM).mp
      ((equiv_memM_apply_iff j (f x) _).mp (apply_mem_Vjα1_of_movementAxiom hMove hx))
  have hlSub : subsetM l Vα :=
    (memM_powersetM hM).mp
      ((equiv_memM_apply_iff j (f y) _).mp (apply_mem_Vjα1_of_movementAxiom hMove hy))
  obtain ⟨fk, hfk⟩ := hMove.2.2.2.1 k hkSub
  obtain ⟨fl, hfl⟩ := hMove.2.2.2.1 l hlSub
  let c := interM hM Vα1 (j.symm fk)
  let d := interM hM Vα1 (j.symm fl)
  let C := interM hM (unorderedCompM hM c d) (unorderedPairsM hM Vα)
  have hjCSub : subsetM (j C) (j Vα1) := by
    rw [subsetM_iff]
    intro w hw
    have hwC : memM (j.symm w) C := (equiv_memM_apply_iff j w C).mp hw
    obtain ⟨a, b, haV, hbV, hpEq⟩ := (memM_unorderedPairsM hM).mp ((memM_interM hM).mp hwC).2
    have hV1 : memM (j.symm w) Vα1 := hpEq ▸ pairM_mem_powersetM hM haV hbV
    exact (equiv_memM_apply_iff j w Vα1).mpr hV1
  obtain ⟨r, hr⟩ := lemma_exists_setPreimage_of_movementAxiom hfInj hMove hjCSub
  have hrV1 : memM r Vα1 :=
    (memM_powersetM hM).mpr (subsetM_iff.mpr fun z hz => ((hr z).mp hz).1)
  refine ⟨codePrimeM hM Vα j f hMove r hrV1, codePrimeM_mem hMove hrV1, fun p hpV => ?_⟩
  rw [memPrimeM_codePrimeM_iff hMove hrV1, hr p, and_iff_right (show memM p Vα from hpV),
    equiv_memM_apply_iff j (f p) C]
  constructor
  · intro hC
    obtain ⟨hpComp, hpU⟩ := (memM_interM hM).mp hC
    obtain ⟨a, c0, hpEq, b, habc, hbcd⟩ := (memM_unorderedCompM hM).mp hpComp
    obtain ⟨u, v, huV, hvV, huv⟩ := (memM_unorderedPairsM hM).mp hpU
    have haV : memM a Vα := by
      have : memM a (pairM hM u v) := by
        rw [← huv, hpEq]; exact (memM_pairM hM).mpr (Or.inl rfl)
      rcases (memM_pairM hM).mp this with rfl | rfl <;> assumption
    have hc0V : memM c0 Vα := by
      have : memM c0 (pairM hM u v) := by
        rw [← huv, hpEq]; exact (memM_pairM hM).mpr (Or.inr rfl)
      rcases (memM_pairM hM).mp this with rfl | rfl <;> assumption
    have hbV : memM b Vα :=
      (subsetM_iff.mp ((memM_powersetM hM).mp ((memM_interM hM).mp habc).1)) b
        ((memM_pairM hM).mpr (Or.inr rfl))
    obtain ⟨hpacV, hfpac⟩ := apply_pairPrimeM hMove haV hc0V
    have hpEq' : p = pairPrimeM hM Vα j f a c0 := by
      apply hfInj p _ hpV hpacV
      rw [hfpac, ← hpEq, j.apply_symm_apply]
    refine ⟨a, haV, c0, hc0V, hpEq', b, hbV, ?_, ?_⟩
    · obtain ⟨hpabV, hfpab⟩ := apply_pairPrimeM hMove haV hbV
      have hjab : memM (j (pairM hM a b)) fk := by
        have := (equiv_map_memM j _ _).mpr ((memM_interM hM).mp habc).2
        rwa [j.apply_symm_apply] at this
      obtain ⟨q1, hq1k, hfq1⟩ := (hfk _).mp hjab
      have hq1Eq : q1 = pairPrimeM hM Vα j f a b :=
        hfInj q1 _ ((subsetM_iff.mp hkSub) q1 hq1k) hpabV (hfq1.trans hfpab.symm)
      exact memPrimeM_iff.mpr (hq1Eq ▸ hq1k)
    · obtain ⟨hpbcV, hfpbc⟩ := apply_pairPrimeM hMove hbV hc0V
      have hjbc : memM (j (pairM hM b c0)) fl := by
        have := (equiv_map_memM j _ _).mpr ((memM_interM hM).mp hbcd).2
        rwa [j.apply_symm_apply] at this
      obtain ⟨q2, hq2l, hfq2⟩ := (hfl _).mp hjbc
      have hq2Eq : q2 = pairPrimeM hM Vα j f b c0 :=
        hfInj q2 _ ((subsetM_iff.mp hlSub) q2 hq2l) hpbcV (hfq2.trans hfpbc.symm)
      exact memPrimeM_iff.mpr (hq2Eq ▸ hq2l)
  · rintro ⟨a, haV, c0, hc0V, rfl, b, hbV, habx, hbcy⟩
    obtain ⟨_, hfpac⟩ := apply_pairPrimeM hMove haV hc0V
    obtain ⟨_, hfpab⟩ := apply_pairPrimeM hMove haV hbV
    obtain ⟨_, hfpbc⟩ := apply_pairPrimeM hMove hbV hc0V
    rw [hfpac, j.symm_apply_apply, memM_interM]
    refine ⟨(memM_unorderedCompM hM).mpr ⟨a, c0, rfl, b, ?_, ?_⟩,
      (memM_unorderedPairsM hM).mpr ⟨a, c0, haV, hc0V, rfl⟩⟩
    · refine (memM_interM hM).mpr ⟨pairM_mem_powersetM hM haV hbV, ?_⟩
      rw [← equiv_map_memM j, j.apply_symm_apply, ← hfpab]
      exact (hfk _).mpr ⟨pairPrimeM hM Vα j f a b, memPrimeM_iff.mp habx, rfl⟩
    · refine (memM_interM hM).mpr ⟨pairM_mem_powersetM hM hbV hc0V, ?_⟩
      rw [← equiv_map_memM j, j.apply_symm_apply, ← hfpbc]
      exact (hfl _).mpr ⟨pairPrimeM hM Vα j f b c0, memPrimeM_iff.mp hbcy, rfl⟩

/-- **The proof of Unordered Intersection Relation Set (`main.tex:103`)**:
Starting from $k = j(\Pi(V_{\alpha+1})) = j^{-2}(\Pi^{\in^*}) \subseteq_M (V_{j(\alpha)+1})^2$
(noting that `main.tex:103` writes $j^{-1}(\Pi^{\in^*})$ where the pair-level witness at stage
$(V_{j(\alpha)+1})^2$ is $j^{-2}(\Pi^{\in^*})$), `MovementAxiomM` yields
$I = \{\{z, u\}_M : z, u \in_M V_\alpha \land \{f(z), f(u)\}_M \in_M k\}$, **Lemma**
(`main.tex:80`) yields $X = f^{-1}(j(I)) \subseteq_M V_\alpha$, and $f^{-1}(j(X)) \in_M V_\alpha$
is the $\in'$-unordered intersection relation set. -/
theorem unorderedIntersectionAxiom_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hfInj : InjectivityAxiomM f Vα)
    (hMove : MovementAxiomM hM Vα j f) :
    UnorderedIntersectionAxiom {w | memM w Vα} (memPrimeM j f) (pairPrimeM hM Vα j f) := by
  rw [unorderedIntersectionAxiom_iff]
  let Vα1 := powersetM hM Vα
  let k := j (intersectingSubsetsM hM Vα1)
  have hkSub : subsetM k (unorderedPairsM hM (j Vα1)) := by
    rw [subsetM_iff]
    intro p hp
    dsimp only [k] at hp
    rw [equiv_map_intersectingSubsetsM hM j] at hp
    exact (subsetM_iff.mp (intersectingSubsetsM_subset_unorderedPairsM hM (j Vα1))) p hp
  obtain ⟨I, hI⟩ := hMove.2.2.2.2 k hkSub
  have hjISub : subsetM (j I) (j Vα1) := by
    rw [subsetM_iff]
    intro w hw
    obtain ⟨z, u, hzV, huV, hEq, _⟩ := (hI (j.symm w)).mp ((equiv_memM_apply_iff j w I).mp hw)
    exact (equiv_memM_apply_iff j w Vα1).mpr (hEq ▸ pairM_mem_powersetM hM hzV huV)
  obtain ⟨X, hX⟩ := lemma_exists_setPreimage_of_movementAxiom hfInj hMove hjISub
  have hXV1 : memM X Vα1 :=
    (memM_powersetM hM).mpr (subsetM_iff.mpr fun z hz => ((hX z).mp hz).1)
  refine ⟨codePrimeM hM Vα j f hMove X hXV1, codePrimeM_mem hMove hXV1, fun p hpV => ?_⟩
  rw [memPrimeM_codePrimeM_iff hMove hXV1, hX p, and_iff_right (show memM p Vα from hpV),
    equiv_memM_apply_iff j (f p) I, hI (j.symm (f p))]
  constructor
  · rintro ⟨z, u, hzV, huV, hpEq, hfk⟩
    change memM (pairM hM (f z) (f u)) (j (intersectingSubsetsM hM Vα1)) at hfk
    rw [equiv_map_intersectingSubsetsM hM j, memM_intersectingSubsetsM] at hfk
    obtain ⟨a, b, haVj, hbVj, hfab, v, hva, hvb⟩ := hfk
    have haV1 : memM (j.symm a) Vα1 := (equiv_memM_apply_iff j a Vα1).mp haVj
    have hva' : memM (j.symm v) (j.symm a) := by
      rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]; exact hva
    have hvb' : memM (j.symm v) (j.symm b) := by
      rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]; exact hvb
    have hvV : memM (j.symm v) Vα := (subsetM_iff.mp ((memM_powersetM hM).mp haV1)) _ hva'
    obtain ⟨hpzuV, hfpzu⟩ := apply_pairPrimeM hMove hzV huV
    have hpEq' : p = pairPrimeM hM Vα j f z u := by
      apply hfInj p _ hpV hpzuV
      rw [hfpzu, ← hpEq, j.apply_symm_apply]
    refine ⟨z, hzV, u, huV, hpEq', j.symm v, hvV, ?_⟩
    have hfz : memM (f z) (pairM hM a b) := by
      rw [← hfab]; exact (memM_pairM hM).mpr (Or.inl rfl)
    have hfu : memM (f u) (pairM hM a b) := by
      rw [← hfab]; exact (memM_pairM hM).mpr (Or.inr rfl)
    rcases (memM_pairM hM).mp hfz with h1 | h1 <;> rcases (memM_pairM hM).mp hfu with h2 | h2
    · exact ⟨memPrimeM_iff.mpr (h1 ▸ hva'), memPrimeM_iff.mpr (h2 ▸ hva')⟩
    · exact ⟨memPrimeM_iff.mpr (h1 ▸ hva'), memPrimeM_iff.mpr (h2 ▸ hvb')⟩
    · exact ⟨memPrimeM_iff.mpr (h1 ▸ hvb'), memPrimeM_iff.mpr (h2 ▸ hva')⟩
    · exact ⟨memPrimeM_iff.mpr (h1 ▸ hvb'), memPrimeM_iff.mpr (h2 ▸ hvb')⟩
  · rintro ⟨z, hzV, u, huV, rfl, v, _, hvz, hvu⟩
    obtain ⟨_, hfpzu⟩ := apply_pairPrimeM hMove hzV huV
    rw [hfpzu, j.symm_apply_apply]
    refine ⟨z, u, hzV, huV, rfl, ?_⟩
    change memM (pairM hM (f z) (f u)) (j (intersectingSubsetsM hM Vα1))
    rw [equiv_map_intersectingSubsetsM hM j, memM_intersectingSubsetsM]
    refine ⟨f z, f u, apply_mem_Vjα1_of_movementAxiom hMove hzV,
      apply_mem_Vjα1_of_movementAxiom hMove huV, rfl, j v, ?_, ?_⟩
    · have h := (equiv_map_memM j v (j.symm (f z))).mpr (memPrimeM_iff.mp hvz)
      rwa [j.apply_symm_apply] at h
    · have h := (equiv_map_memM j v (j.symm (f u))).mpr (memPrimeM_iff.mp hvu)
      rwa [j.apply_symm_apply] at h

/-- **Main Theorem of Section 3 (`main.tex:78, 92–103`)**:
Under the ambient theory axioms of Section 2 (`IsZermeloModel M`, automorphism `j`, `Injectivity`,
and `Movement`), $(V_\alpha, \in')$ models $\mathsf{Fin.SF}$. -/
theorem finSF_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hfInj : InjectivityAxiomM f Vα)
    (hMove : MovementAxiomM hM Vα j f) :
    FinSF {w | memM w Vα} (memPrimeM j f) (pairPrimeM hM Vα j f) :=
  finSF_iff.mpr
    ⟨fun _ ha _ hb => isRelPair_memPrimeM hMove ha hb,
      complementsAxiom_memPrime hMove,
      pairingAxiom_memPrime hMove,
      setUnionAxiom_memPrime hMove,
      unorderedCompositionAxiom_memPrime hfInj hMove,
      unorderedIntersectionAxiom_memPrime hfInj hMove⟩

/-- **Interpretation of $\mathsf{NF}$ (`main.tex:47–103`)**:
Under the ambient theory axioms of Section 2, $(V_\alpha, \in')$ satisfies full Extensionality
together with $\mathsf{Fin.SF}$ ($\mathsf{NF}$). -/
theorem nfAxioms_memPrime {M : Type u} [Language.setTheory.Structure M]
    {hM : IsZermeloModel M} {Vα : M} {j : M ≃[Language.setTheory] M} {f : M → M}
    (hfInj : InjectivityAxiomM f Vα)
    (hMove : MovementAxiomM hM Vα j f) :
    NFAxioms {w | memM w Vα} (memPrimeM j f) (pairPrimeM hM Vα j f) :=
  nfAxioms_iff.mpr ⟨extensionalityAxiom_memPrime hfInj hMove, finSF_memPrime hfInj hMove⟩

end Papers.arxiv_2107_11888
