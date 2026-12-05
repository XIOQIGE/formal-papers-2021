module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuhair Al-Johar, "Towards an untyped proof
   of Con(NF)", arXiv:2107.11888, https://arxiv.org/abs/2107.11888. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11888.BoffaWithoutAutomorphisms

/-!
# $\mathsf{NF}$ in $\mathsf{NFU}$, Non-Empty Urelements, and Non-Vacuity (§6 of `arXiv:2107.11888`)

This module formalizes Section 6 (*An aside: A proof of NF in NFU* and *Ur is not necessarily of
empty objects*, `main.tex:159–170`) of Zuhair Al-Johar, *Towards an untyped proof of Con(NF)*
(`arXiv:2107.11888`) directly inside any first-order model of $\mathsf{NFU}$
(`IsNFUModel U emptySet`), together with concrete unconditional non-vacuity witnesses on
`ZFSet.{u}`:

1. **Stratified Constructions in Any `IsNFUModel U emptySet` (`main.tex:162–164`)**:
   - `pairNFU`, `singletonNFU`, `kuratowskiPairNFU` (with full injectivity
     `kuratowskiPairNFU_inj`), `sUnionNFU`, `sdiffNFU`, `singletonsNFU`, `restrictedCompNFU`,
     `intersectingSubsetsNFU`.
   - `nfuSetElementsNFU` ($\mathrm{Set} = \{y : y = \emptyset \lor \exists z, z \in y\}$),
     `nfuPowersetNFU` ($\mathcal{P}(x) = \{y \in \mathrm{Set} : \forall z \in y, z \in x\}$), and
     full extensionality of $\mathcal{P}(x)$ (`nfuPowersetNFU_ext`).

2. **A Proof of $\mathsf{NF}$ in $\mathsf{NFU} + (\exists x : |\mathcal{P}(x)| = |x|)$
   (`main.tex:160–165`)**:
   - `IsInternalBijectionNFU`: internal Kuratowski-pair bijection $G \in U$ witnessing Frege
     equinumerosity $|A| = |B|$.
   - Starting solely from `hNFU : IsNFUModel U emptySet` and an internal bijection
     `hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G`, we **prove** that the
     inverse $g : \mathcal{P}(x) \to x$ satisfies all four Section 4 axioms
     (`nfu_restriction_bijInv`, `nfu_injectivity_bijInv`, `nfu_upward_bijInv`,
     `nfu_downward_bijInv`), derive Lemma 1 and Lemma 2 (`nfu_lemma1_bijInv`,
     `nfu_lemma2_bijInv`), and prove that $(x, \in^f)$ models full $\mathsf{NF}$
     (`extensionalityAxiom_memFM_of_nfuBijection`, `finSF_memFM_of_nfuBijection`,
     `nfAxioms_memFM_of_nfuBijection`).

3. **$\mathrm{Ur}$ Is Not Necessarily of Empty Objects (`main.tex:167–170`)**:
   - `urRecodingM`: the surjection $f : U \to \mathrm{Set}$ fixing every set in
     `IsNFUSet emptySet` and mapping every urelement to a fixed set $x_0$.
   - `urRecodingM_surjective_isNFUSet`, `memFM_urRecodingM_urelement_coextensional`, and
     `nfuAxioms_memFM_urRecodingM`: $(U, \mathrm{Set}, \in^f)$ models full `NFUAxioms`
     (Set-Extensionality + $\mathsf{Fin.SF}$) with every urelement co-extensional to $x_0$.

4. **Concrete Unconditional Non-Vacuity Witnesses on `ZFSet.{u}`**:
   - `nonvacuity_swapZeroOneM_not_automorphism`: unconditional instantiation of the Section 4
     transposition on `isZermeloModel_zfSet` at limit stage `V_ ω`.
   - `nonvacuity_urRecoding_nonempty_urelements`: concrete witness with a non-empty fixed set
     $x_0 = \{\emptyset\}$ and an urelement co-extensional with $x_0$ and non-empty under $\in^f$.
-/

public section

universe u

namespace Papers.arxiv_2107_11888

open FirstOrder Language Order

private abbrev vInr {U : Type u} {n : ℕ} (i : Fin n) : Language.setTheory.Term (U ⊕ Fin n) :=
  Term.var (Sum.inr i)

private abbrev vInl {U : Type u} {n : ℕ} (a : U) : Language.setTheory.Term (U ⊕ Fin n) :=
  Term.var (Sum.inl a)

/-! ### Section 6.1: Stratified constructions in `IsNFUModel U emptySet` (`main.tex:162–164`) -/

/-- Set-Extensionality extracted from `IsNFUModel U emptySet`. -/
theorem nfuExt {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {a b : U}
    (ha : IsNFUSet emptySet a) (hb : IsNFUSet emptySet b)
    (hab : ∀ z : U, memM z a ↔ memM z b) : a = b :=
  (isNFUModel_def U emptySet ▸ hNFU).2.1 a b ha hb hab

/-- Empty-set emptiness extracted from `IsNFUModel U emptySet`. -/
theorem not_memM_nfuEmpty {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (z : U) : ¬ memM z emptySet :=
  (isNFUModel_def U emptySet ▸ hNFU).1 z

/-- Stratified Comprehension witness in `IsNFUModel U emptySet`. -/
noncomputable def nfuComp {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (φ : Language.setTheory.BoundedFormula U 1)
    (fv : U → ℕ) (bv : Fin 1 → ℕ) (hStrat : IsStratified φ fv bv) : U :=
  Classical.choose ((isNFUModel_def U emptySet ▸ hNFU).2.2 φ fv bv hStrat)

theorem isNFUSet_nfuComp {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (φ : Language.setTheory.BoundedFormula U 1)
    (fv : U → ℕ) (bv : Fin 1 → ℕ) (hStrat : IsStratified φ fv bv) :
    IsNFUSet emptySet (nfuComp hNFU φ fv bv hStrat) :=
  (Classical.choose_spec ((isNFUModel_def U emptySet ▸ hNFU).2.2 φ fv bv hStrat)).1

theorem memM_nfuComp {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (φ : Language.setTheory.BoundedFormula U 1)
    (fv : U → ℕ) (bv : Fin 1 → ℕ) (hStrat : IsStratified φ fv bv) (z : U) :
    memM z (nfuComp hNFU φ fv bv hStrat) ↔ φ.Realize id ![z] :=
  (Classical.choose_spec ((isNFUModel_def U emptySet ▸ hNFU).2.2 φ fv bv hStrat)).2 z

/-- Unordered pair $\{a, b\}$ constructed by Stratified Comprehension in `IsNFUModel`. -/
noncomputable def pairNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (a b : U) : U :=
  nfuComp hNFU (((vInr (n := 1) 0).bdEqual (vInl a)) ⊔ ((vInr (n := 1) 0).bdEqual (vInl b)))
    (fun _ => 0) ![0] (by simp)

theorem isNFUSet_pairNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (a b : U) :
    IsNFUSet emptySet (pairNFU hNFU a b) := by
  unfold pairNFU
  exact isNFUSet_nfuComp hNFU _ _ _ _

@[simp]
theorem memM_pairNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {a b z : U} :
    memM z (pairNFU hNFU a b) ↔ z = a ∨ z = b := by
  rw [pairNFU, memM_nfuComp]
  simp [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual]

theorem eq_pairNFU_of_mem_iff {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {p a b : U}
    (h : ∀ z : U, memM z p ↔ z = a ∨ z = b) : p = pairNFU hNFU a b :=
  nfuExt hNFU (isNFUSet_iff.mpr (Or.inr ⟨a, (h a).mpr (Or.inl rfl)⟩))
    (isNFUSet_pairNFU hNFU a b) fun z => (h z).trans (memM_pairNFU hNFU).symm

/-- Singleton $\{a\} = \{a, a\}$ in `IsNFUModel`. -/
noncomputable def singletonNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (a : U) : U :=
  pairNFU hNFU a a

theorem singletonNFU_def {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (a : U) :
    singletonNFU hNFU a = pairNFU hNFU a a := by rfl

theorem isNFUSet_singletonNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (a : U) :
    IsNFUSet emptySet (singletonNFU hNFU a) :=
  isNFUSet_pairNFU hNFU a a

@[simp]
theorem memM_singletonNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {a z : U} :
    memM z (singletonNFU hNFU a) ↔ z = a := by
  rw [singletonNFU_def, memM_pairNFU, or_self]

theorem eq_singletonNFU_of_mem_iff {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {p a : U}
    (h : ∀ z : U, memM z p ↔ z = a) : p = singletonNFU hNFU a :=
  nfuExt hNFU (isNFUSet_iff.mpr (Or.inr ⟨a, (h a).mpr rfl⟩))
    (isNFUSet_singletonNFU hNFU a) fun z => (h z).trans (memM_singletonNFU hNFU).symm

theorem pairNFU_eq_singletonNFU_iff {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {a b c : U} :
    pairNFU hNFU a b = singletonNFU hNFU c ↔ a = c ∧ b = c := by
  constructor
  · intro h
    have ha : a = c := (memM_singletonNFU hNFU).mp (h ▸ (memM_pairNFU hNFU).mpr (Or.inl rfl))
    have hb : b = c := (memM_singletonNFU hNFU).mp (h ▸ (memM_pairNFU hNFU).mpr (Or.inr rfl))
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem singletonNFU_inj {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {a b : U}
    (h : singletonNFU hNFU a = singletonNFU hNFU b) : a = b :=
  ((pairNFU_eq_singletonNFU_iff hNFU).mp h).1

/-- Kuratowski ordered pair $\langle a, b \rangle = \{\{a\}, \{a, b\}\}$ in `IsNFUModel`. -/
noncomputable def kuratowskiPairNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (a b : U) : U :=
  pairNFU hNFU (singletonNFU hNFU a) (pairNFU hNFU a b)

theorem isNFUSet_kuratowskiPairNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (a b : U) :
    IsNFUSet emptySet (kuratowskiPairNFU hNFU a b) :=
  isNFUSet_pairNFU hNFU _ _

/-- Injectivity of Kuratowski ordered pairs in any `IsNFUModel` (uses Set-Extensionality only on
non-empty pairs/singletons). -/
theorem kuratowskiPairNFU_inj {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {a b c d : U}
    (h : kuratowskiPairNFU hNFU a b = kuratowskiPairNFU hNFU c d) :
    a = c ∧ b = d := by
  unfold kuratowskiPairNFU at h
  have hs1 : singletonNFU hNFU a = singletonNFU hNFU c ∨
      singletonNFU hNFU a = pairNFU hNFU c d :=
    (memM_pairNFU hNFU).mp (h ▸ (memM_pairNFU hNFU).mpr (Or.inl rfl))
  have ha : a = c := by
    rcases hs1 with h1 | h1
    · exact singletonNFU_inj hNFU h1
    · exact ((pairNFU_eq_singletonNFU_iff hNFU).mp h1.symm).1.symm
  subst ha
  refine ⟨rfl, ?_⟩
  have hp1 : pairNFU hNFU a b = singletonNFU hNFU a ∨ pairNFU hNFU a b = pairNFU hNFU a d :=
    (memM_pairNFU hNFU).mp (h ▸ (memM_pairNFU hNFU).mpr (Or.inr rfl))
  rcases hp1 with h1 | h1
  · have hba : b = a := ((pairNFU_eq_singletonNFU_iff hNFU).mp h1).2
    have hp2 : pairNFU hNFU a d = singletonNFU hNFU a ∨ pairNFU hNFU a d = pairNFU hNFU a b :=
      (memM_pairNFU hNFU).mp (h.symm ▸ (memM_pairNFU hNFU).mpr (Or.inr rfl))
    rcases hp2 with h2 | h2
    · exact hba.trans ((pairNFU_eq_singletonNFU_iff hNFU).mp h2).2.symm
    · rw [h1] at h2
      exact hba.trans ((pairNFU_eq_singletonNFU_iff hNFU).mp h2).2.symm
  · have hbd : b = a ∨ b = d :=
      (memM_pairNFU hNFU).mp (h1 ▸ (memM_pairNFU hNFU).mpr (Or.inr rfl))
    have hdb : d = a ∨ d = b :=
      (memM_pairNFU hNFU).mp (h1.symm ▸ (memM_pairNFU hNFU).mpr (Or.inr rfl))
    rcases hbd with rfl | rfl
    · rcases hdb with rfl | rfl <;> rfl
    · rfl

/-- First-order formula expressing `q = ⟨a, b⟩ = {{a}, {a, b}}`. -/
def eqKuratowskiBF {U : Type u} {n : ℕ}
    (q a b : Language.setTheory.Term (U ⊕ Fin n)) :
    Language.setTheory.BoundedFormula U n :=
  let s := vInr (U := U) (n := n + 2) (Fin.castSucc (Fin.last n))
  let p := vInr (U := U) (n := n + 2) (Fin.last (n + 1))
  let q' := liftTerm (liftTerm q)
  let a' := liftTerm (liftTerm a)
  let b' := liftTerm (liftTerm b)
  ((eqSingBF s a') ⊓ ((eqPairBF p a' b') ⊓ (eqPairBF q' s p))).ex.ex

@[simp]
theorem isStratified_eqKuratowskiBF {U : Type u} {n : ℕ}
    {q a b : Language.setTheory.Term (U ⊕ Fin n)} {fv : U → ℕ} {bv : Fin n → ℕ} :
    IsStratified (eqKuratowskiBF q a b) fv bv ↔
      termLevel fv bv q = termLevel fv bv a + 2 ∧ termLevel fv bv a = termLevel fv bv b := by
  simp only [eqKuratowskiBF, isStratified_ex, isStratified_inf, isStratified_eqSingBF,
    isStratified_eqPairBF, termLevel_liftTerm, termLevel_var_inr, Fin.snoc_castSucc,
    Fin.snoc_last]
  constructor
  · rintro ⟨ks, kp, hs, ⟨hp, hab⟩, hq, hsp⟩
    omega
  · rintro ⟨hq, hab⟩
    exact ⟨termLevel fv bv a + 1, termLevel fv bv a + 1, rfl, ⟨rfl, hab⟩, by omega, rfl⟩

theorem realize_eqKuratowskiBF {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {n : ℕ}
    {q a b : Language.setTheory.Term (U ⊕ Fin n)} {v : U → U} {xs : Fin n → U} :
    (eqKuratowskiBF q a b).Realize v xs ↔
      q.realize (Sum.elim v xs) =
        kuratowskiPairNFU hNFU (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  simp only [eqKuratowskiBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_eqSingBF, realize_eqPairBF, realize_liftTerm, Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨s, p, hs, hp, hq⟩
    have hsEq : s = singletonNFU hNFU (a.realize (Sum.elim v xs)) :=
      eq_singletonNFU_of_mem_iff hNFU hs
    have hpEq : p = pairNFU hNFU (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) :=
      eq_pairNFU_of_mem_iff hNFU hp
    rw [hsEq, hpEq] at hq
    exact eq_pairNFU_of_mem_iff hNFU hq
  · intro hqEq
    refine ⟨singletonNFU hNFU (a.realize (Sum.elim v xs)),
      pairNFU hNFU (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)),
      fun z => memM_singletonNFU hNFU, fun z => memM_pairNFU hNFU, fun z => ?_⟩
    rw [hqEq, kuratowskiPairNFU, memM_pairNFU]

/-- Set union $\bigcup S$ in `IsNFUModel`. -/
noncomputable def sUnionNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (S : U) : U :=
  nfuComp hNFU ((memBF (vInr (n := 2) 0) (vInr 1)) ⊓ (memBF (vInr 1) (vInl S))).ex
    (fun _ => 2) ![0] (by simp)

theorem isNFUSet_sUnionNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (S : U) :
    IsNFUSet emptySet (sUnionNFU hNFU S) := by
  unfold sUnionNFU
  exact isNFUSet_nfuComp hNFU _ _ _ _

@[simp]
theorem memM_sUnionNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {S z : U} :
    memM z (sUnionNFU hNFU S) ↔ ∃ w : U, memM z w ∧ memM w S := by
  rw [sUnionNFU, memM_nfuComp]
  simp [BoundedFormula.realize_ex, BoundedFormula.realize_inf]

/-- Set difference $A \setminus B$ in `IsNFUModel`. -/
noncomputable def sdiffNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (A B : U) : U :=
  nfuComp hNFU ((memBF (vInr (n := 1) 0) (vInl A)) ⊓ (memBF (vInr (n := 1) 0) (vInl B)).not)
    (fun _ => 1) ![0] (by simp)

theorem isNFUSet_sdiffNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (A B : U) :
    IsNFUSet emptySet (sdiffNFU hNFU A B) := by
  unfold sdiffNFU
  exact isNFUSet_nfuComp hNFU _ _ _ _

@[simp]
theorem memM_sdiffNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B z : U} :
    memM z (sdiffNFU hNFU A B) ↔ memM z A ∧ ¬ memM z B := by
  rw [sdiffNFU, memM_nfuComp]
  simp [BoundedFormula.realize_inf, BoundedFormula.realize_not]

/-- Singletons family $\mathcal{P}_1(S) = \{\{a\} : a \in S\}$ in `IsNFUModel`. -/
noncomputable def singletonsNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (S : U) : U :=
  nfuComp hNFU ((memBF (vInr (n := 2) 1) (vInl S)) ⊓ (eqSingBF (vInr 0) (vInr 1))).ex
    (fun _ => 1) ![1] (by simp)

@[simp]
theorem memM_singletonsNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {S p : U} :
    memM p (singletonsNFU hNFU S) ↔ ∃ a : U, memM a S ∧ p = singletonNFU hNFU a := by
  rw [singletonsNFU, memM_nfuComp]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqSingBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  change (∃ a : U, memM a S ∧ ∀ z : U, memM z p ↔ z = a) ↔ _
  constructor
  · rintro ⟨a, haS, hpa⟩
    exact ⟨a, haS, eq_singletonNFU_of_mem_iff hNFU hpa⟩
  · rintro ⟨a, haS, rfl⟩
    exact ⟨a, haS, fun z => memM_singletonNFU hNFU⟩

/-- Restricted unordered composition $(c \circ^* d) \cap x^2$ in `IsNFUModel`. -/
noncomputable def restrictedCompNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (x c d : U) : U :=
  let x1 := singletonNFU hNFU x
  let body : Language.setTheory.BoundedFormula U 7 :=
    (memBF (vInr (n := 7) 6) (vInl x1)) ⊓
      (((memBF (vInr 1) (vInr 6)) ⊓ (memBF (vInr 3) (vInr 6))) ⊓
        ((eqPairBF (vInr 0) (vInr 1) (vInr 3)) ⊓
          (((eqPairBF (vInr 4) (vInr 1) (vInr 2)) ⊓ (memBF (vInr 4) (vInl c))) ⊓
            ((eqPairBF (vInr 5) (vInr 2) (vInr 3)) ⊓ (memBF (vInr 5) (vInl d))))))
  nfuComp hNFU body.ex.ex.ex.ex.ex.ex (fun _ => 2) ![1] (by
    simp only [body, isStratified_ex, isStratified_inf, isStratified_memBF, isStratified_eqPairBF,
      termLevel_var_inl, termLevel_var_inr]
    exact ⟨0, 0, 0, 1, 1, 1, by decide⟩)

theorem isNFUSet_restrictedCompNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (x c d : U) :
    IsNFUSet emptySet (restrictedCompNFU hNFU x c d) := by
  unfold restrictedCompNFU
  exact isNFUSet_nfuComp hNFU _ _ _ _

@[simp]
theorem memM_restrictedCompNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x c d p : U} :
    memM p (restrictedCompNFU hNFU x c d) ↔
      ∃ a c0 : U, memM a x ∧ memM c0 x ∧ p = pairNFU hNFU a c0 ∧
        ∃ b : U, memM (pairNFU hNFU a b) c ∧ memM (pairNFU hNFU b c0) d := by
  rw [restrictedCompNFU, memM_nfuComp]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqPairBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  change (∃ a b c0 pab pbc vx : U, memM vx (singletonNFU hNFU x) ∧
    (memM a vx ∧ memM c0 vx) ∧
    (∀ w : U, memM w p ↔ w = a ∨ w = c0) ∧
    ((∀ w : U, memM w pab ↔ w = a ∨ w = b) ∧ memM pab c) ∧
    ((∀ w : U, memM w pbc ↔ w = b ∨ w = c0) ∧ memM pbc d)) ↔ _
  constructor
  · rintro ⟨a, b, c0, pab, pbc, vx, hvx, ⟨hax, hc0x⟩, hpac, ⟨hpab, habc⟩, ⟨hpbc, hbcd⟩⟩
    have hvxEq : vx = x := (memM_singletonNFU hNFU).mp hvx
    subst hvxEq
    have h1 : pab = pairNFU hNFU a b := eq_pairNFU_of_mem_iff hNFU hpab
    have h2 : pbc = pairNFU hNFU b c0 := eq_pairNFU_of_mem_iff hNFU hpbc
    exact ⟨a, c0, hax, hc0x, eq_pairNFU_of_mem_iff hNFU hpac, b, h1 ▸ habc, h2 ▸ hbcd⟩
  · rintro ⟨a, c0, hax, hc0x, rfl, b, habc, hbcd⟩
    exact ⟨a, b, c0, pairNFU hNFU a b, pairNFU hNFU b c0, x, (memM_singletonNFU hNFU).mpr rfl,
      ⟨hax, hc0x⟩, fun _ => memM_pairNFU hNFU, ⟨fun _ => memM_pairNFU hNFU, habc⟩,
      ⟨fun _ => memM_pairNFU hNFU, hbcd⟩⟩

/-- Intersecting subsets $\Pi(P) = \{\{a, b\} : a, b \in P \land \exists z, z \in a \land
z \in b\}$ in `IsNFUModel`. -/
noncomputable def intersectingSubsetsNFU {U : Type u} [Language.setTheory.Structure U]
    {emptySet : U} (hNFU : IsNFUModel U emptySet) (P : U) : U :=
  let body : Language.setTheory.BoundedFormula U 4 :=
    (((memBF (vInr (n := 4) 1) (vInl P)) ⊓ (memBF (vInr 2) (vInl P))) ⊓
        (eqPairBF (vInr 0) (vInr 1) (vInr 2))) ⊓
      ((memBF (vInr 3) (vInr 1)) ⊓ (memBF (vInr 3) (vInr 2)))
  nfuComp hNFU body.ex.ex.ex (fun _ => 2) ![2] (by
    simp only [body, isStratified_ex, isStratified_inf, isStratified_memBF, isStratified_eqPairBF,
      termLevel_var_inl, termLevel_var_inr]
    exact ⟨1, 1, 0, by decide⟩)

@[simp]
theorem memM_intersectingSubsetsNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {P p : U} :
    memM p (intersectingSubsetsNFU hNFU P) ↔
      ∃ a b : U, memM a P ∧ memM b P ∧ p = pairNFU hNFU a b ∧ ∃ z : U, memM z a ∧ memM z b := by
  rw [intersectingSubsetsNFU, memM_nfuComp]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqPairBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  change (∃ a b z : U,
    ((memM a P ∧ memM b P) ∧ ∀ w : U, memM w p ↔ w = a ∨ w = b) ∧ memM z a ∧ memM z b) ↔ _
  constructor
  · rintro ⟨a, b, z, ⟨⟨haP, hbP⟩, hpab⟩, hza, hzb⟩
    exact ⟨a, b, haP, hbP, eq_pairNFU_of_mem_iff hNFU hpab, z, hza, hzb⟩
  · rintro ⟨a, b, haP, hbP, rfl, z, hza, hzb⟩
    exact ⟨a, b, z, ⟨⟨haP, hbP⟩, fun _ => memM_pairNFU hNFU⟩, hza, hzb⟩

/-- The set of all sets $\mathrm{Set} = \{y : y = \emptyset \lor \exists z, z \in y\}$ in
`IsNFUModel` (`main.tex:162`). -/
noncomputable def nfuSetElementsNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) : U :=
  let φ : Language.setTheory.BoundedFormula U 1 :=
    ((vInr (n := 1) 0).bdEqual (vInl emptySet)) ⊔ (memBF (vInr (n := 2) 1) (vInr 0)).ex
  nfuComp hNFU φ (fun _ => 1) ![1] (by simp [φ])

@[simp]
theorem memM_nfuSetElementsNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {y : U} :
    memM y (nfuSetElementsNFU hNFU) ↔ IsNFUSet emptySet y := by
  rw [nfuSetElementsNFU, memM_nfuComp, isNFUSet_iff]
  simp [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex]

/-- The power set $\mathcal{P}(x) = \{y \in \mathrm{Set} : \forall z \in y, z \in x\}$ in
`IsNFUModel` (`main.tex:162`). -/
noncomputable def nfuPowersetNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (x : U) : U :=
  let isSetBF : Language.setTheory.BoundedFormula U 1 :=
    ((vInr (n := 1) 0).bdEqual (vInl emptySet)) ⊔ (memBF (vInr (n := 2) 1) (vInr 0)).ex
  let subBF : Language.setTheory.BoundedFormula U 1 :=
    ((memBF (vInr (n := 2) 1) (vInr 0)).imp (memBF (vInr 1) (vInl x))).all
  nfuComp hNFU (isSetBF ⊓ subBF) (fun _ => 1) ![1] (by
    simp only [isSetBF, subBF, isStratified_inf, isStratified_sup, isStratified_equal,
      isStratified_ex, isStratified_all, isStratified_imp, isStratified_memBF,
      termLevel_var_inl, termLevel_var_inr]
    exact ⟨⟨rfl, ⟨0, rfl⟩⟩, ⟨0, rfl, rfl⟩⟩)

@[simp]
theorem memM_nfuPowersetNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x y : U} :
    memM y (nfuPowersetNFU hNFU x) ↔ IsNFUSet emptySet y ∧ subsetM y x := by
  rw [nfuPowersetNFU, memM_nfuComp, isNFUSet_iff, subsetM_iff]
  simp [BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp]

/-- **Full Extensionality of $\mathcal{P}(x)$ (`main.tex:164`)**:
No two distinct elements of $\mathcal{P}(x)$ have the same members in $x$. -/
theorem nfuPowersetNFU_ext {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x a b : U}
    (ha : memM a (nfuPowersetNFU hNFU x)) (hb : memM b (nfuPowersetNFU hNFU x))
    (hab : ∀ z : U, memM z x → (memM z a ↔ memM z b)) : a = b := by
  obtain ⟨haSet, haSub⟩ := (memM_nfuPowersetNFU hNFU).mp ha
  obtain ⟨hbSet, hbSub⟩ := (memM_nfuPowersetNFU hNFU).mp hb
  exact nfuExt hNFU haSet hbSet fun z =>
    ⟨fun hza => (hab z ((subsetM_iff.mp haSub) z hza)).mp hza,
      fun hzb => (hab z ((subsetM_iff.mp hbSub) z hzb)).mpr hzb⟩

/-! ### Section 6.2: A proof of $\mathsf{NF}$ in $\mathsf{NFU}$ (`main.tex:160–165`) -/

/-- Internal Frege-cardinality bijection $G \in U$ (set of Kuratowski pairs) between $A$ and $B$
inside an `IsNFUModel U emptySet` (`main.tex:160, 164`). -/
def IsInternalBijectionNFU {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (A B G : U) : Prop :=
  (∀ q : U, memM q G → ∃ a b : U, memM a A ∧ memM b B ∧ q = kuratowskiPairNFU hNFU a b) ∧
  (∀ a : U, memM a A → ∃! b : U, memM b B ∧ memM (kuratowskiPairNFU hNFU a b) G) ∧
  (∀ b : U, memM b B → ∃! a : U, memM a A ∧ memM (kuratowskiPairNFU hNFU a b) G)

/-- Forward map $f : A \to B$ of an internal bijection $G$. -/
noncomputable def bijFwd {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B G : U}
    (hBij : IsInternalBijectionNFU hNFU A B G) (a : U) : U := by
  classical
  exact if h : memM a A then Classical.choose (hBij.2.1 a h).exists else emptySet

/-- Inverse map $g = f^{-1} : B \to A$ of an internal bijection $G$. -/
noncomputable def bijInv {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B G : U}
    (hBij : IsInternalBijectionNFU hNFU A B G) (b : U) : U := by
  classical
  exact if h : memM b B then Classical.choose (hBij.2.2 b h).exists else emptySet

theorem bijFwd_spec {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B G : U}
    (hBij : IsInternalBijectionNFU hNFU A B G) {a : U} (ha : memM a A) :
    memM (bijFwd hNFU hBij a) B ∧ memM (kuratowskiPairNFU hNFU a (bijFwd hNFU hBij a)) G := by
  classical
  unfold bijFwd
  rw [dite_eq_left_of_eq_true (eq_true ha)]
  exact Classical.choose_spec (hBij.2.1 a ha).exists

theorem bijInv_spec {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B G : U}
    (hBij : IsInternalBijectionNFU hNFU A B G) {b : U} (hb : memM b B) :
    memM (bijInv hNFU hBij b) A ∧ memM (kuratowskiPairNFU hNFU (bijInv hNFU hBij b) b) G := by
  classical
  unfold bijInv
  rw [dite_eq_left_of_eq_true (eq_true hb)]
  exact Classical.choose_spec (hBij.2.2 b hb).exists

theorem bijFwd_eq_iff {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B G : U}
    (hBij : IsInternalBijectionNFU hNFU A B G) {a b : U} (ha : memM a A) (hb : memM b B) :
    bijFwd hNFU hBij a = b ↔ memM (kuratowskiPairNFU hNFU a b) G := by
  constructor
  · rintro rfl
    exact (bijFwd_spec hNFU hBij ha).2
  · intro hG
    exact (hBij.2.1 a ha).unique (bijFwd_spec hNFU hBij ha) ⟨hb, hG⟩

theorem bijInv_eq_iff {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B G : U}
    (hBij : IsInternalBijectionNFU hNFU A B G) {a b : U} (ha : memM a A) (hb : memM b B) :
    bijInv hNFU hBij b = a ↔ memM (kuratowskiPairNFU hNFU a b) G := by
  constructor
  · rintro rfl
    exact (bijInv_spec hNFU hBij hb).2
  · intro hG
    exact (hBij.2.2 b hb).unique (bijInv_spec hNFU hBij hb) ⟨ha, hG⟩

theorem bijFwd_bijInv {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B G : U}
    (hBij : IsInternalBijectionNFU hNFU A B G) {b : U} (hb : memM b B) :
    bijFwd hNFU hBij (bijInv hNFU hBij b) = b :=
  (bijFwd_eq_iff hNFU hBij (bijInv_spec hNFU hBij hb).1 hb).mpr (bijInv_spec hNFU hBij hb).2

theorem bijInv_bijFwd {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {A B G : U}
    (hBij : IsInternalBijectionNFU hNFU A B G) {a : U} (ha : memM a A) :
    bijInv hNFU hBij (bijFwd hNFU hBij a) = a :=
  (bijInv_eq_iff hNFU hBij ha (bijFwd_spec hNFU hBij ha).1).mpr (bijFwd_spec hNFU hBij ha).2

/-- **Section 4 Axiom 1 (Restriction) proved in $\mathsf{NFU}$ (`main.tex:164`)**:
$g = f^{-1} : \mathcal{P}(x) \to x$. -/
theorem nfu_restriction_bijInv {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G)
    {s : U} (hs : memM s (nfuPowersetNFU hNFU x)) :
    memM (bijInv hNFU hBij s) x :=
  (bijInv_spec hNFU hBij hs).1

/-- **Section 4 Axiom 2 (Injectivity) proved in $\mathsf{NFU}$ (`main.tex:164`)**:
$g = f^{-1}$ is injective on $\mathcal{P}(x)$. -/
theorem nfu_injectivity_bijInv {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G) :
    InjectivityAxiomM (bijInv hNFU hBij) (nfuPowersetNFU hNFU x) := by
  rw [injectivityAxiomM_iff]
  intro a b ha hb hab
  have h1 := bijFwd_bijInv hNFU hBij ha
  have h2 := bijFwd_bijInv hNFU hBij hb
  rw [hab] at h1
  exact h1.symm.trans h2

/-- **Section 4 Axiom 3 (Upward) proved in $\mathsf{NFU}$ (`main.tex:164`)**:
Every internal bijection $f : x \to \mathcal{P}(x)$ satisfies the Upward axiom by Quine Stratified
Comprehension (all parameters shifted to level 3). -/
theorem nfu_upward_bijInv {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G) (S : U) :
    ∃ y : U, IsNFUSet emptySet y ∧ ∀ p : U, memM p y ↔
      ∃ z u : U, memM z (nfuPowersetNFU hNFU x) ∧ memM u (nfuPowersetNFU hNFU x) ∧
        p = pairNFU hNFU z u ∧
        memM (pairNFU hNFU (bijInv hNFU hBij z) (bijInv hNFU hBij u)) S := by
  let P2 := singletonNFU hNFU (singletonNFU hNFU (nfuPowersetNFU hNFU x))
  let S1 := singletonNFU hNFU S
  let body : Language.setTheory.BoundedFormula U 11 :=
    ((memBF (vInr (n := 11) 8) (vInl P2)) ⊓ (memBF (vInr 9) (vInr 8)) ⊓
        (memBF (vInr 10) (vInl S1))) ⊓
      (((memBF (vInr 1) (vInr 9)) ⊓ (memBF (vInr 2) (vInr 9)) ⊓
          (eqPairBF (vInr 0) (vInr 1) (vInr 2))) ⊓
        (((eqKuratowskiBF (vInr 5) (vInr 3) (vInr 1)) ⊓ (memBF (vInr 5) (vInl G))) ⊓
          ((eqKuratowskiBF (vInr 6) (vInr 4) (vInr 2)) ⊓ (memBF (vInr 6) (vInl G))) ⊓
          ((eqPairBF (vInr 7) (vInr 3) (vInr 4)) ⊓ (memBF (vInr 7) (vInr 10)))))
  have hStrat : IsStratified body.ex.ex.ex.ex.ex.ex.ex.ex.ex.ex (fun _ => 3) ![1] := by
    simp only [body, isStratified_ex, isStratified_inf, isStratified_memBF, isStratified_eqPairBF,
      isStratified_eqKuratowskiBF, termLevel_var_inl, termLevel_var_inr]
    exact ⟨0, 0, 0, 0, 2, 2, 1, 2, 1, 2, by decide⟩
  refine ⟨nfuComp hNFU _ (fun _ => 3) ![1] hStrat, isNFUSet_nfuComp hNFU _ _ _ _, fun p0 => ?_⟩
  rw [memM_nfuComp]
  simp only [body, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqPairBF, realize_eqKuratowskiBF hNFU, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    id_eq]
  change (∃ z u w1 w2 q1 q2 pw vP1 vP0 vS0 : U,
    ((memM vP1 P2 ∧ memM vP0 vP1) ∧ memM vS0 S1) ∧
    ((memM z vP0 ∧ memM u vP0) ∧ ∀ w : U, memM w p0 ↔ w = z ∨ w = u) ∧
    (((q1 = kuratowskiPairNFU hNFU w1 z ∧ memM q1 G) ∧
      (q2 = kuratowskiPairNFU hNFU w2 u ∧ memM q2 G)) ∧
      ((∀ w : U, memM w pw ↔ w = w1 ∨ w = w2) ∧ memM pw vS0))) ↔ _
  constructor
  · rintro ⟨z, u, w1, w2, q1, q2, pw, vP1, vP0, vS0, ⟨⟨hP1, hP0⟩, hS0⟩, ⟨⟨hzP, huP⟩, hpzu⟩,
      ⟨⟨⟨rfl, hq1G⟩, ⟨rfl, hq2G⟩⟩, ⟨hpw, hpwS⟩⟩⟩
    have hvP1 : vP1 = singletonNFU hNFU (nfuPowersetNFU hNFU x) := (memM_singletonNFU hNFU).mp hP1
    subst hvP1
    have hvP0 : vP0 = nfuPowersetNFU hNFU x := (memM_singletonNFU hNFU).mp hP0
    subst hvP0
    have hvS0 : vS0 = S := (memM_singletonNFU hNFU).mp hS0
    subst hvS0
    obtain ⟨a1, _, ha1, _, h1⟩ := hBij.1 _ hq1G
    obtain ⟨hw1a, _⟩ := kuratowskiPairNFU_inj hNFU h1
    obtain ⟨a2, _, ha2, _, h2⟩ := hBij.1 _ hq2G
    obtain ⟨hw2a, _⟩ := kuratowskiPairNFU_inj hNFU h2
    have hw1Eq : bijInv hNFU hBij z = w1 :=
      (bijInv_eq_iff hNFU hBij (hw1a ▸ ha1) hzP).mpr hq1G
    have hw2Eq : bijInv hNFU hBij u = w2 :=
      (bijInv_eq_iff hNFU hBij (hw2a ▸ ha2) huP).mpr hq2G
    have hpwEq : pw = pairNFU hNFU w1 w2 := eq_pairNFU_of_mem_iff hNFU hpw
    exact ⟨z, u, hzP, huP, eq_pairNFU_of_mem_iff hNFU hpzu,
      by rw [hw1Eq, hw2Eq, ← hpwEq]; exact hpwS⟩
  · rintro ⟨z, u, hzP, huP, rfl, hgzguS⟩
    exact ⟨z, u, bijInv hNFU hBij z, bijInv hNFU hBij u,
      kuratowskiPairNFU hNFU (bijInv hNFU hBij z) z,
      kuratowskiPairNFU hNFU (bijInv hNFU hBij u) u,
      pairNFU hNFU (bijInv hNFU hBij z) (bijInv hNFU hBij u),
      singletonNFU hNFU (nfuPowersetNFU hNFU x), nfuPowersetNFU hNFU x, S,
      ⟨⟨(memM_singletonNFU hNFU).mpr rfl, (memM_singletonNFU hNFU).mpr rfl⟩,
        (memM_singletonNFU hNFU).mpr rfl⟩,
      ⟨⟨hzP, huP⟩, fun _ => memM_pairNFU hNFU⟩,
      ⟨⟨⟨rfl, (bijInv_spec hNFU hBij hzP).2⟩, ⟨rfl, (bijInv_spec hNFU hBij huP).2⟩⟩,
        ⟨fun _ => memM_pairNFU hNFU, hgzguS⟩⟩⟩

/-- **Section 4 Axiom 4 (Downward) proved in $\mathsf{NFU}$ (`main.tex:164`)**:
Every internal bijection $f : x \to \mathcal{P}(x)$ satisfies the Downward axiom by Quine Stratified
Comprehension (all parameters shifted to level 3). -/
theorem nfu_downward_bijInv {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G) (S : U) :
    ∃ y : U, IsNFUSet emptySet y ∧ ∀ q : U, memM q y ↔
      ∃ z u : U, memM z (nfuPowersetNFU hNFU x) ∧ memM u (nfuPowersetNFU hNFU x) ∧
        q = pairNFU hNFU (bijInv hNFU hBij z) (bijInv hNFU hBij u) ∧
        memM (pairNFU hNFU z u) S := by
  let P2 := singletonNFU hNFU (singletonNFU hNFU (nfuPowersetNFU hNFU x))
  let S1 := singletonNFU hNFU S
  let body : Language.setTheory.BoundedFormula U 11 :=
    ((memBF (vInr (n := 11) 8) (vInl P2)) ⊓ (memBF (vInr 9) (vInr 8)) ⊓
        (memBF (vInr 10) (vInl S1))) ⊓
      (((memBF (vInr 1) (vInr 9)) ⊓ (memBF (vInr 2) (vInr 9)) ⊓
          (eqPairBF (vInr 0) (vInr 3) (vInr 4))) ⊓
        (((eqKuratowskiBF (vInr 5) (vInr 3) (vInr 1)) ⊓ (memBF (vInr 5) (vInl G))) ⊓
          ((eqKuratowskiBF (vInr 6) (vInr 4) (vInr 2)) ⊓ (memBF (vInr 6) (vInl G))) ⊓
          ((eqPairBF (vInr 7) (vInr 1) (vInr 2)) ⊓ (memBF (vInr 7) (vInr 10)))))
  have hStrat : IsStratified body.ex.ex.ex.ex.ex.ex.ex.ex.ex.ex (fun _ => 3) ![1] := by
    simp only [body, isStratified_ex, isStratified_inf, isStratified_memBF, isStratified_eqPairBF,
      isStratified_eqKuratowskiBF, termLevel_var_inl, termLevel_var_inr]
    exact ⟨0, 0, 0, 0, 2, 2, 1, 2, 1, 2, by decide⟩
  refine ⟨nfuComp hNFU _ (fun _ => 3) ![1] hStrat, isNFUSet_nfuComp hNFU _ _ _ _, fun q0 => ?_⟩
  rw [memM_nfuComp]
  simp only [body, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqPairBF, realize_eqKuratowskiBF hNFU, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    id_eq]
  change (∃ z u w1 w2 q1 q2 pzu vP1 vP0 vS0 : U,
    ((memM vP1 P2 ∧ memM vP0 vP1) ∧ memM vS0 S1) ∧
    ((memM z vP0 ∧ memM u vP0) ∧ ∀ w : U, memM w q0 ↔ w = w1 ∨ w = w2) ∧
    (((q1 = kuratowskiPairNFU hNFU w1 z ∧ memM q1 G) ∧
      (q2 = kuratowskiPairNFU hNFU w2 u ∧ memM q2 G)) ∧
      ((∀ w : U, memM w pzu ↔ w = z ∨ w = u) ∧ memM pzu vS0))) ↔ _
  constructor
  · rintro ⟨z, u, w1, w2, q1, q2, pzu, vP1, vP0, vS0, ⟨⟨hP1, hP0⟩, hS0⟩, ⟨⟨hzP, huP⟩, hqw⟩,
      ⟨⟨⟨rfl, hq1G⟩, ⟨rfl, hq2G⟩⟩, ⟨hpzu, hpzuS⟩⟩⟩
    have hvP1 : vP1 = singletonNFU hNFU (nfuPowersetNFU hNFU x) := (memM_singletonNFU hNFU).mp hP1
    subst hvP1
    have hvP0 : vP0 = nfuPowersetNFU hNFU x := (memM_singletonNFU hNFU).mp hP0
    subst hvP0
    have hvS0 : vS0 = S := (memM_singletonNFU hNFU).mp hS0
    subst hvS0
    obtain ⟨a1, _, ha1, _, h1⟩ := hBij.1 _ hq1G
    obtain ⟨hw1a, _⟩ := kuratowskiPairNFU_inj hNFU h1
    obtain ⟨a2, _, ha2, _, h2⟩ := hBij.1 _ hq2G
    obtain ⟨hw2a, _⟩ := kuratowskiPairNFU_inj hNFU h2
    have hw1Eq : bijInv hNFU hBij z = w1 :=
      (bijInv_eq_iff hNFU hBij (hw1a ▸ ha1) hzP).mpr hq1G
    have hw2Eq : bijInv hNFU hBij u = w2 :=
      (bijInv_eq_iff hNFU hBij (hw2a ▸ ha2) huP).mpr hq2G
    have hpzuEq : pzu = pairNFU hNFU z u := eq_pairNFU_of_mem_iff hNFU hpzu
    exact ⟨z, u, hzP, huP, by rw [hw1Eq, hw2Eq]; exact eq_pairNFU_of_mem_iff hNFU hqw,
      hpzuEq ▸ hpzuS⟩
  · rintro ⟨z, u, hzP, huP, rfl, hzuS⟩
    exact ⟨z, u, bijInv hNFU hBij z, bijInv hNFU hBij u,
      kuratowskiPairNFU hNFU (bijInv hNFU hBij z) z,
      kuratowskiPairNFU hNFU (bijInv hNFU hBij u) u,
      pairNFU hNFU z u,
      singletonNFU hNFU (nfuPowersetNFU hNFU x), nfuPowersetNFU hNFU x, S,
      ⟨⟨(memM_singletonNFU hNFU).mpr rfl, (memM_singletonNFU hNFU).mpr rfl⟩,
        (memM_singletonNFU hNFU).mpr rfl⟩,
      ⟨⟨hzP, huP⟩, fun _ => memM_pairNFU hNFU⟩,
      ⟨⟨⟨rfl, (bijInv_spec hNFU hBij hzP).2⟩, ⟨rfl, (bijInv_spec hNFU hBij huP).2⟩⟩,
        ⟨fun _ => memM_pairNFU hNFU, hzuS⟩⟩⟩

/-- Lemma 1 for $g = f^{-1}$ derived from `nfu_upward_bijInv` (`main.tex:136–138, 164`). -/
theorem nfu_lemma1_bijInv {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G) (S : U) :
    ∃ y : U, IsNFUSet emptySet y ∧ ∀ z : U, memM z y ↔
      memM z (nfuPowersetNFU hNFU x) ∧ memM (bijInv hNFU hBij z) S := by
  have hInj := injectivityAxiomM_iff.mp (nfu_injectivity_bijInv hNFU hBij)
  obtain ⟨T, _, hT⟩ := nfu_upward_bijInv hNFU hBij (singletonsNFU hNFU S)
  refine ⟨sUnionNFU hNFU T, isNFUSet_sUnionNFU hNFU T, fun z => ?_⟩
  rw [memM_sUnionNFU]
  constructor
  · rintro ⟨p, hzp, hpT⟩
    obtain ⟨a, b, haP, hbP, rfl, hgab⟩ := (hT p).mp hpT
    obtain ⟨w, hwS, hgw⟩ := (memM_singletonsNFU hNFU).mp hgab
    obtain ⟨hga, hgb⟩ := (pairNFU_eq_singletonNFU_iff hNFU).mp hgw
    have hab : a = b := hInj a b haP hbP (hga.trans hgb.symm)
    subst hab
    have hza : z = a := by simpa using (memM_pairNFU hNFU).mp hzp
    subst hza
    exact ⟨haP, hga ▸ hwS⟩
  · rintro ⟨hzP, hgzS⟩
    refine ⟨singletonNFU hNFU z, (memM_singletonNFU hNFU).mpr rfl, (hT _).mpr ?_⟩
    exact ⟨z, z, hzP, hzP, singletonNFU_def hNFU z,
      (memM_singletonsNFU hNFU).mpr ⟨bijInv hNFU hBij z, hgzS,
        (singletonNFU_def hNFU (bijInv hNFU hBij z)).symm⟩⟩

/-- Lemma 2 for $g = f^{-1}$ derived from `nfu_downward_bijInv` (`main.tex:141–143, 164`). -/
theorem nfu_lemma2_bijInv {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G)
    {S : U} (hSub : subsetM S (nfuPowersetNFU hNFU x)) :
    ∃ y : U, IsNFUSet emptySet y ∧
      ∀ w : U, memM w y ↔ ∃ z : U, memM z S ∧ bijInv hNFU hBij z = w := by
  obtain ⟨T, _, hT⟩ := nfu_downward_bijInv hNFU hBij (singletonsNFU hNFU S)
  refine ⟨sUnionNFU hNFU T, isNFUSet_sUnionNFU hNFU T, fun w => ?_⟩
  rw [memM_sUnionNFU]
  constructor
  · rintro ⟨q, hwq, hqT⟩
    obtain ⟨a, b, _, _, rfl, hab⟩ := (hT q).mp hqT
    obtain ⟨z, hzS, habz⟩ := (memM_singletonsNFU hNFU).mp hab
    obtain ⟨haz, hbz⟩ := (pairNFU_eq_singletonNFU_iff hNFU).mp habz
    rw [haz, hbz] at hwq
    have hwEq : w = bijInv hNFU hBij z := by simpa using (memM_pairNFU hNFU).mp hwq
    exact ⟨z, hzS, hwEq.symm⟩
  · rintro ⟨z, hzS, rfl⟩
    have hzP : memM z (nfuPowersetNFU hNFU x) := (subsetM_iff.mp hSub) z hzS
    refine ⟨singletonNFU hNFU (bijInv hNFU hBij z), (memM_singletonNFU hNFU).mpr rfl, (hT _).mpr ?_⟩
    exact ⟨z, z, hzP, hzP, singletonNFU_def hNFU (bijInv hNFU hBij z),
      (memM_singletonsNFU hNFU).mpr ⟨z, hzS, (singletonNFU_def hNFU z).symm⟩⟩

/-- **Extensionality of $(x, \in^f)$ (`main.tex:164–165`)**:
For any internal bijection $f : x \to \mathcal{P}(x)$ in `IsNFUModel U emptySet`, the structure
$(x, \in^f)$ satisfies full Extensionality. -/
theorem extensionalityAxiom_memFM_of_nfuBijection {U : Type u} [Language.setTheory.Structure U]
    {emptySet : U} (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G) :
    ExtensionalityAxiom {w | memM w x} (memFM (bijFwd hNFU hBij)) := by
  rw [extensionalityAxiom_iff]
  intro a ha b hb hab
  have hfa : memM (bijFwd hNFU hBij a) (nfuPowersetNFU hNFU x) := (bijFwd_spec hNFU hBij ha).1
  have hfb : memM (bijFwd hNFU hBij b) (nfuPowersetNFU hNFU x) := (bijFwd_spec hNFU hBij hb).1
  have hfeq : bijFwd hNFU hBij a = bijFwd hNFU hBij b :=
    nfuPowersetNFU_ext hNFU hfa hfb fun z hz => by simpa [memFM_iff] using hab z hz
  have h1 := bijInv_bijFwd hNFU hBij ha
  have h2 := bijInv_bijFwd hNFU hBij hb
  rw [hfeq] at h1
  exact h1.symm.trans h2

/-- Corollary: `Subrel (memFM (bijFwd hNFU hBij)) (memM · x)` is `Relation.IsExtensional`. -/
theorem isExtensional_subrel_memFM_of_nfuBijection {U : Type u} [Language.setTheory.Structure U]
    {emptySet : U} (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G) :
    Relation.IsExtensional (Subrel (memFM (bijFwd hNFU hBij)) (fun w => memM w x)) :=
  extensionalityAxiom_iff_isExtensional_subrel.mp
    (extensionalityAxiom_memFM_of_nfuBijection hNFU hBij)

/-- **$\mathsf{Fin.SF}$ in $(x, \in^f)$ (`main.tex:160–165`)**:
Proved directly from `IsNFUModel U emptySet` and an internal bijection $G : x \xrightarrow{\sim}
\mathcal{P}(x)$ with zero extra axioms. -/
theorem finSF_memFM_of_nfuBijection {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G) :
    FinSF {w | memM w x} (memFM (bijFwd hNFU hBij))
      (fun a b => bijInv hNFU hBij (pairNFU hNFU a b)) := by
  let f := bijFwd hNFU hBij
  let g := bijInv hNFU hBij
  let Px := nfuPowersetNFU hNFU x
  have hPairMem : ∀ {a b : U}, memM a x → memM b x → memM (pairNFU hNFU a b) Px := by
    intro a b ha hb
    refine (memM_nfuPowersetNFU hNFU).mpr
      ⟨isNFUSet_pairNFU hNFU a b, subsetM_iff.mpr fun z hz => ?_⟩
    rcases (memM_pairNFU hNFU).mp hz with rfl | rfl <;> assumption
  have hIsPair : ∀ a ∈ {w | memM w x}, ∀ b ∈ {w | memM w x},
      IsRelPair {w | memM w x} (memFM f) (g (pairNFU hNFU a b)) a b := by
    intro a ha b hb
    have hpP : memM (pairNFU hNFU a b) Px := hPairMem ha hb
    rw [isRelPair_iff]
    refine ⟨nfu_restriction_bijInv hNFU hBij hpP, fun z _ => ?_⟩
    change memFM (bijFwd hNFU hBij) z (bijInv hNFU hBij (pairNFU hNFU a b)) ↔ z = a ∨ z = b
    rw [memFM_iff, bijFwd_bijInv hNFU hBij hpP, memM_pairNFU]
  rw [finSF_iff]
  refine ⟨hIsPair, ?_, ?_, ?_, ?_, ?_⟩
  · -- Complements
    rw [complementsAxiom_iff]
    intro a _
    let c := sdiffNFU hNFU x (f a)
    have hcP : memM c Px :=
      (memM_nfuPowersetNFU hNFU).mpr
        ⟨isNFUSet_sdiffNFU hNFU x (f a),
          subsetM_iff.mpr fun z hz => ((memM_sdiffNFU hNFU).mp hz).1⟩
    refine ⟨g c, nfu_restriction_bijInv hNFU hBij hcP, fun z hz => ?_⟩
    change memFM (bijFwd hNFU hBij) z (bijInv hNFU hBij c) ↔ ¬ memFM f z a
    rw [memFM_iff, bijFwd_bijInv hNFU hBij hcP, memM_sdiffNFU, memFM_iff,
      and_iff_right (show memM z x from hz)]
  · -- Pairing
    rw [pairingAxiom_iff]
    intro a ha b hb
    obtain ⟨hp, hspec⟩ := isRelPair_iff.mp (hIsPair a ha b hb)
    exact ⟨g (pairNFU hNFU a b), hp, hspec⟩
  · -- Set Union
    rw [setUnionAxiom_iff]
    intro a _
    obtain ⟨k, _, hk⟩ := nfu_lemma1_bijInv hNFU hBij (f a)
    have hUkP : memM (sUnionNFU hNFU k) Px := by
      refine (memM_nfuPowersetNFU hNFU).mpr
        ⟨isNFUSet_sUnionNFU hNFU k, subsetM_iff.mpr fun z hz => ?_⟩
      obtain ⟨w, hzw, hwk⟩ := (memM_sUnionNFU hNFU).mp hz
      exact (subsetM_iff.mp ((memM_nfuPowersetNFU hNFU).mp ((hk w).mp hwk).1).2) z hzw
    refine ⟨g (sUnionNFU hNFU k), nfu_restriction_bijInv hNFU hBij hUkP, fun z _ => ?_⟩
    change memFM (bijFwd hNFU hBij) z (bijInv hNFU hBij (sUnionNFU hNFU k)) ↔ _
    rw [memFM_iff, bijFwd_bijInv hNFU hBij hUkP, memM_sUnionNFU]
    constructor
    · rintro ⟨s, hzs, hsk⟩
      obtain ⟨hsP, hgsfa⟩ := (hk s).mp hsk
      refine ⟨g s, nfu_restriction_bijInv hNFU hBij hsP, ?_, memFM_iff.mpr hgsfa⟩
      change memFM (bijFwd hNFU hBij) z (bijInv hNFU hBij s)
      rw [memFM_iff, bijFwd_bijInv hNFU hBij hsP]
      exact hzs
    · rintro ⟨w, hw, hzw, hwa⟩
      refine ⟨f w, memFM_iff.mp hzw, (hk (f w)).mpr ⟨(bijFwd_spec hNFU hBij hw).1, ?_⟩⟩
      change memM (bijInv hNFU hBij (bijFwd hNFU hBij w)) (f a)
      rw [bijInv_bijFwd hNFU hBij hw]
      exact memFM_iff.mp hwa
  · -- Unordered Composition
    rw [unorderedCompositionAxiom_iff]
    intro R _ S _
    obtain ⟨c, _, hc⟩ := nfu_lemma1_bijInv hNFU hBij (f R)
    obtain ⟨d, _, hd⟩ := nfu_lemma1_bijInv hNFU hBij (f S)
    let K := restrictedCompNFU hNFU x c d
    have hKSub : subsetM K Px := by
      rw [subsetM_iff]
      intro p hp
      obtain ⟨a, c0, hax, hc0x, rfl, _⟩ := (memM_restrictedCompNFU hNFU).mp hp
      exact hPairMem hax hc0x
    obtain ⟨gK, hgKSet, hgK⟩ := nfu_lemma2_bijInv hNFU hBij hKSub
    have hgKP : memM gK Px := by
      refine (memM_nfuPowersetNFU hNFU).mpr ⟨hgKSet, subsetM_iff.mpr fun w hw => ?_⟩
      obtain ⟨s, hsK, rfl⟩ := (hgK w).mp hw
      exact nfu_restriction_bijInv hNFU hBij ((subsetM_iff.mp hKSub) s hsK)
    refine ⟨g gK, nfu_restriction_bijInv hNFU hBij hgKP, fun p _ => ?_⟩
    change memFM (bijFwd hNFU hBij) p (bijInv hNFU hBij gK) ↔ _
    rw [memFM_iff, bijFwd_bijInv hNFU hBij hgKP, hgK p]
    constructor
    · rintro ⟨w, hwK, rfl⟩
      obtain ⟨a, c0, hax, hc0x, rfl, b, habc, hbcd⟩ := (memM_restrictedCompNFU hNFU).mp hwK
      obtain ⟨habP, habR⟩ := (hc (pairNFU hNFU a b)).mp habc
      obtain ⟨_, hbcS⟩ := (hd (pairNFU hNFU b c0)).mp hbcd
      have hbx : memM b x :=
        (subsetM_iff.mp ((memM_nfuPowersetNFU hNFU).mp habP).2) b
          ((memM_pairNFU hNFU).mpr (Or.inr rfl))
      exact ⟨a, hax, c0, hc0x, rfl, b, hbx, memFM_iff.mpr habR, memFM_iff.mpr hbcS⟩
    · rintro ⟨a, hax, c0, hc0x, rfl, b, hbx, habR, hbcS⟩
      exact ⟨pairNFU hNFU a c0, (memM_restrictedCompNFU hNFU).mpr ⟨a, c0, hax, hc0x, rfl, b,
        (hc _).mpr ⟨hPairMem hax hbx, memFM_iff.mp habR⟩,
        (hd _).mpr ⟨hPairMem hbx hc0x, memFM_iff.mp hbcS⟩⟩, rfl⟩
  · -- Unordered Intersection Relation Set
    rw [unorderedIntersectionAxiom_iff]
    let Pi0 := intersectingSubsetsNFU hNFU Px
    obtain ⟨K, _, hK⟩ := nfu_downward_bijInv hNFU hBij Pi0
    have hKSub : subsetM K Px := by
      rw [subsetM_iff]
      intro q hq
      obtain ⟨a, b, haP, hbP, rfl, _⟩ := (hK q).mp hq
      exact hPairMem (nfu_restriction_bijInv hNFU hBij haP) (nfu_restriction_bijInv hNFU hBij hbP)
    obtain ⟨gK, hgKSet, hgK⟩ := nfu_lemma2_bijInv hNFU hBij hKSub
    have hgKP : memM gK Px := by
      refine (memM_nfuPowersetNFU hNFU).mpr ⟨hgKSet, subsetM_iff.mpr fun w hw => ?_⟩
      obtain ⟨s, hsK, rfl⟩ := (hgK w).mp hw
      exact nfu_restriction_bijInv hNFU hBij ((subsetM_iff.mp hKSub) s hsK)
    refine ⟨g gK, nfu_restriction_bijInv hNFU hBij hgKP, fun p _ => ?_⟩
    change memFM (bijFwd hNFU hBij) p (bijInv hNFU hBij gK) ↔ _
    rw [memFM_iff, bijFwd_bijInv hNFU hBij hgKP, hgK p]
    constructor
    · rintro ⟨w, hwK, rfl⟩
      obtain ⟨a, b, haP, hbP, rfl, habPi⟩ := (hK w).mp hwK
      obtain ⟨_, _, _, _, habEq, z, hza', hzb'⟩ := (memM_intersectingSubsetsNFU hNFU).mp habPi
      have hmem : ∀ u : U, memM u (pairNFU hNFU a b) → memM z u := by
        intro u hu
        rw [habEq] at hu
        rcases (memM_pairNFU hNFU).mp hu with rfl | rfl <;> assumption
      have hza : memM z a := hmem a ((memM_pairNFU hNFU).mpr (Or.inl rfl))
      have hzb : memM z b := hmem b ((memM_pairNFU hNFU).mpr (Or.inr rfl))
      have hzx : memM z x := (subsetM_iff.mp ((memM_nfuPowersetNFU hNFU).mp haP).2) z hza
      refine ⟨g a, nfu_restriction_bijInv hNFU hBij haP,
        g b, nfu_restriction_bijInv hNFU hBij hbP, rfl, z, hzx, ?_, ?_⟩
      · change memFM (bijFwd hNFU hBij) z (bijInv hNFU hBij a)
        rw [memFM_iff, bijFwd_bijInv hNFU hBij haP]; exact hza
      · change memFM (bijFwd hNFU hBij) z (bijInv hNFU hBij b)
        rw [memFM_iff, bijFwd_bijInv hNFU hBij hbP]; exact hzb
    · rintro ⟨a, hax, b, hbx, rfl, z, _, hza, hzb⟩
      have hfaP : memM (f a) Px := (bijFwd_spec hNFU hBij hax).1
      have hfbP : memM (f b) Px := (bijFwd_spec hNFU hBij hbx).1
      refine ⟨pairNFU hNFU a b, (hK _).mpr ⟨f a, f b, hfaP, hfbP, ?_, ?_⟩, rfl⟩
      · change pairNFU hNFU a b =
          pairNFU hNFU (bijInv hNFU hBij (bijFwd hNFU hBij a))
            (bijInv hNFU hBij (bijFwd hNFU hBij b))
        rw [bijInv_bijFwd hNFU hBij hax, bijInv_bijFwd hNFU hBij hbx]
      · exact (memM_intersectingSubsetsNFU hNFU).mpr
          ⟨f a, f b, hfaP, hfbP, rfl, z, memFM_iff.mp hza, memFM_iff.mp hzb⟩

/-- **Main Theorem of Section 6 (`main.tex:160–165`)**:
In any model of $\mathsf{NFU}$ (`IsNFUModel U emptySet`), if $\exists x : |\mathcal{P}(x)| = |x|$
(witnessed by an internal Kuratowski-pair bijection $G \in U$ between $x$ and $\mathcal{P}(x)$),
then $(x, \in^f)$ models full $\mathsf{NF}$ (`NFAxioms`). -/
theorem nfAxioms_memFM_of_nfuBijection {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) {x G : U}
    (hBij : IsInternalBijectionNFU hNFU x (nfuPowersetNFU hNFU x) G) :
    NFAxioms {w | memM w x} (memFM (bijFwd hNFU hBij))
      (fun a b => bijInv hNFU hBij (pairNFU hNFU a b)) :=
  nfAxioms_iff.mpr
    ⟨extensionalityAxiom_memFM_of_nfuBijection hNFU hBij,
      finSF_memFM_of_nfuBijection hNFU hBij⟩

/-! ### Section 6.3: $\mathrm{Ur}$ is not necessarily of empty objects (`main.tex:167–170`) -/

/-- The surjection $f : U \to \mathrm{Set}$ (`main.tex:169`) fixing every element of
`IsNFUSet emptySet` and mapping every urelement to a fixed set `x0`. -/
noncomputable def urRecodingM {U : Type u} [Language.setTheory.Structure U]
    (emptySet x0 y : U) : U := by
  classical
  exact if IsNFUSet emptySet y then y else x0

theorem urRecodingM_of_isNFUSet {U : Type u} [Language.setTheory.Structure U]
    {emptySet x0 y : U} (hy : IsNFUSet emptySet y) :
    urRecodingM emptySet x0 y = y := by
  classical
  unfold urRecodingM
  split_ifs
  rfl

theorem urRecodingM_of_not_isNFUSet {U : Type u} [Language.setTheory.Structure U]
    {emptySet x0 y : U} (hy : ¬ IsNFUSet emptySet y) :
    urRecodingM emptySet x0 y = x0 := by
  classical
  unfold urRecodingM
  split_ifs
  rfl

/-- `urRecodingM emptySet x0` surjects $U$ onto $\mathrm{Set} = \{y : \mathrm{IsNFUSet}\
\emptyset\ y\}$ (`main.tex:169`). -/
theorem urRecodingM_surjective_isNFUSet {U : Type u} [Language.setTheory.Structure U]
    {emptySet x0 : U} (hx0 : IsNFUSet emptySet x0) :
    Set.range (urRecodingM emptySet x0) = {y : U | IsNFUSet emptySet y} := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    change IsNFUSet emptySet (urRecodingM emptySet x0 w)
    by_cases hw : IsNFUSet emptySet w
    · rw [urRecodingM_of_isNFUSet hw]; exact hw
    · rw [urRecodingM_of_not_isNFUSet hw]; exact hx0
  · intro hy
    exact ⟨y, urRecodingM_of_isNFUSet hy⟩

/-- **All urelements are co-extensional to $x_0$ (`main.tex:169–170`)**:
For every urelement `u` (`¬ IsNFUSet emptySet u`) and fixed set `x0`, `u` has the exact same
$\in^f$-members as `x0`. -/
theorem memFM_urRecodingM_urelement_coextensional {U : Type u} [Language.setTheory.Structure U]
    {emptySet x0 u z : U} (hx0 : IsNFUSet emptySet x0) (hu : ¬ IsNFUSet emptySet u) :
    (memFM (urRecodingM emptySet x0) z u ↔ memM z x0) ∧
      (memFM (urRecodingM emptySet x0) z u ↔ memFM (urRecodingM emptySet x0) z x0) := by
  have h1 : memFM (urRecodingM emptySet x0) z u ↔ memM z x0 := by
    rw [memFM_iff, urRecodingM_of_not_isNFUSet hu]
  have h2 : memFM (urRecodingM emptySet x0) z x0 ↔ memM z x0 := by
    rw [memFM_iff, urRecodingM_of_isNFUSet hx0]
  exact ⟨h1, h1.trans h2.symm⟩

/-- **Interpretation of $\mathsf{NFU}$ with urelements co-extensional to $x_0$
(`main.tex:167–170`)**:
In any `IsNFUModel U emptySet` with a fixed element `x0 : U`, the recoded structure
`(U, IsNFUSet emptySet, memFM (urRecodingM emptySet x0))` satisfies full `NFUAxioms`
(Set-Extensionality + all five axioms of $\mathsf{Fin.SF}$). -/
theorem nfuAxioms_memFM_urRecodingM {U : Type u} [Language.setTheory.Structure U] {emptySet : U}
    (hNFU : IsNFUModel U emptySet) (x0 : U) :
    NFUAxioms (Set.univ : Set U) {y : U | IsNFUSet emptySet y}
      (memFM (urRecodingM emptySet x0)) (pairNFU hNFU) := by
  let f := urRecodingM emptySet x0
  have hPair : ∀ a ∈ (Set.univ : Set U), ∀ b ∈ (Set.univ : Set U),
      IsRelPair (Set.univ : Set U) (memFM f) (pairNFU hNFU a b) a b := by
    intro a _ b _
    rw [isRelPair_iff]
    refine ⟨trivial, fun z _ => ?_⟩
    change memFM (urRecodingM emptySet x0) z (pairNFU hNFU a b) ↔ z = a ∨ z = b
    rw [memFM_iff, urRecodingM_of_isNFUSet (isNFUSet_pairNFU hNFU a b), memM_pairNFU]
  rw [nfuAxioms_iff]
  refine ⟨Set.subset_univ _, ?_, finSF_iff.mpr ⟨hPair, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- Set-Extensionality on IsNFUSet emptySet
    rw [nfuSetExtensionalityAxiom_iff]
    intro a ha b hb hab
    exact nfuExt hNFU ha hb fun z => by
      have h := hab z trivial
      rwa [memFM_iff, memFM_iff, urRecodingM_of_isNFUSet ha, urRecodingM_of_isNFUSet hb] at h
  · -- Complements
    rw [complementsAxiom_iff]
    intro a _
    let φ : Language.setTheory.BoundedFormula U 1 :=
      (memBF (vInr (n := 1) 0) (vInl (f a))).not
    let c := nfuComp hNFU φ (fun _ => 1) ![0] (by simp [φ])
    refine ⟨c, trivial, fun w _ => ?_⟩
    rw [memFM_iff, urRecodingM_of_isNFUSet (isNFUSet_nfuComp hNFU _ _ _ _), memM_nfuComp]
    simp [φ, BoundedFormula.realize_not, memFM_iff, f]
  · -- Pairing
    rw [pairingAxiom_iff]
    intro a ha b hb
    obtain ⟨hp, hspec⟩ := isRelPair_iff.mp (hPair a ha b hb)
    exact ⟨pairNFU hNFU a b, hp, hspec⟩
  · -- Set Union
    rw [setUnionAxiom_iff]
    intro w _
    let sEmpty := singletonNFU hNFU emptySet
    let sX0 := singletonNFU hNFU x0
    let isSetV : Language.setTheory.BoundedFormula U 2 :=
      (memBF (vInr (n := 2) 1) (vInl sEmpty)) ⊔ (memBF (vInr (n := 3) 2) (vInr 1)).ex
    let memX0 : Language.setTheory.BoundedFormula U 2 :=
      ((memBF (vInr (n := 3) 2) (vInl sX0)) ⊓ (memBF (vInr 0) (vInr 2))).ex
    let body : Language.setTheory.BoundedFormula U 2 :=
      (memBF (vInr (n := 2) 1) (vInl (f w))) ⊓
        ((isSetV ⊓ (memBF (vInr 0) (vInr 1))) ⊔ (isSetV.not ⊓ memX0))
    have hStrat : IsStratified body.ex (fun _ => 2) ![0] := by
      simp only [body, isSetV, memX0, isStratified_ex, isStratified_inf, isStratified_sup,
        isStratified_not, isStratified_memBF, termLevel_var_inl, termLevel_var_inr]
      exact ⟨1, rfl, ⟨⟨rfl, ⟨0, rfl⟩⟩, rfl⟩, ⟨⟨rfl, ⟨0, rfl⟩⟩, ⟨1, rfl, rfl⟩⟩⟩
    let u := nfuComp hNFU body.ex (fun _ => 2) ![0] hStrat
    refine ⟨u, trivial, fun z0 _ => ?_⟩
    rw [memFM_iff, urRecodingM_of_isNFUSet (isNFUSet_nfuComp hNFU _ _ _ _), memM_nfuComp]
    simp only [body, isSetV, memX0, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, BoundedFormula.realize_not, realize_memBF, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, id_eq]
    change (∃ v0 : U, memM v0 (f w) ∧
      (((memM v0 sEmpty ∨ ∃ t0 : U, memM t0 v0) ∧ memM z0 v0) ∨
        (¬ (memM v0 sEmpty ∨ ∃ t0 : U, memM t0 v0) ∧ ∃ x' : U, memM x' sX0 ∧ memM z0 x'))) ↔ _
    refine exists_congr fun v0 => ?_
    have his : (memM v0 sEmpty ∨ ∃ t0 : U, memM t0 v0) ↔ IsNFUSet emptySet v0 := by
      rw [isNFUSet_iff, memM_singletonNFU]
    have hx' : (∃ x' : U, memM x' sX0 ∧ memM z0 x') ↔ memM z0 x0 := by
      constructor
      · rintro ⟨x', hx', hzx'⟩; rwa [(memM_singletonNFU hNFU).mp hx'] at hzx'
      · intro hzx0; exact ⟨x0, (memM_singletonNFU hNFU).mpr rfl, hzx0⟩
    rw [his, hx']
    constructor
    · rintro ⟨hv0, (⟨hvSet, hzv0⟩ | ⟨hvNot, hzx0⟩)⟩
      · exact ⟨trivial, memFM_iff.mpr (by rw [urRecodingM_of_isNFUSet hvSet]; exact hzv0),
          memFM_iff.mpr hv0⟩
      · exact ⟨trivial, memFM_iff.mpr (by rw [urRecodingM_of_not_isNFUSet hvNot]; exact hzx0),
          memFM_iff.mpr hv0⟩
    · rintro ⟨_, hzv0, hv0w⟩
      refine ⟨memFM_iff.mp hv0w, ?_⟩
      rw [memFM_iff] at hzv0
      by_cases hvSet : IsNFUSet emptySet v0
      · left; exact ⟨hvSet, by rwa [urRecodingM_of_isNFUSet hvSet] at hzv0⟩
      · right; exact ⟨hvSet, by rwa [urRecodingM_of_not_isNFUSet hvSet] at hzv0⟩
  · -- Unordered Composition
    rw [unorderedCompositionAxiom_iff]
    intro R _ S _
    let body : Language.setTheory.BoundedFormula U 6 :=
      (eqPairBF (vInr (n := 6) 0) (vInr 1) (vInr 3)) ⊓
        (((eqPairBF (vInr 4) (vInr 1) (vInr 2)) ⊓ (memBF (vInr 4) (vInl (f R)))) ⊓
          ((eqPairBF (vInr 5) (vInr 2) (vInr 3)) ⊓ (memBF (vInr 5) (vInl (f S)))))
    have hStrat : IsStratified body.ex.ex.ex.ex.ex (fun _ => 2) ![1] := by
      simp only [body, isStratified_ex, isStratified_inf, isStratified_memBF, isStratified_eqPairBF,
        termLevel_var_inl, termLevel_var_inr]
      exact ⟨0, 0, 0, 1, 1, by decide⟩
    let T := nfuComp hNFU body.ex.ex.ex.ex.ex (fun _ => 2) ![1] hStrat
    refine ⟨T, trivial, fun p0 _ => ?_⟩
    rw [memFM_iff, urRecodingM_of_isNFUSet (isNFUSet_nfuComp hNFU _ _ _ _), memM_nfuComp]
    simp only [body, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
      realize_eqPairBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
    change (∃ a b c0 pab pbc : U,
      (∀ w : U, memM w p0 ↔ w = a ∨ w = c0) ∧
      ((∀ w : U, memM w pab ↔ w = a ∨ w = b) ∧ memM pab (f R)) ∧
      ((∀ w : U, memM w pbc ↔ w = b ∨ w = c0) ∧ memM pbc (f S))) ↔ _
    constructor
    · rintro ⟨a, b, c0, pab, pbc, hpac, ⟨hpab, habR⟩, ⟨hpbc, hbcS⟩⟩
      have h1 : pab = pairNFU hNFU a b := eq_pairNFU_of_mem_iff hNFU hpab
      have h2 : pbc = pairNFU hNFU b c0 := eq_pairNFU_of_mem_iff hNFU hpbc
      exact ⟨a, trivial, c0, trivial, eq_pairNFU_of_mem_iff hNFU hpac, b, trivial,
        memFM_iff.mpr (h1 ▸ habR), memFM_iff.mpr (h2 ▸ hbcS)⟩
    · rintro ⟨a, _, c0, _, rfl, b, _, habR, hbcS⟩
      exact ⟨a, b, c0, pairNFU hNFU a b, pairNFU hNFU b c0, fun _ => memM_pairNFU hNFU,
        ⟨fun _ => memM_pairNFU hNFU, memFM_iff.mp habR⟩,
        ⟨fun _ => memM_pairNFU hNFU, memFM_iff.mp hbcS⟩⟩
  · -- Unordered Intersection Relation Set
    rw [unorderedIntersectionAxiom_iff]
    let isSetA : Language.setTheory.BoundedFormula U 4 :=
      ((vInr (n := 4) 1).bdEqual (vInl emptySet)) ⊔ (memBF (vInr (n := 5) 4) (vInr 1)).ex
    let isSetB : Language.setTheory.BoundedFormula U 4 :=
      ((vInr (n := 4) 2).bdEqual (vInl emptySet)) ⊔ (memBF (vInr (n := 5) 4) (vInr 2)).ex
    let memFA : Language.setTheory.BoundedFormula U 4 :=
      (isSetA ⊓ (memBF (vInr 3) (vInr 1))) ⊔ (isSetA.not ⊓ (memBF (vInr 3) (vInl x0)))
    let memFB : Language.setTheory.BoundedFormula U 4 :=
      (isSetB ⊓ (memBF (vInr 3) (vInr 2))) ⊔ (isSetB.not ⊓ (memBF (vInr 3) (vInl x0)))
    let body : Language.setTheory.BoundedFormula U 4 :=
      (eqPairBF (vInr (n := 4) 0) (vInr 1) (vInr 2)) ⊓ (memFA ⊓ memFB)
    have hStrat : IsStratified body.ex.ex.ex (fun _ => 1) ![2] := by
      simp only [body, memFA, memFB, isSetA, isSetB, isStratified_ex, isStratified_inf,
        isStratified_sup, isStratified_not, isStratified_equal, isStratified_memBF,
        isStratified_eqPairBF, termLevel_var_inl, termLevel_var_inr]
      exact ⟨1, 1, 0, ⟨rfl, rfl⟩,
        ⟨⟨⟨rfl, ⟨0, rfl⟩⟩, rfl⟩, ⟨⟨rfl, ⟨0, rfl⟩⟩, rfl⟩⟩,
        ⟨⟨⟨rfl, ⟨0, rfl⟩⟩, rfl⟩, ⟨⟨rfl, ⟨0, rfl⟩⟩, rfl⟩⟩⟩
    let PiSet := nfuComp hNFU body.ex.ex.ex (fun _ => 1) ![2] hStrat
    refine ⟨PiSet, trivial, fun p0 _ => ?_⟩
    rw [memFM_iff, urRecodingM_of_isNFUSet (isNFUSet_nfuComp hNFU _ _ _ _), memM_nfuComp]
    simp only [body, memFA, memFB, isSetA, isSetB, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_memBF, realize_eqPairBF, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, id_eq]
    change (∃ a b z : U,
      (∀ w : U, memM w p0 ↔ w = a ∨ w = b) ∧
      (((a = emptySet ∨ ∃ t0 : U, memM t0 a) ∧ memM z a) ∨
        (¬ (a = emptySet ∨ ∃ t0 : U, memM t0 a) ∧ memM z x0)) ∧
      (((b = emptySet ∨ ∃ t0 : U, memM t0 b) ∧ memM z b) ∨
        (¬ (b = emptySet ∨ ∃ t0 : U, memM t0 b) ∧ memM z x0))) ↔ _
    have hmemF : ∀ u z : U,
        (((u = emptySet ∨ ∃ t0 : U, memM t0 u) ∧ memM z u) ∨
          (¬ (u = emptySet ∨ ∃ t0 : U, memM t0 u) ∧ memM z x0)) ↔ memFM f z u := by
      intro u z
      rw [← isNFUSet_iff, memFM_iff]
      by_cases hu : IsNFUSet emptySet u
      · rw [show f u = u from urRecodingM_of_isNFUSet hu]
        exact ⟨fun h => h.elim And.right (fun h' => False.elim (h'.1 hu)),
          fun h => Or.inl ⟨hu, h⟩⟩
      · rw [show f u = x0 from urRecodingM_of_not_isNFUSet hu]
        exact ⟨fun h => h.elim (fun h' => False.elim (hu h'.1)) And.right,
          fun h => Or.inr ⟨hu, h⟩⟩
    constructor
    · rintro ⟨a, b, z, hpab, hza, hzb⟩
      exact ⟨a, trivial, b, trivial, eq_pairNFU_of_mem_iff hNFU hpab, z, trivial,
        (hmemF a z).mp hza, (hmemF b z).mp hzb⟩
    · rintro ⟨a, _, b, _, rfl, z, _, hza, hzb⟩
      exact ⟨a, b, z, fun _ => memM_pairNFU hNFU, (hmemF a z).mpr hza, (hmemF b z).mpr hzb⟩

/-! ### Section 6.4: Concrete unconditional non-vacuity witnesses on `ZFSet.{u}` -/

/-- **Unconditional non-vacuity witness for Section 4 (`main.tex:151`)**:
In `(ZFSet.{u}, isZermeloModel_zfSet)` at the limit stage `V_ ω` with `j = Language.Equiv.refl`,
`swapZeroOneM isZermeloModel_zfSet` satisfies `InjectivityAxiomM`, `UpwardAxiomM`, and
`DownwardAxiomM`, yet fails to preserve `memM` on `powersetM isZermeloModel_zfSet (V_ ω)`. -/
theorem nonvacuity_swapZeroOneM_not_automorphism :
    let hM := isZermeloModel_zfSet.{u}
    let Vω := ZFSet.vonNeumann Ordinal.omega0
    let j : ZFSet.{u} ≃[Language.setTheory] ZFSet.{u} := Language.Equiv.refl _ _
    IsLimitStageM hM Vω ∧
    InjectivityAxiomM (j ∘ swapZeroOneM hM) (powersetM hM Vω) ∧
    UpwardAxiomM hM Vω (j ∘ swapZeroOneM hM) ∧
    DownwardAxiomM hM Vω (j ∘ swapZeroOneM hM) ∧
    ¬ (∀ x y : ZFSet.{u}, memM x (powersetM hM Vω) → memM y (powersetM hM Vω) →
        (memM x y ↔ memM ((j ∘ swapZeroOneM hM) x) ((j ∘ swapZeroOneM hM) y))) := by
  intro hM Vω j
  have hLim : IsLimitStageM hM Vω := isLimitStageM_vonNeumann Ordinal.isSuccLimit_omega0
  refine ⟨hLim, ?_, ?_, ?_, not_automorphism_comp_swapZeroOneM hM j hLim⟩
  · rw [injectivityAxiomM_iff]
    intro x _ y _ hxy
    exact swapZeroOneM_injective hM hxy
  · rw [upwardAxiomM_iff]
    intro x hxSub
    obtain ⟨y0, hy0⟩ := (upwardAxiomM_iff.mp (upwardAxiomM_of_equiv hM Vω j)) x hxSub
    refine ⟨swapPairImageM hM (powersetM hM Vω) y0, fun p => ?_⟩
    rw [memM_swapPairImageM]
    constructor
    · rintro ⟨a, b, ha, hb, rfl, hab⟩
      obtain ⟨z, u, hz, hu, hEq, hzx⟩ := (hy0 (pairM hM a b)).mp hab
      have hInv := swapZeroOneM_mem_powersetM_iff hLim
      refine ⟨swapZeroOneM hM a, swapZeroOneM hM b, (hInv a).mpr ha, (hInv b).mpr hb, rfl, ?_⟩
      change memM (pairM hM (swapZeroOneM hM (swapZeroOneM hM a))
        (swapZeroOneM hM (swapZeroOneM hM b))) x
      rw [swapZeroOneM_involutive, swapZeroOneM_involutive, hEq]
      exact hzx
    · rintro ⟨z, u, hz, hu, rfl, hzx⟩
      have hInv := swapZeroOneM_mem_powersetM_iff hLim
      refine ⟨swapZeroOneM hM z, swapZeroOneM hM u, (hInv z).mpr hz, (hInv u).mpr hu,
        by simp, (hy0 _).mpr ⟨swapZeroOneM hM z, swapZeroOneM hM u,
          (hInv z).mpr hz, (hInv u).mpr hu, rfl, hzx⟩⟩
  · rw [downwardAxiomM_iff]
    intro x _
    refine ⟨swapPairImageM hM (powersetM hM Vω) x, fun q => ?_⟩
    rw [memM_swapPairImageM]
    rfl

/-- **Unconditional non-vacuity witness for Section 6 (`main.tex:167–170`)**:
For the fixed non-empty set $x_0 = \{\emptyset\} \in \mathsf{ZFSet}$ and a non-set urelement
marker on `ZFSet.{u}`, recoding non-set elements to $x_0$ makes every such element co-extensional
with $x_0$ and non-empty ($\emptyset \in^f u$). -/
theorem nonvacuity_urRecoding_nonempty_urelements :
    let e0 : ZFSet.{u} := ∅
    let x0 : ZFSet.{u} := {e0}
    let u : ZFSet.{u} := {x0}
    ∃ f : ZFSet.{u} → ZFSet.{u},
      (∀ y, (y = e0 ∨ y = x0) → f y = y) ∧
      (∀ y, ¬ (y = e0 ∨ y = x0) → f y = x0) ∧
      u ≠ e0 ∧ u ≠ x0 ∧
      (∀ z : ZFSet.{u}, memFM f z u ↔ memFM f z x0) ∧
      memFM f e0 u := by
  classical
  intro e0 x0 u
  let f : ZFSet.{u} → ZFSet.{u} := fun y => if y = e0 ∨ y = x0 then y else x0
  have hx0_ne_e0 : x0 ≠ e0 := by
    intro h
    have hmem : e0 ∈ x0 := ZFSet.mem_singleton.mpr rfl
    rw [h] at hmem
    exact ZFSet.notMem_empty e0 hmem
  have hu_ne_e0 : u ≠ e0 := by
    intro h
    have hmem : x0 ∈ u := ZFSet.mem_singleton.mpr rfl
    rw [h] at hmem
    exact ZFSet.notMem_empty x0 hmem
  have hu_ne_x0 : u ≠ x0 := by
    intro h
    have hx0_mem : x0 ∈ x0 := by
      have hmem : x0 ∈ u := ZFSet.mem_singleton.mpr rfl
      rwa [h] at hmem
    exact hx0_ne_e0 (ZFSet.mem_singleton.mp hx0_mem)
  refine ⟨f, fun y hy => by simp [f, hy], fun y hy => by simp [f, hy],
    hu_ne_e0, hu_ne_x0, fun z => ?_, ?_⟩
  · simp [f, memFM_iff, hu_ne_e0, hu_ne_x0]
  · simp [f, memFM_iff, hu_ne_e0, hu_ne_x0, memM_zfSet_iff, x0]

end Papers.arxiv_2107_11888
