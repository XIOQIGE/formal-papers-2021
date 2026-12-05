module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alrubyli, Yazeed, "Natural Deduction
   Calculus for First-Order Logic", arXiv:2108.06015 (v1), https://arxiv.org/abs/2108.06015.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06015.HenkinExtension

/-!
# Natural Deduction Calculus for First-Order Logic: The Iterated Henkin Tower

This module formalizes Lemma 3.4 of Section 3.2 (Completeness) of Yazeed Alrubyli,
*Natural Deduction Calculus for First-Order Logic* (`arXiv:2108.06015v1`), constructing the
iterated Henkin tower $T_0 := \mathrm{Th}(T)$, $T_{n+1} := (T_n)^*$, and
$T_\omega := \bigcup_{n \ge 0} T_n$ in languages $L_0 \subseteq L_1 \subseteq \dots \subseteq
L_\omega$ and proving all four parts (i)–(iv) purely syntactically from Lemma 3.3:

## Main declarations

- **Iterated stage languages and theories**: `StageConst`, `StageLanguage`, `baseToStageLHom`,
  `starToStageSucc`, `stageStepLHom`, `stageEmbLHom`, `stageTheory`.
- **Limit language and union theory**: `OmegaConst`, `OmegaLanguage`, `toOmegaConst`,
  `stageToOmegaLHom`, `baseToOmegaLHom`, `omegaWitnessConstant`, `omegaTheory`.
- **Lemma 3.4(i)**: `isConservativeExtension_stageTheory` ($T_n$ is conservative over $T$ for
  every $n \ge 0$, proved by induction on $n$ via Lemma 3.3).
- **Lemma 3.4(ii)**: `isDeductivelyClosedTheory_omegaTheory` ($T_\omega$ is deductively closed).
- **Lemma 3.4(iii)**: `isHenkinTheory_omegaTheory` ($T_\omega$ is a Henkin theory).
- **Lemma 3.4(iv)**: `isConservativeExtension_omegaTheory` ($T_\omega$ is conservative over $T$)
  and `preimage_omegaTheory_eq` ($T_\omega \cap L = T$ for deductively closed $T$).

## Source correspondence

- `10593301.tex` (`arXiv:2108.06015v1`):
  - Section 3.2, Lemma 3.4 (lines 893–904): `StageConst`, `StageLanguage`, `stageTheory`,
    `OmegaConst`, `OmegaLanguage`, `omegaTheory`, `isConservativeExtension_stageTheory`,
    `isDeductivelyClosedTheory_omegaTheory`, `isHenkinTheory_omegaTheory`,
    `isConservativeExtension_omegaTheory`, `preimage_omegaTheory_eq`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2108_06015

open FirstOrder FirstOrder.Language

section Lemma3_4

variable {L : Language.{u, v}}

/-- Witness constants present at finite stage $n$ of the iterated Henkin extension $L_n$:
$L_0 = L$, and $L_{n+1} = (L_n)^*$ adds a constant for each 1-variable formula of $L_n$. -/
def StageConst (L : Language.{u, v}) : ℕ → Type (max u v)
  | 0 => PEmpty
  | n + 1 => StageConst L n ⊕ (L[[StageConst L n]]).BoundedFormula Empty 1

/-- The stage-$n$ language $L_n = L[[\mathrm{StageConst}(L, n)]]$. -/
abbrev StageLanguage (L : Language.{u, v}) (n : ℕ) : Language.{max u v, v} :=
  L[[StageConst L n]]

/-- Canonical embedding $L \to^{\mathrm{L}} L_n$. -/
abbrev baseToStageLHom (L : Language.{u, v}) (n : ℕ) : L →ᴸ StageLanguage L n :=
  L.lhomWithConstants (StageConst L n)

/-- Language isomorphism $(L_n)^* \to^{\mathrm{L}} L_{n+1}$. -/
def starToStageSucc (n : ℕ) : StarLanguage (StageLanguage L n) →ᴸ StageLanguage L (n + 1) :=
  withConstantsAssoc L (StageConst L n) (WitnessIndex (StageLanguage L n))

/-- Inverse language isomorphism $L_{n+1} \to^{\mathrm{L}} (L_n)^*$. -/
def stageSuccToStar (n : ℕ) : StageLanguage L (n + 1) →ᴸ StarLanguage (StageLanguage L n) :=
  withConstantsAssocInv L (StageConst L n) (WitnessIndex (StageLanguage L n))

/-- One-step stage inclusion $L_n \to^{\mathrm{L}} L_{n+1}$. -/
def stageStepLHom (n : ℕ) : StageLanguage L n →ᴸ StageLanguage L (n + 1) :=
  LHom.sumMap (LHom.id L) (LHom.constantsOnMap Sum.inl)

private lemma stageStepLHom_eq_comp_star (n : ℕ) :
    stageStepLHom (L := L) n = (starToStageSucc n).comp (starLHom (StageLanguage L n)) := by
  ext l f
  · cases l with
    | zero => rcases f with f | x <;> rfl
    | succ l =>
      rcases f with f | e
      · rfl
      · cases e
  · rcases f with R | e
    · rfl
    · cases e

private lemma baseToStageLHom_succ (n : ℕ) :
    baseToStageLHom L (n + 1) = (stageStepLHom n).comp (baseToStageLHom L n) := by
  ext l f
  · cases l <;> rfl
  · rfl

/-- Inclusion of stage-$k$ constants into stage-$m$ constants for $k \le m$. -/
def stageConstEmb : ∀ {k m : ℕ}, k ≤ m → StageConst L k → StageConst L m
  | _, 0, h, x => Nat.le_zero.1 h ▸ x
  | k, m + 1, h, x =>
    if hkm : k ≤ m then (Sum.inl (stageConstEmb hkm x) : StageConst L (m + 1))
    else (show k = m + 1 by omega) ▸ x

/-- Language embedding $L_k \to^{\mathrm{L}} L_m$ for $k \le m$. -/
def stageEmbLHom {k m : ℕ} (h : k ≤ m) : StageLanguage L k →ᴸ StageLanguage L m :=
  LHom.sumMap (LHom.id L) (LHom.constantsOnMap (stageConstEmb h))

private lemma stageEmbLHom_rfl (n : ℕ) :
    stageEmbLHom (L := L) (le_refl n) = LHom.id (StageLanguage L n) := by
  have hc : ∀ x : StageConst L n, stageConstEmb (le_refl n) x = x := by
    intro x; cases n with
    | zero => exact x.elim
    | succ m =>
      have hnot : ¬ (m + 1 ≤ m) := Nat.not_succ_le_self m
      simp [stageConstEmb, hnot]
  ext l f
  · cases l with
    | zero =>
      rcases f with f | x
      · rfl
      · change Sum.inr (stageConstEmb (le_refl n) x) = Sum.inr x
        exact congrArg Sum.inr (hc x)
    | succ l =>
      rcases f with f | e
      · rfl
      · cases e
  · rcases f with R | e
    · rfl
    · cases e

private lemma stageEmbLHom_succ {k m : ℕ} (h : k ≤ m) :
    stageEmbLHom (L := L) (Nat.le_succ_of_le h) = (stageStepLHom m).comp (stageEmbLHom h) := by
  ext l f
  · cases l with
    | zero =>
      rcases f with f | x
      · rfl
      · change Sum.inr (stageConstEmb (Nat.le_succ_of_le h) x) =
          Sum.inr (Sum.inl (stageConstEmb h x))
        simp [stageConstEmb, h]
        rfl
    | succ l =>
      rcases f with f | e
      · rfl
      · cases e
  · rcases f with R | e
    · rfl
    · cases e

/-- **Lemma 3.4 ($T_n$)**: The stage-$n$ theory $T_n$ in language $L_n$, defined recursively by
$T_0 := \mathrm{Th}(T)$ and $T_{n+1} := (T_n)^*$. -/
def stageTheory (T : L.Theory) : ∀ n : ℕ, (StageLanguage L n).Theory
  | 0 => deductiveClosure ((baseToStageLHom L 0).onTheory T)
  | n + 1 => (starToStageSucc n).onTheory (starTheory (stageTheory T n))

/-- Each stage theory $T_n$ is deductively closed in $L_n$. -/
theorem isDeductivelyClosedTheory_stageTheory (T : L.Theory) :
    ∀ n : ℕ, IsDeductivelyClosedTheory (stageTheory T n)
  | 0 => isDeductivelyClosedTheory_deductiveClosure _
  | n + 1 =>
    isDeductivelyClosedTheory_of_iso
      (withConstantsAssoc_comp_inv L _ _) (withConstantsAssocInv_comp L _ _)
      (isDeductivelyClosedTheory_starTheory (stageTheory T n))

/-- Each stage $T_{n+1} = (T_n)^*$ is a conservative extension of $T_n$ (by Lemma 3.3). -/
theorem isConservativeExtension_stageStep (T : L.Theory) (n : ℕ) :
    IsConservativeExtension (stageStepLHom n) (stageTheory T n) (stageTheory T (n + 1)) := by
  rw [stageStepLHom_eq_comp_star]
  exact (isConservativeExtension_of_iso (withConstantsAssocInv_comp L _ _)
      (starTheory (stageTheory T n))).comp
    (isConservativeExtension_starTheory (stageTheory T n))

/-- Monotonicity of the stage tower: for $k \le m$, $T_m$ extends $T_k$ along `stageEmbLHom`. -/
theorem isLanguageExtension_stageTheory_emb (T : L.Theory) {k m : ℕ} (h : k ≤ m) :
    IsLanguageExtension (stageEmbLHom h) (stageTheory T k) (stageTheory T m) := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.1 h
    change (stageEmbLHom (le_refl 0)).onTheory (stageTheory T 0) ⊆ stageTheory T 0
    rw [stageEmbLHom_rfl, lhom_id_onTheory]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · change (stageEmbLHom (Nat.le_succ_of_le hkm)).onTheory (stageTheory T k) ⊆
        stageTheory T (m + 1)
      rw [stageEmbLHom_succ hkm, lhom_comp_onTheory]
      exact (Set.image_mono (ih hkm)).trans (isConservativeExtension_stageStep T m).1
    · obtain rfl : k = m + 1 := by omega
      change (stageEmbLHom (le_refl (m + 1))).onTheory (stageTheory T (m + 1)) ⊆
        stageTheory T (m + 1)
      rw [stageEmbLHom_rfl, lhom_id_onTheory]

/-- **Lemma 3.4(i)**: For every $n \ge 0$, $T_n$ is a conservative extension of $T$ (proved by
induction on $n$ via Lemma 3.3). -/
theorem isConservativeExtension_stageTheory (T : L.Theory) :
    ∀ n : ℕ, IsConservativeExtension (baseToStageLHom L n) T (stageTheory T n)
  | 0 => by
    refine ⟨subset_deductiveClosure _, fun φ ↦ ?_⟩
    rw [stageTheory, ndProvable_deductiveClosure_iff]
    exact (isConservativeExtension_of_iso (withConstantsPEmptyInv_comp.{u, v, max u v} L) T).2 φ
  | n + 1 => by
    rw [baseToStageLHom_succ]
    exact (isConservativeExtension_stageStep T n).comp (isConservativeExtension_stageTheory T n)

/-- The union of all witness constants across all finite stages $n \ge 0$. -/
def OmegaConst (L : Language.{u, v}) : Type (max u v) :=
  Σ n : ℕ, (StageLanguage L n).BoundedFormula Empty 1

/-- The language $L_\omega = \bigcup_{n \ge 0} L_n = L[[\mathrm{OmegaConst}(L)]]$ of $T_\omega$. -/
abbrev OmegaLanguage (L : Language.{u, v}) : Language.{max u v, v} :=
  L[[OmegaConst L]]

/-- Canonical map sending a stage-$n$ constant to `OmegaConst L`. -/
def toOmegaConst : ∀ {n : ℕ}, StageConst L n → OmegaConst L
  | 0, x => PEmpty.elim x
  | _ + 1, Sum.inl x => toOmegaConst x
  | n + 1, Sum.inr φ => ⟨n, φ⟩

theorem toOmegaConst_stage_lt : ∀ {n : ℕ} (x : StageConst L n),
    (toOmegaConst x).1 < n
  | 0, x => PEmpty.elim x
  | _ + 1, Sum.inl x => Nat.lt_succ_of_lt (toOmegaConst_stage_lt x)
  | _ + 1, Sum.inr _ => Nat.lt_succ_self _

theorem toOmegaConst_injective : ∀ {n : ℕ}, Function.Injective (toOmegaConst (L := L) (n := n))
  | 0, x, _, _ => PEmpty.elim x
  | _ + 1, Sum.inl _, Sum.inl _, h => congrArg Sum.inl (toOmegaConst_injective h)
  | _ + 1, Sum.inl x, Sum.inr _, h =>
    (Nat.ne_of_lt (toOmegaConst_stage_lt x) (congrArg Sigma.fst h)).elim
  | _ + 1, Sum.inr _, Sum.inl y, h =>
    (Nat.ne_of_lt (toOmegaConst_stage_lt y) (congrArg Sigma.fst h).symm).elim
  | _ + 1, Sum.inr φ, Sum.inr ψ, h => by
    have heq : φ = ψ := by cases h; rfl
    exact congrArg Sum.inr heq

theorem toOmegaConst_stageConstEmb {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : StageConst L k₁) :
    toOmegaConst (stageConstEmb h x) = toOmegaConst x := by
  induction k₂ with
  | zero => cases Nat.le_zero.1 h; rfl
  | succ k₂ ih =>
    by_cases hk : k₁ ≤ k₂
    · simp only [stageConstEmb, hk, ↓reduceDIte, toOmegaConst]; exact ih hk
    · obtain rfl : k₁ = k₂ + 1 := by omega
      simp only [stageConstEmb, hk, ↓reduceDIte]

/-- Language embedding $L_n \to^{\mathrm{L}} L_\omega$. -/
def stageToOmegaLHom (n : ℕ) : StageLanguage L n →ᴸ OmegaLanguage L :=
  LHom.sumMap (LHom.id L) (LHom.constantsOnMap toOmegaConst)

/-- Language embedding $L \to^{\mathrm{L}} L_\omega$. -/
abbrev baseToOmegaLHom (L : Language.{u, v}) : L →ᴸ OmegaLanguage L :=
  L.lhomWithConstants (OmegaConst L)

private lemma stageToOmegaLHom_comp_emb {k m : ℕ} (h : k ≤ m) :
    (stageToOmegaLHom (L := L) m).comp (stageEmbLHom h) = stageToOmegaLHom k := by
  ext l f
  · cases l with
    | zero =>
      rcases f with f | x
      · rfl
      · change Sum.inr (toOmegaConst (stageConstEmb h x)) = Sum.inr (toOmegaConst x)
        exact congrArg Sum.inr (toOmegaConst_stageConstEmb h x)
    | succ l =>
      rcases f with f | e
      · rfl
      · cases e
  · rcases f with R | e
    · rfl
    · cases e

private lemma stageToOmegaLHom_comp_base (n : ℕ) :
    (stageToOmegaLHom (L := L) n).comp (baseToStageLHom L n) = baseToOmegaLHom L := by
  ext l f
  · cases l <;> rfl
  · rfl

/-- The witness constant $c_s \in (L_\omega).\mathrm{Constants}$ corresponding to
$s \in \mathrm{OmegaConst}(L)$. -/
def omegaWitnessConstant (s : OmegaConst L) : (OmegaLanguage L).Constants :=
  Sum.inr s

/-- **Lemma 3.4 ($T_\omega$)**: The union theory $T_\omega := \bigcup \{T_n \mid n \ge 0\}$ in
language $L_\omega$. -/
def omegaTheory (T : L.Theory) : (OmegaLanguage L).Theory :=
  ⋃ n : ℕ, (stageToOmegaLHom n).onTheory (stageTheory T n)

/-- Definitional unfolding of `omegaTheory`. -/
theorem omegaTheory_def (T : L.Theory) :
    omegaTheory T = ⋃ n : ℕ, (stageToOmegaLHom n).onTheory (stageTheory T n) := rfl

/-- Monotonicity of the embedded stage theories inside $L_\omega$. -/
theorem stageTheory_image_mono (T : L.Theory) {k m : ℕ} (h : k ≤ m) :
    (stageToOmegaLHom k).onTheory (stageTheory T k) ⊆
      (stageToOmegaLHom m).onTheory (stageTheory T m) := by
  rw [← stageToOmegaLHom_comp_emb h, lhom_comp_onTheory]
  exact Set.image_mono (isLanguageExtension_stageTheory_emb T h)

/-- Every embedded stage theory $T_n$ is contained in $T_\omega$. -/
theorem stageTheory_subset_omegaTheory (T : L.Theory) (n : ℕ) :
    (stageToOmegaLHom n).onTheory (stageTheory T n) ⊆ omegaTheory T :=
  Set.subset_iUnion (fun k ↦ (stageToOmegaLHom k).onTheory (stageTheory T k)) n

/-- $T_\omega$ is a language extension of $T$ along `baseToOmegaLHom L`. -/
theorem isLanguageExtension_omegaTheory (T : L.Theory) :
    IsLanguageExtension (baseToOmegaLHom L) T (omegaTheory T) := by
  change (baseToOmegaLHom L).onTheory T ⊆ omegaTheory T
  rw [← stageToOmegaLHom_comp_base 0, lhom_comp_onTheory]
  exact (Set.image_mono (isConservativeExtension_stageTheory T 0).1).trans
    (stageTheory_subset_omegaTheory T 0)

/-! #### Pulling terms and formulas of $L_\omega$ back to a finite stage $L_n$ -/

private lemma exists_stage_term {m : ℕ} (t : (OmegaLanguage L).Term (Empty ⊕ Fin m)) :
    ∃ (n : ℕ) (t₀ : (StageLanguage L n).Term (Empty ⊕ Fin m)),
      (stageToOmegaLHom n).onTerm t₀ = t := by
  induction t with
  | var x => exact ⟨0, Term.var x, rfl⟩
  | func f ts ih =>
    rcases f with f | f
    · choose ks ts₀ hts₀ using ih
      let K := Finset.univ.sup ks
      have hle : ∀ i, ks i ≤ K := fun i ↦ Finset.le_sup (Finset.mem_univ i)
      refine ⟨K, Term.func (Sum.inl f) fun i ↦ (stageEmbLHom (hle i)).onTerm (ts₀ i), ?_⟩
      change Term.func (L := OmegaLanguage L) (Sum.inl f) _ =
        Term.func (L := OmegaLanguage L) (Sum.inl f) _
      congr 1; funext i
      rw [← lhom_comp_onTerm, stageToOmegaLHom_comp_emb, hts₀ i]
    · rename_i ar; cases ar with
      | zero =>
        let c₀ : (Language.constantsOn (StageConst L (f.1 + 1))).Functions 0 :=
          (Sum.inr f.2 : StageConst L (f.1 + 1))
        refine ⟨f.1 + 1,
          Term.func (L := StageLanguage L (f.1 + 1)) (l := 0) (Sum.inr c₀) ![], ?_⟩
        change Term.func (L := OmegaLanguage L) (l := 0)
          (Sum.inr (toOmegaConst (n := f.1 + 1) (Sum.inr f.2))) _ = _
        congr 1; funext i; exact i.elim0
      | succ _ => exact f.elim

/-- Every formula of $L_\omega$ already belongs to $L_n$ for some finite stage $n$. -/
theorem exists_stage_formula : ∀ {m : ℕ} (φ : (OmegaLanguage L).BoundedFormula Empty m),
    ∃ (n : ℕ) (φ₀ : (StageLanguage L n).BoundedFormula Empty m),
      (stageToOmegaLHom n).onBoundedFormula φ₀ = φ := by
  intro m φ; induction φ with
  | falsum => exact ⟨0, .falsum, rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨k₁, u₁, hu₁⟩ := exists_stage_term t₁; obtain ⟨k₂, u₂, hu₂⟩ := exists_stage_term t₂
    refine ⟨max k₁ k₂, BoundedFormula.equal
      ((stageEmbLHom (L := L) (le_max_left k₁ k₂)).onTerm u₁)
      ((stageEmbLHom (L := L) (le_max_right k₁ k₂)).onTerm u₂), ?_⟩
    change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
    rw [← lhom_comp_onTerm, ← lhom_comp_onTerm, stageToOmegaLHom_comp_emb,
      stageToOmegaLHom_comp_emb, hu₁, hu₂]
  | rel R ts =>
    rcases R with R | R
    · choose ks ts₀ hts₀ using fun i ↦ exists_stage_term (ts i)
      let K := Finset.univ.sup ks
      have hle : ∀ i, ks i ≤ K := fun i ↦ Finset.le_sup (Finset.mem_univ i)
      refine ⟨K, BoundedFormula.rel (Sum.inl R) fun i ↦ (stageEmbLHom (hle i)).onTerm (ts₀ i), ?_⟩
      change BoundedFormula.rel (L := OmegaLanguage L) (Sum.inl R) _ =
        BoundedFormula.rel (L := OmegaLanguage L) (Sum.inl R) _
      congr 1; funext i
      change (stageToOmegaLHom K).onTerm ((stageEmbLHom (hle i)).onTerm (ts₀ i)) = ts i
      rw [← lhom_comp_onTerm, stageToOmegaLHom_comp_emb, hts₀ i]
    · exact R.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨k₁, ψ₁, hψ₁⟩ := ih₁; obtain ⟨k₂, ψ₂, hψ₂⟩ := ih₂
    refine ⟨max k₁ k₂, BoundedFormula.imp
      ((stageEmbLHom (L := L) (le_max_left k₁ k₂)).onBoundedFormula ψ₁)
      ((stageEmbLHom (L := L) (le_max_right k₁ k₂)).onBoundedFormula ψ₂), ?_⟩
    change BoundedFormula.imp _ _ = BoundedFormula.imp _ _
    rw [← lhom_comp_onBoundedFormula, ← lhom_comp_onBoundedFormula,
      stageToOmegaLHom_comp_emb, stageToOmegaLHom_comp_emb, hψ₁, hψ₂]
  | all φ ih => obtain ⟨n, ψ, hψ⟩ := ih; exact ⟨n, ψ.all, congrArg BoundedFormula.all hψ⟩

/-- **Lemma 3.4(ii)**: $T_\omega$ is a deductively closed theory
($T_\omega \vdash \delta \to \delta \in T_\omega$). -/
theorem isDeductivelyClosedTheory_omegaTheory (T : L.Theory) :
    IsDeductivelyClosedTheory (omegaTheory T) := by
  classical
  intro δ hδ
  obtain ⟨F, hFsub, hF⟩ := NDProvable.exists_finset hδ
  have hex_stage : ∀ G : Finset (OmegaLanguage L).Sentence,
      (G : Set (OmegaLanguage L).Sentence) ⊆ omegaTheory T →
      ∃ m : ℕ, (G : Set (OmegaLanguage L).Sentence) ⊆
        (stageToOmegaLHom m).onTheory (stageTheory T m) := by
    intro G; induction G using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | @insert a G _ ih =>
      intro hG
      obtain ⟨m₁, hm₁⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert a G)).trans hG)
      obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.1 (hG (Finset.mem_coe.2 (Finset.mem_insert_self a G)))
      refine ⟨max m₁ m₂, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨stageTheory_image_mono T (le_max_right m₁ m₂) hm₂,
        hm₁.trans (stageTheory_image_mono T (le_max_left m₁ m₂))⟩
  obtain ⟨m₁, hm₁⟩ := hex_stage F hFsub
  obtain ⟨m₂, δ₀, hδ₀⟩ := exists_stage_formula δ
  let m := max m₁ m₂
  let δ_m : (StageLanguage L m).Sentence :=
    (stageEmbLHom (L := L) (le_max_right m₁ m₂)).onSentence δ₀
  have hδ_eq : (stageToOmegaLHom m).onSentence δ_m = δ := by
    rw [← lhom_comp_onSentence, stageToOmegaLHom_comp_emb]
    exact hδ₀
  have hprov_ω : NDProvable ((stageToOmegaLHom m).onTheory (stageTheory T m))
      ((stageToOmegaLHom m).onSentence δ_m) := by
    rw [hδ_eq]
    exact hF.mono (hm₁.trans (stageTheory_image_mono T (le_max_left m₁ m₂)))
  have hprov_m : NDProvable (stageTheory T m) δ_m :=
    ndProvable_of_constantsOnMap_injective toOmegaConst_injective hprov_ω
  have hmem_m : δ_m ∈ stageTheory T m := isDeductivelyClosedTheory_stageTheory T m δ_m hprov_m
  exact stageTheory_subset_omegaTheory T m ⟨δ_m, hmem_m, hδ_eq⟩

/-- **Lemma 3.4(iii)**: $T_\omega$ is a Henkin theory. -/
theorem isHenkinTheory_omegaTheory (T : L.Theory) :
    IsHenkinTheory (omegaTheory T) := by
  intro α
  obtain ⟨n, α₀, rfl⟩ := exists_stage_formula α
  let s : OmegaConst L := ⟨n, α₀⟩
  refine ⟨omegaWitnessConstant s, ?_⟩
  have hwit_star : witnessAxiom α₀ ∈ starTheory (stageTheory T n) :=
    witnessAxiom_mem_starTheory (stageTheory T n) α₀
  have hwit_succ : (starToStageSucc n).onSentence (witnessAxiom α₀) ∈ stageTheory T (n + 1) :=
    ⟨witnessAxiom α₀, hwit_star, rfl⟩
  refine stageTheory_subset_omegaTheory T (n + 1) ⟨_, hwit_succ, ?_⟩
  rw [← lhom_comp_onSentence, witnessAxiom_def, lhom_onSentence_henkinWitness]
  have hα_eq : ((stageToOmegaLHom (n + 1)).comp (starToStageSucc n)).onBoundedFormula
      ((starLHom (StageLanguage L n)).onBoundedFormula α₀) =
      (stageToOmegaLHom n).onBoundedFormula α₀ := by
    rw [← lhom_comp_onBoundedFormula, LHom.comp_assoc, ← stageStepLHom_eq_comp_star]
    have hstep : (stageToOmegaLHom (L := L) (n + 1)).comp (stageStepLHom n) =
        stageToOmegaLHom n := by
      ext l f
      · cases l with
        | zero => rcases f with f | x <;> rfl
        | succ l =>
          rcases f with f | e
          · rfl
          · cases e
      · rcases f with R | e
        · rfl
        · cases e
    rw [hstep]
  rw [hα_eq]; rfl

/-- **Lemma 3.4(iv)**: $T_\omega$ is conservative over $T$ (derived purely syntactically from
Lemma 3.4(i) and (ii)). -/
theorem isConservativeExtension_omegaTheory (T : L.Theory) :
    IsConservativeExtension (baseToOmegaLHom L) T (omegaTheory T) := by
  refine ⟨isLanguageExtension_omegaTheory T, fun δ ↦
    ⟨fun h ↦ ?_, ndProvable_onSentence_of_isLanguageExtension (isLanguageExtension_omegaTheory T)⟩⟩
  have hmem : (baseToOmegaLHom L).onSentence δ ∈ omegaTheory T :=
    isDeductivelyClosedTheory_omegaTheory T _ h
  obtain ⟨n, σ, hσ, hσeq⟩ := Set.mem_iUnion.1 hmem
  have hbase : (baseToOmegaLHom L).onSentence δ =
      (stageToOmegaLHom n).onSentence ((baseToStageLHom L n).onSentence δ) := by
    rw [← lhom_comp_onSentence, stageToOmegaLHom_comp_base]
  rw [hbase] at hσeq
  have hσ_eq : σ = (baseToStageLHom L n).onSentence δ :=
    sumMap_constantsOnMap_onBoundedFormula_injective toOmegaConst_injective hσeq
  rw [hσ_eq] at hσ
  exact (isConservativeExtension_stageTheory T n).2 δ |>.1 (.premise hσ)

/-- For a deductively closed theory $T$, $T_\omega \cap L = T$. -/
theorem preimage_omegaTheory_eq (T : L.Theory) (hT : IsDeductivelyClosedTheory T) :
    (baseToOmegaLHom L).onSentence ⁻¹' omegaTheory T = T :=
  (isConservativeExtension_iff_preimage_eq (baseToOmegaLHom L) hT
    (isDeductivelyClosedTheory_omegaTheory T) (isLanguageExtension_omegaTheory T)).1
    (isConservativeExtension_omegaTheory T)

end Lemma3_4

end Papers.arxiv_2108_06015
