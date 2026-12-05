module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laia Amorós, Oleksandra Gasanova, Laura
   Jakobsson, "A machine learning approach to commutative algebra: Distinguishing table vs
   non-table ideals", arXiv:2109.11417, https://arxiv.org/abs/2109.11417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11417.AlgorithmDefs

/-!
# Soundness of the §7 Classification Algorithm

BFS component-splitting correctness, validation soundness, and full `GenTable` classifier wrappers
for the §7 table-ideal classification algorithm (`arXiv:2109.11417v1`) over arbitrary
`[DecidableEq σ]` and `[CommSemiring K]` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».mem_reachComp_iff`, `Papers.«arxiv-2109.11417».splitComps_spec`:
  BFS component-splitting correctness for `S(I)`.
- `Papers.«arxiv-2109.11417».buildAndValidateTable_sound`,
  `Papers.«arxiv-2109.11417».classifyCompOn_sound`,
  `Papers.«arxiv-2109.11417».classifyProperComps_sound`: componentwise validation soundness.
- `Papers.«arxiv-2109.11417».classifyProperTableOn`, `Papers.«arxiv-2109.11417».classifyTableOn`,
  `Papers.«arxiv-2109.11417».classifyProperTableFin`, `Papers.«arxiv-2109.11417».classifyTableFin`,
  `Papers.«arxiv-2109.11417».isTableIdealFin`: computable `GenTable` classifiers and `Fin n`
  wrappers.
- `Papers.«arxiv-2109.11417».classifyProperTableOn_sound`,
  `Papers.«arxiv-2109.11417».classifyTableOn_sound`,
  `Papers.«arxiv-2109.11417».isTableIdealOn_sound`,
  `Papers.«arxiv-2109.11417».isTableIdealFin_sound`: soundness theorems.

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §5.1 Claim 5.1 (L1209–1211) and §7 Algorithm (L1263–1272).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 1. BFS and component-splitting correctness -/

section BFSSoundness
variable {σ : Type*} [DecidableEq σ]

lemma adjOn_symm {B : List (σ → ℕ)} {u v : σ} (h : adjOn B u v = true) :
    adjOn B v u = true := by
  simp only [adjOn_eq_true_iff] at h ⊢
  exact ⟨h.1.symm, let ⟨α, hα, hu, hv⟩ := h.2; ⟨α, hα, hv, hu⟩⟩

lemma bfsStep_nodup {V : List σ} (hV : V.Nodup) (B : List (σ → ℕ)) (S : List σ) :
    (bfsStep V B S).Nodup :=
  List.Nodup.filter _ hV

lemma bfsStep_subset_V {V : List σ} (B : List (σ → ℕ)) (S : List σ) {w : σ}
    (hw : w ∈ bfsStep V B S) : w ∈ V :=
  (mem_bfsStep_iff.mp hw).1

lemma bfsStep_iter_mem_iff_subset {V : List σ} (B : List (σ → ℕ)) (v₀ : σ) (hv₀ : v₀ ∈ V) :
    ∀ k : ℕ, v₀ ∈ (bfsStep V B)^[k] [v₀] ∧
      ∀ w ∈ (bfsStep V B)^[k] [v₀], w ∈ V := fun k ↦ by
  induction k with
  | zero => exact ⟨List.mem_cons_self, fun w hw ↦ (List.mem_singleton.mp hw) ▸ hv₀⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨mem_bfsStep_iff.mpr ⟨hv₀, Or.inl ih.1⟩, fun w hw ↦ bfsStep_subset_V B _ hw⟩

lemma bfsStep_iter_nodup {V : List σ} (hV : V.Nodup) (B : List (σ → ℕ)) (v₀ : σ) :
    ∀ k : ℕ, ((bfsStep V B)^[k] [v₀]).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by rw [Function.iterate_succ_apply']; exact bfsStep_nodup hV B _

lemma bfsStep_iter_mono {V : List σ} (B : List (σ → ℕ)) (v₀ : σ) (hv₀ : v₀ ∈ V) :
    ∀ k : ℕ, ∀ w ∈ (bfsStep V B)^[k] [v₀], w ∈ (bfsStep V B)^[k + 1] [v₀] := fun k w hw ↦ by
  rw [Function.iterate_succ_apply']
  exact mem_bfsStep_iff.mpr ⟨(bfsStep_iter_mem_iff_subset B v₀ hv₀ k).2 w hw, Or.inl hw⟩

lemma bfsStep_iter_mono_le {V : List σ} (B : List (σ → ℕ)) (v₀ : σ) (hv₀ : v₀ ∈ V)
    {a b : ℕ} (hab : a ≤ b) {w : σ} (hw : w ∈ (bfsStep V B)^[a] [v₀]) :
    w ∈ (bfsStep V B)^[b] [v₀] := by
  induction hab with
  | refl => exact hw
  | step _ ih => exact bfsStep_iter_mono B v₀ hv₀ _ _ ih

lemma mem_bfsStep_iter_imp_reachable {V : List σ} (B : List (σ → ℕ)) (v₀ : σ) :
    ∀ k : ℕ, ∀ w ∈ (bfsStep V B)^[k] [v₀],
      Relation.ReflTransGen (fun x y ↦ adjOn B x y = true) v₀ w := fun k ↦ by
  induction k with
  | zero => intro w hw; cases List.mem_singleton.mp hw; exact .refl
  | succ k ih =>
    intro w hw; rw [Function.iterate_succ_apply'] at hw
    rcases (mem_bfsStep_iff.mp hw).2 with hw' | ⟨u, hu, hadj⟩
    · exact ih w hw'
    · exact (ih u hu).tail hadj

lemma reachable_imp_mem_reachComp {V : List σ} (hV : V.Nodup) (B : List (σ → ℕ)) {v₀ : σ}
    (hv₀ : v₀ ∈ V) (hadjV : ∀ x y, adjOn B x y = true → y ∈ V)
    {w : σ} (hreach : Relation.ReflTransGen (fun x y ↦ adjOn B x y = true) v₀ w) :
    w ∈ reachComp V B v₀ := by
  rw [reachComp_def]
  let S : ℕ → List σ := fun k ↦ (bfsStep V B)^[k] [v₀]
  have hsub_len : ∀ k : ℕ, (S k).length ≤ V.length := fun k ↦
    (bfsStep_iter_nodup hV B v₀ k).length_le_of_subset
      fun _ hx ↦ (bfsStep_iter_mem_iff_subset B v₀ hv₀ k).2 _ hx
  have hstabilize : ∃ k : ℕ, k ≤ V.length ∧
      ∀ u ∈ S k, ∀ z : σ, adjOn B u z = true → z ∈ S k := by
    by_contra! hnot
    have hinc : ∀ k : ℕ, k ≤ V.length → (S k).length < (S (k + 1)).length := fun k hk ↦ by
      obtain ⟨u, hu, z, hadj, hznot⟩ := hnot k hk
      have hznext : z ∈ S (k + 1) := by
        change z ∈ (bfsStep V B)^[k + 1] [v₀]; rw [Function.iterate_succ_apply']
        exact mem_bfsStep_iff.mpr ⟨hadjV u z hadj, Or.inr ⟨u, hu, hadj⟩⟩
      have hnd : (z :: S k).Nodup := List.nodup_cons.mpr ⟨hznot, bfsStep_iter_nodup hV B v₀ k⟩
      have hsub : z :: S k ⊆ S (k + 1) := fun x hx ↦ (List.mem_cons.mp hx).elim
        (fun h ↦ h ▸ hznext) (fun h ↦ bfsStep_iter_mono B v₀ hv₀ k x h)
      have hle := hnd.length_le_of_subset hsub
      simpa using hle
    have hgrow : ∀ k : ℕ, k ≤ V.length + 1 → k + 1 ≤ (S k).length := fun k ↦ by
      induction k with
      | zero => intro _; simp [S]
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hinc k (Nat.lt_succ_iff.mp hk)
        omega
    have hbig := hgrow V.length (Nat.le_succ _)
    have hbound := hsub_len V.length
    omega
  obtain ⟨k, hk_le, hclosed⟩ := hstabilize
  have hw_k : w ∈ S k := by
    induction hreach with
    | refl => exact (bfsStep_iter_mem_iff_subset B v₀ hv₀ k).1
    | tail _ hadj ih => exact hclosed _ ih _ hadj
  exact bfsStep_iter_mono_le B v₀ hv₀ hk_le hw_k

lemma mem_reachComp_iff {V : List σ} (hV : V.Nodup) (B : List (σ → ℕ)) {v₀ : σ}
    (hv₀ : v₀ ∈ V) (hadjV : ∀ x y, adjOn B x y = true → y ∈ V) {w : σ} :
    w ∈ reachComp V B v₀ ↔ Relation.ReflTransGen (fun x y ↦ adjOn B x y = true) v₀ w :=
  ⟨fun hw ↦ mem_bfsStep_iter_imp_reachable B v₀ V.length w (by rwa [← reachComp_def]),
    reachable_imp_mem_reachComp hV B hv₀ hadjV⟩

lemma reachComp_nodup {V : List σ} (hV : V.Nodup) (B : List (σ → ℕ)) {v₀ : σ}
    (hv₀ : v₀ ∈ V) : (reachComp V B v₀).Nodup := by
  let _ := hv₀; rw [reachComp_def]; exact bfsStep_iter_nodup hV B v₀ V.length

lemma reachComp_subset {V : List σ} (B : List (σ → ℕ)) {v₀ : σ}
    (hv₀ : v₀ ∈ V) : reachComp V B v₀ ⊆ V :=
  fun _ hw ↦ (bfsStep_iter_mem_iff_subset B v₀ hv₀ V.length).2 _ (by rwa [← reachComp_def])

lemma reachComp_closed {V : List σ} (hV : V.Nodup) (B : List (σ → ℕ)) {v₀ : σ}
    (hv₀ : v₀ ∈ V) (hadjV : ∀ x y, adjOn B x y = true → y ∈ V) {u w : σ}
    (hu : u ∈ reachComp V B v₀) (hadj : adjOn B u w = true) : w ∈ reachComp V B v₀ :=
  (mem_reachComp_iff hV B hv₀ hadjV).mpr
    (((mem_reachComp_iff hV B hv₀ hadjV).mp hu).tail hadj)

private lemma reflTransGen_adjOn_symm {B : List (σ → ℕ)} {x y : σ}
    (h : Relation.ReflTransGen (fun a b ↦ adjOn B a b = true) x y) :
    Relation.ReflTransGen (fun a b ↦ adjOn B a b = true) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adjOn_symm hbc) ih

lemma splitCompsAux_spec {V : List σ} (hV : V.Nodup) (B : List (σ → ℕ))
    (hadjV : ∀ x y, adjOn B x y = true → y ∈ V) :
    ∀ (fuel : ℕ) (rest : List σ),
      (∀ x ∈ rest, x ∈ V) → rest.Nodup → rest.length ≤ fuel →
      (∀ x ∈ rest, ∀ y : σ, adjOn B x y = true → y ∈ rest) →
      (∀ C ∈ splitCompsAux V B fuel rest,
        C.Nodup ∧ C ≠ [] ∧ (∀ x ∈ C, x ∈ rest) ∧
        (∀ x ∈ C, ∀ y : σ, adjOn B x y = true → y ∈ C) ∧
        (∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (fun a b ↦ adjOn B a b = true) x y)) ∧
      (splitCompsAux V B fuel rest).Pairwise (fun C₁ C₂ ↦ ∀ x : σ, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
      (∀ x : σ, x ∈ rest ↔ ∃ C ∈ splitCompsAux V B fuel rest, x ∈ C) := by
  intro fuel; induction fuel with
  | zero =>
    intro rest _ _ hlen _
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rw [splitCompsAux_zero]; simp
  | succ fuel ih =>
    intro rest hsub hnd hlen hclosed
    rcases rest with _ | ⟨v, rest'⟩
    · rw [splitCompsAux_nil]; simp
    · have hvV : v ∈ V := hsub v List.mem_cons_self
      let C := reachComp V B v
      let rem := rest'.filter (fun w ↦ !(decide (w ∈ C)))
      have hC_nd : C.Nodup := reachComp_nodup hV B hvV
      have hvC : v ∈ C := (mem_reachComp_iff hV B hvV hadjV).mpr .refl
      have hC_ne : C ≠ [] := List.ne_nil_of_mem hvC
      have hC_closed : ∀ x ∈ C, ∀ y : σ, adjOn B x y = true → y ∈ C :=
        fun _ hx _ hadj ↦ reachComp_closed hV B hvV hadjV hx hadj
      have hC_sub : ∀ x ∈ C, x ∈ v :: rest' := by
        suffices h : ∀ x, Relation.ReflTransGen (fun a b ↦ adjOn B a b = true) v x →
            x ∈ v :: rest' from
          fun x hx ↦ h x ((mem_reachComp_iff hV B hvV hadjV).mp hx)
        intro x hreach
        induction hreach with
        | refl => exact List.mem_cons_self
        | tail _ hadj ih' => exact hclosed _ ih' _ hadj
      have hC_conn : ∀ x ∈ C, ∀ y ∈ C,
          Relation.ReflTransGen (fun a b ↦ adjOn B a b = true) x y := fun x hx y hy ↦
        (reflTransGen_adjOn_symm ((mem_reachComp_iff hV B hvV hadjV).mp hx)).trans
          ((mem_reachComp_iff hV B hvV hadjV).mp hy)
      have hrem_sub : ∀ x ∈ rem, x ∈ V := fun x hx ↦
        hsub x (List.mem_cons_of_mem v (List.mem_filter.mp hx).1)
      have hrem_nd : rem.Nodup := (List.nodup_cons.mp hnd).2.filter _
      have hrem_len : rem.length ≤ fuel :=
        (List.length_filter_le _ _).trans (by simp at hlen; omega)
      have hrem_closed : ∀ x ∈ rem, ∀ y : σ, adjOn B x y = true → y ∈ rem := by
        intro x hx y hadj
        obtain ⟨hxrest, hxC⟩ := List.mem_filter.mp hx
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hxC
        have hyrest' : y ∈ v :: rest' := hclosed x (List.mem_cons_of_mem v hxrest) y hadj
        rcases List.mem_cons.mp hyrest' with rfl | hyrest
        · exact absurd (hC_closed y hvC x (adjOn_symm hadj)) hxC
        · refine List.mem_filter.mpr ⟨hyrest, ?_⟩
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro hyC; exact hxC (hC_closed y hyC x (adjOn_symm hadj))
      obtain ⟨ih_all, ih_pw, ih_cov⟩ := ih rem hrem_sub hrem_nd hrem_len hrem_closed
      rw [splitCompsAux_cons]; dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro C' hC'
        rcases List.mem_cons.mp hC' with rfl | hC'mem
        · exact ⟨hC_nd, hC_ne, hC_sub, hC_closed, hC_conn⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := ih_all C' hC'mem
          exact ⟨h1, h2, fun x hx ↦ List.mem_cons_of_mem v (List.mem_filter.mp (h3 x hx)).1, h4, h5⟩
      · rw [List.pairwise_cons]
        refine ⟨fun C' hC' x ⟨hxC, hxC'⟩ ↦ ?_, ih_pw⟩
        have hxrem := (ih_all C' hC').2.2.1 x hxC'
        have hxnot := (List.mem_filter.mp hxrem).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hxnot
        exact hxnot hxC
      · intro x; constructor
        · intro hx
          by_cases hxC : x ∈ C
          · exact ⟨C, List.mem_cons_self, hxC⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact absurd hvC hxC
            · have hxrem : x ∈ rem := List.mem_filter.mpr ⟨hx', by
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hxC⟩
              obtain ⟨C', hC'mem, hxC'⟩ := (ih_cov x).mp hxrem
              exact ⟨C', List.mem_cons_of_mem C hC'mem, hxC'⟩
        · rintro ⟨C', hC'mem, hxC'⟩
          rcases List.mem_cons.mp hC'mem with rfl | hC'
          · exact hC_sub x hxC'
          · exact List.mem_cons_of_mem v (List.mem_filter.mp ((ih_all C' hC').2.2.1 x hxC')).1

lemma splitComps_spec {V : List σ} (hV : V.Nodup) (B : List (σ → ℕ))
    (hadjV : ∀ x y, adjOn B x y = true → y ∈ V) :
    (∀ C ∈ splitComps V B,
      C.Nodup ∧ C ≠ [] ∧ (∀ x ∈ C, x ∈ V) ∧
      (∀ x ∈ C, ∀ y : σ, adjOn B x y = true → y ∈ C) ∧
      (∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (fun a b ↦ adjOn B a b = true) x y)) ∧
    (splitComps V B).Pairwise (fun C₁ C₂ ↦ ∀ x : σ, ¬ (x ∈ C₁ ∧ x ∈ C₂)) ∧
    (∀ x : σ, x ∈ V ↔ ∃ C ∈ splitComps V B, x ∈ C) := by
  rw [splitComps_def]
  exact splitCompsAux_spec hV B hadjV V.length V (fun _ h ↦ h) hV le_rfl (fun _ _ _ h ↦ hadjV _ _ h)

end BFSSoundness

/-! ### 2. Validation soundness and full `GenTable` classifiers -/

section ValidationSoundness
variable {σ : Type*} [DecidableEq σ]

lemma expIdeal_eq_top_of_hasUnitGen {V : List σ} (K : Type*) [CommSemiring K] {B : List (σ → ℕ)}
    (h : hasUnitGen V B = true) : expIdeal V K B = ⊤ := by
  obtain ⟨α, hα, hzero⟩ := hasUnitGen_eq_true_iff.mp h
  have hzero' : expFunToFinsupp V α = 0 := Finsupp.ext fun v ↦ by
    by_cases hv : v ∈ V <;> simp [hv, hzero]
  rw [expIdeal_def, Ideal.eq_top_iff_one, one_def, ← hzero']
  exact Ideal.subset_span ⟨_, ⟨α, hα, rfl⟩, rfl⟩

lemma minimalizeOn_adjOn_mem {V : List σ} {B : List (σ → ℕ)} {x y : σ}
    (h : adjOn (minimalizeOn V B) x y = true) : y ∈ V := by
  rw [adjOn_eq_true_iff] at h
  obtain ⟨_, α, hα, _, hy⟩ := h
  by_contra hnot
  have h0 := minimalizeOn_not_mem_zero hα hnot
  omega

omit [DecidableEq σ] in
private lemma foldl_min_le_init (f : (σ → ℕ) → ℕ) (xs : List (σ → ℕ)) (init : ℕ) :
    xs.foldl (fun m α ↦ min m (f α)) init ≤ init ∧
      ∀ α ∈ xs, xs.foldl (fun m β ↦ min m (f β)) init ≤ f α := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs' ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (min init (f a))
    exact ⟨h1.trans (min_le_left _ _), fun α hα ↦ hα.elim
      (fun heq ↦ heq ▸ h1.trans (min_le_right _ _)) (h2 α)⟩

omit [DecidableEq σ] in
private lemma foldl_min_eq_mem (f : (σ → ℕ) → ℕ) (xs : List (σ → ℕ)) (init : ℕ) :
    xs.foldl (fun m α ↦ min m (f α)) init = init ∨
      ∃ α ∈ xs, xs.foldl (fun m α ↦ min m (f α)) init = f α := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons a xs' ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (min init (f a)) with h | ⟨β, hβ, heq⟩
    · rcases min_cases init (f a) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl (h.trans hmin)
      · exact Or.inr ⟨a, Or.inl rfl, h.trans hmin⟩
    · exact Or.inr ⟨β, Or.inr hβ, heq⟩

lemma purePowerDegOn_eq_zero_or_mem {V : List σ} {B : List (σ → ℕ)} {v : σ}
    (hne : (B.filter (isPurePowerOfOn V v)) ≠ []) :
    ∃ α ∈ B, isPurePowerOfOn V v α = true ∧ α v = purePowerDegOn V B v ∧
      ∀ β ∈ B, isPurePowerOfOn V v β = true → purePowerDegOn V B v ≤ β v := by
  rw [purePowerDegOn_def]
  rcases hfilt : B.filter (isPurePowerOfOn V v) with _ | ⟨a, rest⟩
  · exact absurd hfilt hne
  · have ha : a ∈ B ∧ isPurePowerOfOn V v a = true :=
      List.mem_filter.mp (hfilt.symm ▸ List.mem_cons_self)
    have hbound := foldl_min_le_init (fun α : σ → ℕ ↦ α v) rest (a v)
    have hval : ∃ α ∈ a :: rest, rest.foldl (fun m β ↦ min m (β v)) (a v) = α v := by
      rcases foldl_min_eq_mem (fun α : σ → ℕ ↦ α v) rest (a v) with heq | ⟨β, hβ, heq⟩
      · exact ⟨a, List.mem_cons_self, heq⟩
      · exact ⟨β, List.mem_cons_of_mem a hβ, heq⟩
    obtain ⟨α, hαmem, hαeq⟩ := hval
    have hα' : α ∈ B ∧ isPurePowerOfOn V v α = true :=
      List.mem_filter.mp (hfilt.symm ▸ hαmem)
    refine ⟨α, hα'.1, hα'.2, hαeq.symm, fun β hβB hβp ↦ ?_⟩
    have hβmem : β ∈ a :: rest := hfilt ▸ List.mem_filter.mpr ⟨hβB, hβp⟩
    rcases List.mem_cons.mp hβmem with rfl | hβrest
    · exact hbound.1
    · exact hbound.2 β hβrest

omit [DecidableEq σ] in
lemma checkTableNF_eq_true_iff {s m : ℕ} (T : Table s m) :
    checkTableNF T = true ↔ T.IsNormalForm := by
  rw [checkTableNF_def]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [dite_eq_right (Nat.lt_irrefl 0), Table.isNormalForm_zero_iff]
    simp [allFin_eq_true_iff]
  · rw [dite_eq_left hs_pos, Table.isNormalForm_iff_of_pos hs_pos]
    simp only [Bool.and_eq_true, Bool.or_eq_true, allFin_eq_true_iff, anyFin_eq_true_iff,
      decide_eq_true_eq, sumFin_eq]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun j hj ↦ ?_, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun j ↦ ?_⟩, h3⟩⟩
    · exact (h2 j).elim (fun hlt ↦ absurd hlt (Nat.not_lt.mpr hj)) id
    · by_cases hjs : j.1 < s
      · exact Or.inl hjs
      · exact Or.inr (h2 j (Nat.le_of_not_lt hjs))

lemma buildAndValidateTable_sound {C : List σ} {B : List (σ → ℕ)} {s : ℕ} {ord : List σ}
    {hord : ord.Nodup} {L : LabeledTable σ}
    (hset : ∀ v : σ, v ∈ ord ↔ v ∈ C)
    (hres : buildAndValidateTable C B s ord hord = some L) :
    L.IsNormalForm ∧ Set.range L.vars = {v : σ | v ∈ C} ∧
      ∀ (K : Type*) [CommSemiring K], L.ideal K = expIdeal C K B := by
  rw [buildAndValidateTable_def] at hres
  by_cases hs : s < ord.length
  · rw [dite_eq_left hs] at hres
    cases hlast : B.find? (fun α ↦ decide (suppCardOn C α = s + 1)) with
    | none => rw [hlast] at hres; cases hres
    | some αlast =>
      rw [hlast] at hres; dsimp only at hres
      by_cases hcond : checkTableConds C B s ord hord hs αlast = true
      · rw [dite_eq_left hcond] at hres
        let vars := listToEmb ord hord
        let T := candidateTable C B s ord hord hs αlast hcond
        by_cases hok : (checkTableNF T && checkTExpsMatch C B T vars) = true
        · rw [ite_eq_left hok] at hres
          cases hres
          simp only [Bool.and_eq_true] at hok
          obtain ⟨hnf, hmatch⟩ := hok
          have hT_nf : T.IsNormalForm := (checkTableNF_eq_true_iff T).mp hnf
          have hL_range : Set.range vars = {v : σ | v ∈ C} := by
            ext v; constructor
            · rintro ⟨j, rfl⟩; exact (hset _).mp (List.getElem_mem _)
            · intro hvC
              obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp ((hset v).mpr hvC)
              exact ⟨⟨k, hk⟩, hvk⟩
          refine ⟨(LabeledTable.mk_isNormalForm_iff _ _ _ _).mpr hT_nf, hL_range, fun K _ ↦ ?_⟩
          rcases subsingleton_or_nontrivial K with _ | _
          · exact Subsingleton.elim _ _
          · have hset_emb : ∀ v : σ, v ∈ Set.range vars ↔ v ∈ C := fun v ↦ by
              change v ∈ Set.range vars ↔ v ∈ {w : σ | w ∈ C}
              rw [hL_range]
            rw [checkTExpsMatch_eq_true_iff] at hmatch
            obtain ⟨h1, h2⟩ := hmatch
            refine le_antisymm ?_ ?_
            · rw [LabeledTable.mk_ideal, (Table.isMonomialIdeal_labeledIdeal T vars
                  (K := K)).eq_span_minimalMonomialExponents, Ideal.span_le]
              rintro _ ⟨γ, hγ, rfl⟩
              rw [Table.minimalMonomialExponents_labeledIdeal_eq] at hγ
              obtain ⟨α₀, hα₀, rfl⟩ := hγ
              obtain ⟨⟨⟨r, j⟩, hrj⟩, hne, rfl⟩ :=
                hT_nf.mem_minimalMonomialExponents_ideal_iff.mp hα₀
              rw [Table.genAlpha_apply] at hne
              obtain ⟨α, hαB, heq⟩ :=
                h1 _ ((mem_tableGenExps_iff T vars _).mpr ⟨r, j, hrj, hne, rfl⟩)
              rw [← expFunToFinsupp_genExpFun T vars hset_emb r j,
                expFunToFinsupp_eq_iff.mpr heq, expIdeal_def]
              exact Ideal.subset_span ⟨_, ⟨α, hαB, rfl⟩, rfl⟩
            · rw [expIdeal_def, Ideal.span_le]
              rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
              obtain ⟨_, hmem, heq⟩ := h2 β hβ
              obtain ⟨r, j, hrj, _, rfl⟩ := (mem_tableGenExps_iff T vars _).mp hmem
              rw [expFunToFinsupp_eq_iff.mpr heq,
                expFunToFinsupp_genExpFun T vars hset_emb r j,
                LabeledTable.mk_ideal, Table.labeledIdeal_eq_span_monomial]
              exact Ideal.subset_span ⟨_, ⟨⟨(r, j), hrj⟩, Set.mem_univ _, rfl⟩, rfl⟩
        · rw [ite_eq_right hok] at hres; cases hres
      · rw [dite_eq_right hcond] at hres; cases hres
  · rw [dite_eq_right hs] at hres; cases hres

lemma classifyCompOn_sound {C : List σ} {hC : C.Nodup} {B_C : List (σ → ℕ)} {L : LabeledTable σ}
    (hres : classifyCompOn C hC B_C = some L) :
    L.IsNormalForm ∧ Set.range L.vars = {v : σ | v ∈ C} ∧
      ∀ (K : Type*) [CommSemiring K], L.ideal K = expIdeal C K B_C := by
  rw [classifyCompOn_def] at hres
  by_cases h0 : C.length = 0
  · simp [h0] at hres
  · by_cases h1 : C.length = 1
    · rw [dite_eq_right h0, dite_eq_left h1] at hres
      obtain ⟨v, hCv⟩ := List.length_eq_one_iff.mp h1
      have hv_eq : C[0]'(by omega) = v := by simp [hCv]
      simp only [hv_eq] at hres
      split_ifs at hres with hok
      · cases hres
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true] at hok
        obtain ⟨⟨hdpos, hne⟩, hall⟩ := hok
        rw [decide_eq_true_eq] at hdpos
        refine ⟨(LabeledTable.singleton_isNormalForm_iff v _).mpr hdpos, ?_, fun K _ ↦ ?_⟩
        · rw [LabeledTable.range_singleton_vars, hCv]; simp
        · rw [LabeledTable.singleton_ideal, expIdeal_def]
          have himg : (expFunToFinsupp C '' {α : σ → ℕ | α ∈ B_C}) =
              {Finsupp.single v (purePowerDegOn [v] B_C v)} := by
            ext δ; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨α, hα, rfl⟩
              have heq := expEqOn_eq_true_iff.mp (hall α hα) v List.mem_cons_self
              simp only [↓reduceIte] at heq
              ext w
              by_cases hw : w = v
              · subst hw; rw [expFunToFinsupp_apply_of_mem _ (by simp [hCv]),
                  Finsupp.single_eq_same]; exact heq.symm
              · rw [expFunToFinsupp_apply_of_notMem _ (by simp [hCv, hw]),
                  Finsupp.single_eq_of_ne hw]
            · rintro rfl
              obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil B_C hne
              refine ⟨α, hα, Finsupp.ext fun w ↦ ?_⟩
              have heq := expEqOn_eq_true_iff.mp (hall α hα) v List.mem_cons_self
              simp only [↓reduceIte] at heq
              by_cases hw : w = v
              · subst hw; rw [expFunToFinsupp_apply_of_mem _ (by simp [hCv]),
                  Finsupp.single_eq_same]; exact heq.symm
              · rw [expFunToFinsupp_apply_of_notMem _ (by simp [hCv, hw]),
                  Finsupp.single_eq_of_ne hw]
          rw [himg, Set.image_singleton, X_pow_eq_monomial]
    · rw [dite_eq_right h0, dite_eq_right h1] at hres
      dsimp only at hres
      split_ifs at hres with hs
      · cases hfind : findConstrainedOrder (maxSuppMinusOneOn C B_C) C B_C <;> rw [hfind] at hres
        · simp at hres
        · dsimp only at hres
          split_ifs at hres with hcon
          · refine buildAndValidateTable_sound (fun v ↦ ?_) hres
            simp only [List.mem_append, List.mem_filter, Bool.not_eq_true',
              decide_eq_false_iff_not]
            exact ⟨fun h ↦ h.elim (fun hc ↦ hcon.2.2 v hc) (fun hu ↦ hu.1),
              fun hvC ↦ or_iff_not_imp_left.mpr fun h ↦ ⟨hvC, h⟩⟩

private lemma list_mapM_option_iff {α β : Type*} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys ↔ List.Forall₂ (fun x y ↦ f x = some y) xs ys
  | [], ys => by cases ys <;> simp [List.mapM_nil]
  | x :: xs', ys => by
    cases hfx : f x with
    | none =>
      simp only [List.mapM_cons, hfx, Option.pure_def, Option.bind_eq_bind, Option.bind_none,
        reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => simp [hfx] at h1
    | some y =>
      cases hxs : xs'.mapM f with
      | none =>
        have hnone : (x :: xs').mapM f = none := by
          simp [List.mapM_cons, hfx, hxs]
        rw [hnone]; constructor
        · intro h; cases h
        · intro h
          cases h with
          | cons _ h2 =>
            exact absurd ((list_mapM_option_iff f xs' _).mpr h2) (by simp [hxs])
      | some ys' =>
        have hsome : (x :: xs').mapM f = some (y :: ys') := by
          simp [List.mapM_cons, hfx, hxs]
        rw [hsome]; constructor
        · intro h
          cases Option.some.inj h
          exact List.Forall₂.cons hfx ((list_mapM_option_iff f xs' ys').mp hxs)
        · intro h
          cases h with
          | cons h1 h2 =>
            cases Option.some.inj (hfx.symm.trans h1)
            cases Option.some.inj (((list_mapM_option_iff f xs' _).mpr h2).symm.trans hxs)
            rfl

private lemma forall₂_mem_right {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hxy hrest ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hR⟩ := ih hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hR⟩

private lemma forall₂_mem_left {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hxy hrest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hR⟩ := ih hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

lemma classifyProperComps_combinatorial {V : List σ} (hV : V.Nodup) {B : List (σ → ℕ)}
    {Ls : List (LabeledTable σ)} (hres : classifyProperComps V B = some Ls) :
    (∀ L ∈ Ls, L.IsNormalForm) ∧
    Ls.Pairwise (fun L₁ L₂ ↦ Disjoint (Set.range L₁.vars) (Set.range L₂.vars)) ∧
    (⋃ L ∈ Ls, Set.range L.vars) = {v : σ | v ∈ V} := by
  rw [classifyProperComps_def] at hres
  dsimp only at hres
  split_ifs at hres with hbad
  have hspec := splitComps_spec hV (minimalizeOn V B) (fun _ _ hadj ↦ minimalizeOn_adjOn_mem hadj)
  have hrel := (list_mapM_option_iff _ _ _).mp hres
  have hcomp_rel : List.Forall₂ (fun C L ↦ L.IsNormalForm ∧ Set.range L.vars = {v : σ | v ∈ C})
      (splitComps V (minimalizeOn V B)) Ls := by
    refine hrel.imp fun {C L} hCL ↦ ?_
    split_ifs at hCL with hC
    · exact ⟨(classifyCompOn_sound.{_, 0} hCL).1, (classifyCompOn_sound.{_, 0} hCL).2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨C, _, hCL⟩ := forall₂_mem_right hcomp_rel hL
    exact hCL.1
  · have hdisj_comps : (splitComps V (minimalizeOn V B)).Pairwise
        (fun C₁ C₂ ↦ Disjoint {v : σ | v ∈ C₁} {v : σ | v ∈ C₂}) :=
      hspec.2.1.imp fun h ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ h x ⟨hx₁, hx₂⟩
    clear hrel hres
    generalize splitComps V (minimalizeOn V B) = Cs at hcomp_rel hdisj_comps
    induction hcomp_rel with
    | nil => exact .nil
    | @cons C Cs' L Ls' hCL _ ih =>
      rw [List.pairwise_cons] at hdisj_comps ⊢
      refine ⟨fun L' hL' ↦ ?_, ih hdisj_comps.2⟩
      obtain ⟨C', hC', hC'L'⟩ := forall₂_mem_right ‹_› hL'
      rw [hCL.2, hC'L'.2]
      exact hdisj_comps.1 C' hC'
  · ext v; simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨L, hL, hvL⟩
      obtain ⟨C, hC, hCL⟩ := forall₂_mem_right hcomp_rel hL
      rw [hCL.2] at hvL
      exact (hspec.1 C hC).2.2.1 v hvL
    · intro hvV
      obtain ⟨C, hC, hvC⟩ := (hspec.2.2 v).mp hvV
      obtain ⟨L, hL, hCL⟩ := forall₂_mem_left hcomp_rel hC
      exact ⟨L, hL, hCL.2.symm ▸ hvC⟩

lemma classifyProperComps_sound {V : List σ} (hV : V.Nodup) {B : List (σ → ℕ)}
    {Ls : List (LabeledTable σ)} (hres : classifyProperComps V B = some Ls) :
    (∀ L ∈ Ls, L.IsNormalForm) ∧
    Ls.Pairwise (fun L₁ L₂ ↦ Disjoint (Set.range L₁.vars) (Set.range L₂.vars)) ∧
    (⋃ L ∈ Ls, Set.range L.vars) = {v : σ | v ∈ V} ∧
    ∀ (K : Type*) [CommSemiring K],
      (Ls.map (fun L ↦ L.ideal K)).foldr (· ⊔ ·) ⊥ = expIdeal V K B := by
  obtain ⟨hnf, hpw, hunion⟩ := classifyProperComps_combinatorial hV hres
  refine ⟨hnf, hpw, hunion, fun K _ ↦ ?_⟩
  rw [classifyProperComps_def] at hres
  dsimp only at hres
  split_ifs at hres with hbad
  rw [Bool.or_eq_true] at hbad; push Not at hbad
  have hnounit : hasUnitGen V (minimalizeOn V B) = false := Bool.eq_false_iff.mpr hbad.1
  have hspec := splitComps_spec hV (minimalizeOn V B) (fun _ _ hadj ↦ minimalizeOn_adjOn_mem hadj)
  have hrel := (list_mapM_option_iff _ _ _).mp hres
  have hid_rel : List.Forall₂ (fun C L ↦ L.ideal K = expIdeal C K
      ((minimalizeOn V B).filter (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C)))))
      (splitComps V (minimalizeOn V B)) Ls := by
    refine hrel.imp fun {C L} hCL ↦ ?_
    split_ifs at hCL with hC
    · exact (classifyCompOn_sound hCL).2.2 K
  have hL_le : ∀ L ∈ Ls, L.ideal K ≤ expIdeal V K (minimalizeOn V B) := fun L hL ↦ by
    obtain ⟨C, hC, hCL⟩ := forall₂_mem_right hid_rel hL
    rw [hCL, expIdeal_def, Ideal.span_le]
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    obtain ⟨hαmin, hαC⟩ := List.mem_filter.mp hα
    simp only [List.all_eq_true, decide_eq_true_eq] at hαC
    have heq_fin : expFunToFinsupp C α = expFunToFinsupp V α := Finsupp.ext fun w ↦ by
      by_cases hwC : w ∈ C
      · rw [expFunToFinsupp_apply_of_mem _ hwC,
          expFunToFinsupp_apply_of_mem _ ((hspec.1 C hC).2.2.1 w hwC)]
      · rw [expFunToFinsupp_apply_of_notMem _ hwC]
        by_cases hwV : w ∈ V
        · rw [expFunToFinsupp_apply_of_mem _ hwV]
          by_contra hne
          exact hwC (hαC w hwV (Nat.pos_of_ne_zero (Ne.symm hne)))
        · rw [expFunToFinsupp_apply_of_notMem _ hwV]
    rw [heq_fin, expIdeal_def]
    exact Ideal.subset_span ⟨_, ⟨α, hαmin, rfl⟩, rfl⟩
  have hsup_le : (Ls.map (fun L ↦ L.ideal K)).foldr (· ⊔ ·) ⊥ ≤ expIdeal V K B := by
    rw [← expIdeal_minimalizeOn_eq V K B]
    have hfold : ∀ (xs : List (LabeledTable σ)),
        (∀ L ∈ xs, L.ideal K ≤ expIdeal V K (minimalizeOn V B)) →
        (xs.map (fun L ↦ L.ideal K)).foldr (· ⊔ ·) ⊥ ≤ expIdeal V K (minimalizeOn V B) := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons L xs' ih =>
        exact sup_le (hxs L List.mem_cons_self)
          (ih fun L' hL' ↦ hxs L' (List.mem_cons_of_mem L hL'))
    exact hfold Ls hL_le
  have hBmin_le : expIdeal V K B ≤ (Ls.map (fun L ↦ L.ideal K)).foldr (· ⊔ ·) ⊥ := by
    rw [← expIdeal_minimalizeOn_eq V K B, expIdeal_def, Ideal.span_le]
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    have hex_v : ∃ v ∈ V, 0 < α v := by
      by_contra hno; push Not at hno
      have hunit : hasUnitGen V (minimalizeOn V B) = true :=
        hasUnitGen_eq_true_iff.mpr ⟨α, hα, fun v hv ↦ Nat.eq_zero_of_le_zero (hno v hv)⟩
      rw [hunit] at hnounit; exact Bool.false_ne_true hnounit.symm
    obtain ⟨v, hvV, hvpos⟩ := hex_v
    obtain ⟨C, hC, hvC⟩ := (hspec.2.2 v).mp hvV
    obtain ⟨L, hL, hCL⟩ := forall₂_mem_left hid_rel hC
    have hαC : α ∈ (minimalizeOn V B).filter
        (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C))) := by
      refine List.mem_filter.mpr
        ⟨hα, List.all_eq_true.mpr fun w _ ↦ decide_eq_true_eq.mpr fun hw ↦ ?_⟩
      by_cases hwv : w = v
      · exact hwv ▸ hvC
      · have hadj : adjOn (minimalizeOn V B) v w = true :=
          adjOn_eq_true_iff.mpr ⟨Ne.symm hwv, α, hα, hvpos, hw⟩
        exact (hspec.1 C hC).2.2.2.1 v hvC w hadj
    have heq_fin : expFunToFinsupp V α = expFunToFinsupp C α := Finsupp.ext fun w ↦ by
      by_cases hwC : w ∈ C
      · rw [expFunToFinsupp_apply_of_mem _ ((hspec.1 C hC).2.2.1 w hwC),
          expFunToFinsupp_apply_of_mem _ hwC]
      · rw [expFunToFinsupp_apply_of_notMem _ hwC]
        by_cases hwV : w ∈ V
        · rw [expFunToFinsupp_apply_of_mem _ hwV]
          by_contra hne
          exact hwC ((List.all_eq_true.mp (List.mem_filter.mp hαC).2 w hwV |> of_decide_eq_true)
            (Nat.pos_of_ne_zero hne))
        · rw [expFunToFinsupp_apply_of_notMem _ hwV]
    have hmemL : monomial (expFunToFinsupp V α) (1 : K) ∈ L.ideal K := by
      rw [hCL, heq_fin, expIdeal_def]
      exact Ideal.subset_span ⟨_, ⟨α, hαC, rfl⟩, rfl⟩
    have hle_fold : ∀ (xs : List (LabeledTable σ)), L ∈ xs →
        L.ideal K ≤ (xs.map (fun A ↦ A.ideal K)).foldr (· ⊔ ·) ⊥ := by
      intro xs hLxs; induction xs with
      | nil => cases hLxs
      | cons A xs' ih =>
        rcases List.mem_cons.mp hLxs with rfl | hLxs'
        · exact le_sup_left
        · exact (ih hLxs').trans le_sup_right
    exact hle_fold Ls hL hmemL
  exact le_antisymm hsup_le hBmin_le

/-- Construct a verified normal-form `GenTable σ` from variable list `V` (`V.Nodup`, `∀ v, v ∈ V`)
and exponent list `B`, returning `none` if `expIdeal V K B` is not a proper table ideal. -/
@[expose] def classifyProperTableOn (V : List σ) (hV : V.Nodup) (hVall : ∀ v : σ, v ∈ V)
    (B : List (σ → ℕ)) : Option (GenTable σ) :=
  match hres : classifyProperComps V B with
  | none => none
  | some Ls => some
    { components := Ls
      pairwise_disjoint := (classifyProperComps_combinatorial hV hres).2.1
      iUnion_vars_eq_univ := by
        rw [(classifyProperComps_combinatorial hV hres).2.2]
        exact Set.eq_univ_of_forall hVall }

/-- Variable bijection between `Fin V.length` and `σ` when `V.Nodup` and `∀ v, v ∈ V`. -/
@[expose] def topGenVars (V : List σ) (hV : V.Nodup) (hVall : ∀ v : σ, v ∈ V) :
    Fin V.length ≃ σ where
  toFun i := V[i.1]
  invFun v := ⟨V.idxOf v, List.idxOf_lt_length_iff.mpr (hVall v)⟩
  left_inv i := Fin.ext (hV.getElem_inj_iff.mp
    (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem _))))
  right_inv v := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hVall v))

/-- Construct the `(0, V.length)` generalised table generating `⊤` when `V ≠ []`. -/
@[expose] def topGenTable (V : List σ) (hV : V.Nodup) (hVall : ∀ v : σ, v ∈ V) (hne : V ≠ []) :
    GenTable σ :=
  GenTable.ofSingle (Table.zeroColors (List.length_pos_of_ne_nil hne) (fun _ ↦ 0))
    (topGenVars V hV hVall)

lemma topGenTable_ideal (K : Type*) [CommSemiring K] {V : List σ} (hV : V.Nodup)
    (hVall : ∀ v : σ, v ∈ V) (hne : V ≠ []) :
    (topGenTable V hV hVall hne).ideal K = ⊤ := by
  dsimp only [topGenTable]
  rw [GenTable.ofSingle_ideal, Ideal.eq_top_iff_one]
  simpa using (Table.zeroColors (List.length_pos_of_ne_nil hne)
    (fun _ ↦ 0)).X_pow_topEntry_mem_labeledIdeal (K := K)
    (topGenVars V hV hVall).toEmbedding ⟨0, List.length_pos_of_ne_nil hne⟩

/-- Construct a verified `GenTable σ` for any table ideal (proper or `⊤` when `V ≠ []`). -/
@[expose] def classifyTableOn (V : List σ) (hV : V.Nodup) (hVall : ∀ v : σ, v ∈ V)
    (B : List (σ → ℕ)) : Option (GenTable σ) :=
  let Bmin := minimalizeOn V B
  if hasUnitGen V Bmin then
    if hne : V = [] then none else some (topGenTable V hV hVall hne)
  else classifyProperTableOn V hV hVall B

lemma classifyTableOn_def (V : List σ) (hV : V.Nodup) (hVall : ∀ v : σ, v ∈ V)
    (B : List (σ → ℕ)) :
    classifyTableOn V hV hVall B =
      let Bmin := minimalizeOn V B
      if hasUnitGen V Bmin then
        if hne : V = [] then none else some (topGenTable V hV hVall hne)
      else classifyProperTableOn V hV hVall B := rfl

/-- Soundness of `classifyProperTableOn`: any returned `G` is in normal form and generates
`expIdeal V K B`. -/
theorem classifyProperTableOn_sound {V : List σ} {hV : V.Nodup} {hVall : ∀ v : σ, v ∈ V}
    {B : List (σ → ℕ)} {G : GenTable σ}
    (hres : classifyProperTableOn V hV hVall B = some G) :
    G.IsNormalForm ∧ ∀ (K : Type*) [CommSemiring K], G.ideal K = expIdeal V K B := by
  dsimp only [classifyProperTableOn] at hres
  split at hres
  · simp at hres
  · rename_i Ls hcomps
    cases hres
    have hs := classifyProperComps_sound hV hcomps
    refine ⟨GenTable.isNormalForm_iff.mpr hs.1, fun K _ ↦ ?_⟩
    rw [GenTable.ideal_def]; exact hs.2.2.2 K

lemma classifyProperTableOn_isSome_iff {V : List σ} {hV : V.Nodup} {hVall : ∀ v : σ, v ∈ V}
    {B : List (σ → ℕ)} :
    (classifyProperTableOn V hV hVall B).isSome ↔ (classifyProperComps V B).isSome := by
  dsimp only [classifyProperTableOn]
  split <;> simp_all

/-- Soundness of `classifyTableOn`: any returned `G` generates `expIdeal V K B`. -/
theorem classifyTableOn_sound {V : List σ} {hV : V.Nodup} {hVall : ∀ v : σ, v ∈ V}
    {B : List (σ → ℕ)} {G : GenTable σ}
    (hres : classifyTableOn V hV hVall B = some G) (K : Type*) [CommSemiring K] :
    G.ideal K = expIdeal V K B := by
  dsimp only [classifyTableOn] at hres
  by_cases hunit : hasUnitGen V (minimalizeOn V B) = true
  · rw [ite_eq_left hunit] at hres
    by_cases hne : V = []
    · simp [hne] at hres
    · rw [dite_eq_right hne] at hres
      cases hres
      rw [topGenTable_ideal K, ← expIdeal_minimalizeOn_eq V K B,
        expIdeal_eq_top_of_hasUnitGen K hunit]
  · rw [ite_eq_right hunit] at hres
    exact (classifyProperTableOn_sound hres).2 K

lemma classifyTableOn_isSome_iff {V : List σ} {hV : V.Nodup} {hVall : ∀ v : σ, v ∈ V}
    {B : List (σ → ℕ)} :
    (classifyTableOn V hV hVall B).isSome ↔ isTableIdealOn V B = true := by
  rw [isTableIdealOn_def]
  dsimp only [classifyTableOn]
  by_cases hunit : hasUnitGen V (minimalizeOn V B) = true
  · simp only [hunit, ↓reduceIte]
    by_cases hne : V = []
    · subst hne; simp
    · simp [hne]
  · simp only [hunit, ↓reduceIte, Bool.false_eq_true]
    rw [classifyProperTableOn_isSome_iff, classifyProperComps_def]
    simp only [hunit, Bool.false_or]
    by_cases hpow : hasAllPurePowers V (minimalizeOn V B) = true
    · simp only [hpow, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      induction (splitComps V (minimalizeOn V B)) with
      | nil => simp
      | cons C Cs ih =>
        by_cases hC : C.Nodup
        · cases hc : classifyCompOn C hC ((minimalizeOn V B).filter
              (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C)))) with
          | none =>
            rw [List.mapM_cons, List.all_cons]
            simp only [dite_eq_left hC, hc, Option.pure_def, Option.bind_eq_bind,
              Option.bind_none, Option.isSome_none, Bool.false_and]
          | some L =>
            rw [List.mapM_cons, List.all_cons]
            simp only [dite_eq_left hC, hc, Option.pure_def, Option.bind_eq_bind,
              Option.isSome_some, Bool.true_and]
            cases htail : Cs.mapM (fun C ↦ if hC : C.Nodup then
                classifyCompOn C hC ((minimalizeOn V B).filter
                  (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C)))) else none) with
            | none => rw [← ih, htail]; simp
            | some Ls => rw [← ih, htail]; simp
        · simp [hC]
    · simp [hpow]

/-- Soundness of `isTableIdealOn`: `isTableIdealOn V B = true` implies
`IsTableIdeal (expIdeal V K B)` when `V.Nodup` and `∀ v, v ∈ V`. -/
theorem isTableIdealOn_sound {V : List σ} (hV : V.Nodup) (hVall : ∀ v : σ, v ∈ V)
    {B : List (σ → ℕ)} (h : isTableIdealOn V B = true) (K : Type*) [CommSemiring K] :
    IsTableIdeal (expIdeal V K B) := by
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp
    ((classifyTableOn_isSome_iff (hV := hV) (hVall := hVall)).mpr h)
  rw [isTableIdeal_iff]
  exact ⟨G, classifyTableOn_sound hG K⟩

/-- Computable proper-table classifier over `Fin n`. -/
@[expose] def classifyProperTableFin (n : ℕ) (B : List (Fin n → ℕ)) : Option (GenTable (Fin n)) :=
  classifyProperTableOn (List.finRange n) (List.nodup_finRange n) (fun v ↦ List.mem_finRange v) B

/-- Computable table classifier over `Fin n`. -/
@[expose] def classifyTableFin (n : ℕ) (B : List (Fin n → ℕ)) : Option (GenTable (Fin n)) :=
  classifyTableOn (List.finRange n) (List.nodup_finRange n) (fun v ↦ List.mem_finRange v) B

/-- Computable table-ideal decision predicate over `Fin n`. -/
@[expose] def isTableIdealFin (n : ℕ) (B : List (Fin n → ℕ)) : Bool :=
  isTableIdealOn (List.finRange n) B

lemma classifyProperTableFin_def (n : ℕ) (B : List (Fin n → ℕ)) :
    classifyProperTableFin n B =
      classifyProperTableOn (List.finRange n) (List.nodup_finRange n)
        (fun v ↦ List.mem_finRange v) B := rfl

lemma classifyTableFin_def (n : ℕ) (B : List (Fin n → ℕ)) :
    classifyTableFin n B =
      classifyTableOn (List.finRange n) (List.nodup_finRange n)
        (fun v ↦ List.mem_finRange v) B := rfl

lemma isTableIdealFin_def (n : ℕ) (B : List (Fin n → ℕ)) :
    isTableIdealFin n B = isTableIdealOn (List.finRange n) B := rfl

theorem classifyProperTableFin_sound {n : ℕ} {B : List (Fin n → ℕ)} {G : GenTable (Fin n)}
    (hres : classifyProperTableFin n B = some G) :
    G.IsNormalForm ∧ ∀ (K : Type*) [CommSemiring K], G.ideal K = expIdeal (List.finRange n) K B :=
  classifyProperTableOn_sound hres

theorem classifyTableFin_sound {n : ℕ} {B : List (Fin n → ℕ)} {G : GenTable (Fin n)}
    (hres : classifyTableFin n B = some G) (K : Type*) [CommSemiring K] :
    G.ideal K = expIdeal (List.finRange n) K B :=
  classifyTableOn_sound hres K

theorem isTableIdealFin_sound {n : ℕ} {B : List (Fin n → ℕ)}
    (h : isTableIdealFin n B = true) (K : Type*) [CommSemiring K] :
    IsTableIdeal (expIdeal (List.finRange n) K B) :=
  isTableIdealOn_sound (List.nodup_finRange n) (fun v ↦ List.mem_finRange v) h K

end ValidationSoundness

end Papers.arxiv_2109_11417
