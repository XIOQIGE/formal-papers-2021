module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyna Hulett, Shubham Chandak, Mary
   Wootters, "On Coding for an Abstracted Nanopore Channel for DNA Storage", arXiv:2102.01839
   (v1), https://arxiv.org/abs/2102.01839. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01839.Defs
public import Papers.arxiv_2102_01839.CapacityBounds

/-!
# Section 5.1: "Block" Encoding (`arXiv:2102.01839v1`)

This module formalizes Section 5.1 ("Block" Encoding, `writeup.tex:389-426`) of
*On Coding for an Abstracted Nanopore Channel for DNA Storage* (`arXiv:2102.01839v1`):

* Computable enumeration `allStrands ℓ` of `{A, C, G, T}^ℓ` with length `4^ℓ`, duplicate-freeness,
  and full coverage.
* Computable preprocessing table `BlockCodeTable` / `buildBlockTable` (`writeup.tex:412-414`)
  constructing array `E` and lookup keys `D` in `(ℓ - k + 1) * 4^ℓ ≤ ℓ * 4^ℓ` tracked `f`-window
  evaluations, defining the computable block alphabet `blockAlphabet f hkl` (`IsBlockAlphabet`).
* Computable step-counted multi-block encoder `blockEncodeWithSteps` (`B * ℓ` base writes) and
  decoder `blockDecodeWithSteps` (`B * (ℓ - k + 2) ≤ 2 * (B * ℓ)` steps), with exact round-trip
  recovery `blockDecode_feval_blockEncode`.
* **Theorem 5** (`blockRate_ge_of_lower_bound`, `blockRate_ge_capacity_sub`,
  `exists_block_coding_scheme`): quantitative rate bound `C_f(ℓ) ≥ C_f - ε` for
  `ℓ = max k ⌈c_f / ε⌉₊` with sharp preprocessing bound
  `O_f((1 / ε) * 4 ^ (c_f / ε))` where `c_f = C_f * (k - 1)` (recovering `O_f((1 / ε) * 4^(1 / ε))`
  when `c_f ≤ 1`).
* **Case 1 Erratum Counterexample** (`block_preprocessing_not_bigO_four_pow_inv_eps`): for the
  balanced mapping `bestCaseMapGeFour 2 4` (`k = 2, b = 4, C_f = 2`), every block length `ℓ ≥ 2`
  achieving rate `C_f - ε` satisfies `ℓ ≥ 2 / ε`, so preprocessing work grows as
  `Ω((1 / ε) 4^(2 / ε))` and is not `O_f((1 / ε) 4^(1 / ε))` as written in `writeup.tex:395, 414`.
* Worked example (`writeup.tex:419-425`): exact block length formula `ℓ = (k - 1) log₂ b / ε`
  when all readouts are achievable, instantiated on `bestCaseMapTwo 2` at `ε = 1 / 10 ⟹ ℓ = 10`.
-/

public section

namespace Papers.arxiv_2102_01839

open Filter Topology Finset

/-!
## Computable Strand Enumeration and Block Code Table (`writeup.tex:412-414`)
-/

/-- The four DNA nucleotide bases listed in canonical order `[A, C, G, T]`. -/
def dnaBasesList : List DNABase := [.A, .C, .G, .T]

theorem mem_dnaBasesList (x : DNABase) : x ∈ dnaBasesList := by
  cases x <;> simp [dnaBasesList]

theorem nodup_dnaBasesList : dnaBasesList.Nodup := by
  decide

@[simp]
theorem length_dnaBasesList : dnaBasesList.length = 4 := by
  rfl

/-- Prepends a single DNA base `x` to a length-`ℓ` strand `s` to form a length-`(ℓ + 1)` strand. -/
def consStrand {ℓ : ℕ} (x : DNABase) (s : Strand ℓ) : Strand (ℓ + 1)
  | ⟨0, _⟩ => x
  | ⟨i + 1, hi⟩ => s ⟨i, by omega⟩

@[simp]
theorem consStrand_zero {ℓ : ℕ} (x : DNABase) (s : Strand ℓ) :
    consStrand x s 0 = x := by
  rfl

@[simp]
theorem consStrand_succ {ℓ : ℕ} (x : DNABase) (s : Strand ℓ) (i : Fin ℓ) :
    consStrand x s ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = s i := by
  rfl

theorem consStrand_injective_right {ℓ : ℕ} (x : DNABase) :
    Function.Injective (consStrand (ℓ := ℓ) x) := by
  intro s₁ s₂ hEq
  funext i
  have hi := congrFun hEq ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  simpa using hi

theorem consStrand_ne_of_head_ne {ℓ : ℕ} {x₁ x₂ : DNABase} (hx : x₁ ≠ x₂)
    (s₁ s₂ : Strand ℓ) :
    consStrand x₁ s₁ ≠ consStrand x₂ s₂ := by
  intro hEq
  have h0 := congrFun hEq ⟨0, Nat.succ_pos ℓ⟩
  exact hx h0

/-- Computable enumeration of all `4 ^ ℓ` DNA strands of length `ℓ`. -/
def allStrands : (ℓ : ℕ) → List (Strand ℓ)
  | 0 => [fun i => Fin.elim0 i]
  | ℓ + 1 => dnaBasesList.flatMap fun x => (allStrands ℓ).map (consStrand x)

@[simp]
theorem length_allStrands : ∀ ℓ : ℕ, (allStrands ℓ).length = 4 ^ ℓ
  | 0 => rfl
  | ℓ + 1 => by
      simp only [allStrands, List.length_flatMap, List.length_map, length_allStrands ℓ,
        dnaBasesList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring

theorem nodup_allStrands : ∀ ℓ : ℕ, (allStrands ℓ).Nodup
  | 0 => List.nodup_singleton _
  | ℓ + 1 => by
      rw [allStrands, List.nodup_flatMap]
      refine ⟨fun x _ => (nodup_allStrands ℓ).map (consStrand_injective_right x), ?_⟩
      refine nodup_dnaBasesList.imp_of_mem ?_
      intro x₁ x₂ _ _ hne s hs₁ hs₂
      rcases List.mem_map.mp hs₁ with ⟨s₁, _, rfl⟩
      rcases List.mem_map.mp hs₂ with ⟨s₂, _, hEq⟩
      exact consStrand_ne_of_head_ne hne s₁ s₂ hEq.symm

theorem mem_allStrands : ∀ {ℓ : ℕ} (s : Strand ℓ), s ∈ allStrands ℓ
  | 0, s => by
      have hs : s = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hs, allStrands]
      exact List.mem_cons_self
  | ℓ + 1, s => by
      rw [allStrands, List.mem_flatMap]
      refine ⟨s ⟨0, Nat.succ_pos ℓ⟩, mem_dnaBasesList _, List.mem_map.mpr ?_⟩
      refine ⟨fun i => s ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, mem_allStrands _, ?_⟩
      funext ⟨i, hi⟩
      cases i with
      | zero => rfl
      | succ j => rfl

/-- **Block Alphabet `Σ(ℓ)` (`writeup.tex:390`)**:
A subset `Sigma ⊆ {A,C,G,T}^ℓ` is a valid block alphabet of block length `ℓ ≥ k` for `f` if
`f*` restricted to `Sigma` is injective and its image equals the set of all achievable current
readouts of length `ℓ - k + 1`. -/
def IsBlockAlphabet {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (Sigma : Finset (Strand ℓ)) : Prop :=
  Set.InjOn (feval f hkl) (Sigma : Set (Strand ℓ)) ∧
    Sigma.image (feval f hkl) = achievableReadouts f hkl

@[simp]
theorem isBlockAlphabet_iff {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (Sigma : Finset (Strand ℓ)) :
    IsBlockAlphabet f hkl Sigma ↔
      Set.InjOn (feval f hkl) (Sigma : Set (Strand ℓ)) ∧
        Sigma.image (feval f hkl) = achievableReadouts f hkl := by
  rfl

theorem isBlockAlphabet_def {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (Sigma : Finset (Strand ℓ)) :
    IsBlockAlphabet f hkl Sigma ↔
      Set.InjOn (feval f hkl) (Sigma : Set (Strand ℓ)) ∧
        Sigma.image (feval f hkl) = achievableReadouts f hkl := by
  rfl

/-- Precomputed block-coding lookup table `(E, D)` (`writeup.tex:412-414`):
`entries` stores representative `(strand, readout)` pairs (array `E` paired with readout keys
for lookup table `D`), and `windowEvals` tracks the exact number of `f`-window evaluations
performed while scanning `allStrands ℓ`. -/
structure BlockCodeTable {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) where
  /-- Array `E` of representative length-`ℓ` strands paired with their readout keys in `D`. -/
  entries : List (Strand ℓ × Readout b (ℓ - k + 1))
  /-- Number of `f`-window evaluations accumulated while building `entries`. -/
  windowEvals : ℕ

/-- Single scan step of the preprocessing algorithm (`writeup.tex:414`): evaluates `f*(s)` using
`ℓ - k + 1` window evaluations and appends `(s, f*(s))` if `f*(s)` is not yet present in `D`. -/
def blockTableStep {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (acc : BlockCodeTable f hkl) (s : Strand ℓ) : BlockCodeTable f hkl :=
  let c : Readout b (ℓ - k + 1) := feval f hkl s
  let evals := acc.windowEvals + (ℓ - k + 1)
  if acc.entries.any (fun e => decide (e.2 = c)) then
    ⟨acc.entries, evals⟩
  else
    ⟨acc.entries ++ [(s, c)], evals⟩

/-- **Computable Block-Code Preprocessing (`writeup.tex:412-414`)**:
Scans every strand `s ∈ allStrands ℓ`, computes `f*(s)` in `ℓ - k + 1` window evaluations, and
records the first representative strand for each distinct readout in `(E, D)`. -/
def buildBlockTable {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) :
    BlockCodeTable f hkl :=
  (allStrands ℓ).foldl (blockTableStep f hkl) ⟨[], 0⟩

private theorem foldl_blockTableStep_windowEvals {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) :
    ∀ (L : List (Strand ℓ)) (acc : BlockCodeTable f hkl),
      (L.foldl (blockTableStep f hkl) acc).windowEvals =
        acc.windowEvals + L.length * (ℓ - k + 1)
  | [], acc => by simp
  | s :: ts, acc => by
      simp only [List.foldl_cons, foldl_blockTableStep_windowEvals f hkl ts, List.length_cons]
      have hstep : (blockTableStep f hkl acc s).windowEvals = acc.windowEvals + (ℓ - k + 1) := by
        dsimp [blockTableStep]
        split_ifs <;> rfl
      rw [hstep]
      ring

/-- The preprocessing scan performs exactly `(ℓ - k + 1) * 4 ^ ℓ` evaluations of `f`
(`writeup.tex:414`). -/
theorem buildBlockTable_windowEvals {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) :
    (buildBlockTable f hkl).windowEvals = (ℓ - k + 1) * 4 ^ ℓ := by
  rw [buildBlockTable, foldl_blockTableStep_windowEvals, length_allStrands]
  ring

/-- For `1 ≤ k ≤ ℓ`, preprocessing performs at most `ℓ * 4 ^ ℓ` evaluations of `f`
(`writeup.tex:414`). -/
theorem buildBlockTable_windowEvals_le {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) :
    (buildBlockTable f hkl).windowEvals ≤ ℓ * 4 ^ ℓ := by
  rw [buildBlockTable_windowEvals]
  exact Nat.mul_le_mul_right (4 ^ ℓ) (by omega)

private def BlockTableInv {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (entries : List (Strand ℓ × Readout b (ℓ - k + 1))) : Prop :=
  (∀ e ∈ entries, feval f hkl e.1 = e.2) ∧ (entries.map Prod.snd).Nodup

private theorem blockTableStep_inv {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (acc : BlockCodeTable f hkl) (s : Strand ℓ) (hinv : BlockTableInv f hkl acc.entries) :
    BlockTableInv f hkl (blockTableStep f hkl acc s).entries := by
  dsimp [blockTableStep]
  split_ifs with hany
  · exact hinv
  · refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hinv.1 e he
      · rcases List.mem_singleton.mp he with rfl
        rfl
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hinv.2, List.nodup_singleton _, ?_⟩
      intro c hc c' hc' hEq
      rcases List.mem_singleton.mp hc' with rfl
      subst hEq
      rcases List.mem_map.mp hc with ⟨e, he, heq⟩
      apply hany
      exact List.any_eq_true.mpr ⟨e, he, decide_eq_true heq⟩

private theorem foldl_blockTableStep_inv {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) :
    ∀ (L : List (Strand ℓ)) (acc : BlockCodeTable f hkl),
      BlockTableInv f hkl acc.entries →
      BlockTableInv f hkl (L.foldl (blockTableStep f hkl) acc).entries
  | [], _, hinv => hinv
  | s :: ts, acc, hinv =>
      foldl_blockTableStep_inv f hkl ts _ (blockTableStep_inv f hkl acc s hinv)

private theorem buildBlockTable_inv {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) :
    BlockTableInv f hkl (buildBlockTable f hkl).entries :=
  foldl_blockTableStep_inv f hkl (allStrands ℓ) ⟨[], 0⟩ ⟨by simp, List.nodup_nil⟩

private theorem blockTableStep_mem_snd {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (acc : BlockCodeTable f hkl) (s : Strand ℓ) (c : Readout b (ℓ - k + 1)) :
    c ∈ (blockTableStep f hkl acc s).entries.map Prod.snd ↔
      c ∈ acc.entries.map Prod.snd ∨ feval f hkl s = c := by
  dsimp [blockTableStep]
  split_ifs with hany
  · constructor
    · intro hc; exact Or.inl hc
    · rintro (hc | rfl)
      · exact hc
      · rcases List.any_eq_true.mp hany with ⟨e, he, hdec⟩
        rw [decide_eq_true_iff] at hdec
        exact List.mem_map.mpr ⟨e, he, hdec⟩
  · simp [List.map_append, eq_comm]

private theorem foldl_blockTableStep_mem_snd {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) :
    ∀ (L : List (Strand ℓ)) (acc : BlockCodeTable f hkl) (c : Readout b (ℓ - k + 1)),
      c ∈ (L.foldl (blockTableStep f hkl) acc).entries.map Prod.snd ↔
        c ∈ acc.entries.map Prod.snd ∨ ∃ s ∈ L, feval f hkl s = c
  | [], acc, c => by simp
  | s :: ts, acc, c => by
      rw [List.foldl_cons, foldl_blockTableStep_mem_snd f hkl ts, blockTableStep_mem_snd]
      simp [or_assoc]

theorem mem_buildBlockTable_snd_iff {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (c : Readout b (ℓ - k + 1)) :
    c ∈ (buildBlockTable f hkl).entries.map Prod.snd ↔ c ∈ achievableReadouts f hkl := by
  rw [buildBlockTable, foldl_blockTableStep_mem_snd, mem_achievableReadouts_iff]
  simp [mem_allStrands]

private theorem eq_of_mem_entries_snd_eq {α β : Type*} {entries : List (α × β)}
    (hnodup : (entries.map Prod.snd).Nodup)
    {e₁ e₂ : α × β} (he₁ : e₁ ∈ entries) (he₂ : e₂ ∈ entries) (hsnd : e₁.2 = e₂.2) :
    e₁ = e₂ := by
  induction entries with
  | nil => cases he₁
  | cons a tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
        rcases List.mem_cons.mp he₂ with rfl | he₂'
      · rfl
      · exfalso
        exact hnodup.1 (List.mem_map.mpr ⟨e₂, he₂', hsnd.symm⟩)
      · exfalso
        exact hnodup.1 (List.mem_map.mpr ⟨e₁, he₁', hsnd⟩)
      · exact ih hnodup.2 he₁' he₂'

/-- Canonical computable block alphabet `Σ(ℓ) ⊆ {A,C,G,T}^ℓ` built by `buildBlockTable`
(`writeup.tex:390, 412-414`). -/
def blockAlphabet {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) : Finset (Strand ℓ) :=
  ((buildBlockTable f hkl).entries.map Prod.fst).toFinset

/-- The computable block alphabet `blockAlphabet f hkl` satisfies `IsBlockAlphabet f hkl`. -/
theorem isBlockAlphabet_blockAlphabet {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) :
    IsBlockAlphabet f hkl (blockAlphabet f hkl) := by
  have hinv := buildBlockTable_inv f hkl
  refine ⟨?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hfeq
    rw [Finset.mem_coe, blockAlphabet, List.mem_toFinset, List.mem_map] at hs₁ hs₂
    rcases hs₁ with ⟨e₁, he₁, rfl⟩
    rcases hs₂ with ⟨e₂, he₂, rfl⟩
    have hsnd : e₁.2 = e₂.2 := by
      rw [← hinv.1 e₁ he₁, ← hinv.1 e₂ he₂, hfeq]
    exact congrArg Prod.fst (eq_of_mem_entries_snd_eq hinv.2 he₁ he₂ hsnd)
  · ext c
    simp only [blockAlphabet, Finset.mem_image, List.mem_toFinset, List.mem_map]
    rw [← mem_buildBlockTable_snd_iff f hkl c, List.mem_map]
    constructor
    · rintro ⟨s, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨e, he, (hinv.1 e he).symm⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.1, ⟨e, he, rfl⟩, hinv.1 e he⟩

/-- The lookup table `buildBlockTable f hkl` has exactly `readoutCount f (ℓ - k + 1)` entries
(for `1 ≤ k`). -/
theorem length_buildBlockTable_entries {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) :
    (buildBlockTable f hkl).entries.length = readoutCount f (ℓ - k + 1) := by
  have hinv := buildBlockTable_inv f hkl
  have htoFinset : ((buildBlockTable f hkl).entries.map Prod.snd).toFinset =
      achievableReadouts f hkl := by
    ext c
    rw [List.mem_toFinset, mem_buildBlockTable_snd_iff]
  calc (buildBlockTable f hkl).entries.length
      = ((buildBlockTable f hkl).entries.map Prod.snd).length := (List.length_map _).symm
    _ = ((buildBlockTable f hkl).entries.map Prod.snd).toFinset.card :=
        (List.toFinset_card_of_nodup hinv.2).symm
    _ = (achievableReadouts f hkl).card := by rw [htoFinset]
    _ = readoutCount f (ℓ - k + 1) := card_achievableReadouts_eq_readoutCount f hk hkl

private theorem buildBlockTable_entries_ne_nil {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ) :
    (buildBlockTable f hkl).entries ≠ [] := by
  intro hnil
  have hmem : feval f hkl (fun _ => .A) ∈ (buildBlockTable f hkl).entries.map Prod.snd :=
    (mem_buildBlockTable_snd_iff f hkl _).mpr
      ((mem_achievableReadouts_iff f hkl _).mpr ⟨fun _ => .A, rfl⟩)
  rw [hnil] at hmem
  cases hmem

/-- Every valid block alphabet `Sigma` has cardinality equal to
`(achievableReadouts f hkl).card`. -/
theorem IsBlockAlphabet.card_eq_card_achievableReadouts {k b ℓ : ℕ} {f : KMer k → Fin b}
    {hkl : k ≤ ℓ} {Sigma : Finset (Strand ℓ)} (hSigma : IsBlockAlphabet f hkl Sigma) :
    Sigma.card = (achievableReadouts f hkl).card := by
  rw [← hSigma.2, Finset.card_image_of_injOn hSigma.1]

/-- For `1 ≤ k ≤ ℓ`, every valid block alphabet `Sigma` has cardinality
`readoutCount f (ℓ - k + 1)` (`writeup.tex:391, 398`). -/
theorem IsBlockAlphabet.card_eq {k b ℓ : ℕ} {f : KMer k → Fin b}
    {hkl : k ≤ ℓ} {Sigma : Finset (Strand ℓ)} (hSigma : IsBlockAlphabet f hkl Sigma)
    (hk : 1 ≤ k) :
    Sigma.card = readoutCount f (ℓ - k + 1) := by
  rw [hSigma.card_eq_card_achievableReadouts, card_achievableReadouts_eq_readoutCount f hk hkl]

@[simp]
theorem card_blockAlphabet {k b ℓ : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k) (hkl : k ≤ ℓ) :
    (blockAlphabet f hkl).card = readoutCount f (ℓ - k + 1) :=
  (isBlockAlphabet_blockAlphabet f hkl).card_eq hk

/-- Every valid block alphabet `Sigma` is nonempty. -/
theorem IsBlockAlphabet.nonempty {k b ℓ : ℕ} {f : KMer k → Fin b}
    {hkl : k ≤ ℓ} {Sigma : Finset (Strand ℓ)} (hSigma : IsBlockAlphabet f hkl Sigma) :
    Sigma.Nonempty := by
  have hach : (achievableReadouts f hkl).Nonempty :=
    ⟨feval f hkl (fun _ => .A), (mem_achievableReadouts_iff f hkl _).mpr ⟨fun _ => .A, rfl⟩⟩
  rw [← hSigma.2] at hach
  exact hach.of_image

/-!
## Block Coding Rate and Computable Multi-Block Encoder / Decoder (`writeup.tex:391, 416`)
-/

/-- **Block Coding Rate `C_f(ℓ)` (`writeup.tex:391`)**:
The rate (in bits per base) achieved by block coding with block length `ℓ` is
$$C_f(\ell) = \frac{\log_2 (\mathrm{readoutCount}\ f\ (\ell - k + 1))}{\ell}
  = \frac{\log_2 |\Sigma(\ell)|}{\ell}.$$ -/
noncomputable def blockRate {k b : ℕ} (f : KMer k → Fin b) (ℓ : ℕ) : ℝ :=
  Real.logb 2 (readoutCount f (ℓ - k + 1) : ℝ) / (ℓ : ℝ)

theorem blockRate_def {k b : ℕ} (f : KMer k → Fin b) (ℓ : ℕ) :
    blockRate f ℓ = Real.logb 2 (readoutCount f (ℓ - k + 1) : ℝ) / (ℓ : ℝ) := by
  rfl

/-- For `1 ≤ k ≤ ℓ` and any block alphabet `Sigma` satisfying `IsBlockAlphabet f hkl Sigma`,
`C_f(ℓ) = (log₂ |Sigma|) / ℓ` (`writeup.tex:391`). -/
theorem blockRate_eq_logb_card_div {k b ℓ : ℕ} {f : KMer k → Fin b}
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) {Sigma : Finset (Strand ℓ)}
    (hSigma : IsBlockAlphabet f hkl Sigma) :
    blockRate f ℓ = Real.logb 2 (Sigma.card : ℝ) / (ℓ : ℝ) := by
  rw [blockRate, hSigma.card_eq hk]

/-- Convergence of the block coding rate to channel capacity (`writeup.tex:392`):
`lim_{ℓ → ∞} C_f(ℓ) = C_f`. -/
theorem tendsto_blockRate {k b : ℕ} (f : KMer k → Fin b) :
    Tendsto (blockRate f) atTop (𝓝 (capacity f)) :=
  tendsto_capacity f

/-- **Computable Step-Counted Multi-Block Encoder (`writeup.tex:416`)**:
Iterates over the `B` message blocks, writing each length-`ℓ` codeword `msg r` into the output
DNA strand of length `B * ℓ` and accumulating `ℓ` base-write steps per block. -/
def blockEncodeWithSteps {ℓ : ℕ} {Sigma : Finset (Strand ℓ)} :
    (B : ℕ) → (Fin B → Sigma) → Strand (B * ℓ) × ℕ
  | 0, _ => (fun idx => Fin.elim0 (Fin.cast (Nat.zero_mul ℓ) idx), 0)
  | B + 1, msg =>
      let prev := blockEncodeWithSteps B (fun r => msg ⟨r.1, by omega⟩)
      let blk := (msg ⟨B, Nat.lt_succ_self B⟩).1
      let strand : Strand ((B + 1) * ℓ) := fun idx =>
        if hlt : idx.1 < B * ℓ then
          prev.1 ⟨idx.1, hlt⟩
        else
          blk ⟨idx.1 - B * ℓ, by
            have hmul : (B + 1) * ℓ = B * ℓ + ℓ := Nat.succ_mul B ℓ
            omega⟩
      (strand, prev.2 + ℓ)

/-- **Computable Multi-Block Encoder (`writeup.tex:416`)**:
Concatenates `B` length-`ℓ` block codewords `msg : Fin B → Sigma` into a single DNA strand of
length `B * ℓ`. -/
def blockEncode {ℓ : ℕ} {Sigma : Finset (Strand ℓ)} (B : ℕ) (msg : Fin B → Sigma) :
    Strand (B * ℓ) :=
  (blockEncodeWithSteps B msg).1

@[simp]
theorem blockEncodeWithSteps_steps {ℓ : ℕ} {Sigma : Finset (Strand ℓ)} :
    ∀ (B : ℕ) (msg : Fin B → Sigma), (blockEncodeWithSteps B msg).2 = B * ℓ
  | 0, _ => by simp [blockEncodeWithSteps]
  | B + 1, msg => by
      simp only [blockEncodeWithSteps, blockEncodeWithSteps_steps B, Nat.succ_mul]

@[simp]
theorem blockEncode_mul_add {ℓ : ℕ} {Sigma : Finset (Strand ℓ)} :
    ∀ (B : ℕ) (msg : Fin B → Sigma) (r : Fin B) (j : Fin ℓ) (h : r.1 * ℓ + j.1 < B * ℓ),
      blockEncode B msg ⟨r.1 * ℓ + j.1, h⟩ = (msg r).1 j
  | 0, _, r, _, _ => Fin.elim0 r
  | B + 1, msg, r, j, h => by
      by_cases hr : r.1 < B
      · have hlt : r.1 * ℓ + j.1 < B * ℓ := by
          have hle : (r.1 + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ hr
          have hj : j.1 < ℓ := j.2
          linarith
        simp only [blockEncode, blockEncodeWithSteps, hlt, ↓reduceDIte]
        exact blockEncode_mul_add B (fun i => msg ⟨i.1, by omega⟩) ⟨r.1, hr⟩ j hlt
      · have hr_eq : r.1 = B := by omega
        have hnotlt : ¬ (r.1 * ℓ + j.1 < B * ℓ) := by rw [hr_eq]; omega
        simp only [blockEncode, blockEncodeWithSteps, hnotlt, ↓reduceDIte]
        have hrFin : (⟨B, Nat.lt_succ_self B⟩ : Fin (B + 1)) = r := Fin.ext hr_eq.symm
        rw [hrFin]
        exact congrArg (msg r).1 (Fin.ext (by dsimp; rw [hr_eq]; omega))

private theorem block_readout_index_lt {k ℓ B : ℕ} (hkl : k ≤ ℓ) (r : Fin B)
    (i : Fin (ℓ - k + 1)) :
    r.1 * ℓ + i.1 < B * ℓ - k + 1 := by
  have hr : (r.1 + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ r.2
  have hmul : r.1 * ℓ + ℓ ≤ B * ℓ := by linarith
  omega

/-- **Block Readout Extractor (`writeup.tex:416`)**:
Extracts the `r`-th block of `ℓ - k + 1` current readings from a length-`(B * ℓ - k + 1)` readout,
skipping the `k - 1` readings that straddle each pair of adjacent length-`ℓ` blocks. -/
def extractBlockReadout {k b ℓ : ℕ} (hkl : k ≤ ℓ) (B : ℕ) (_hB : k ≤ B * ℓ)
    (c : Readout b (B * ℓ - k + 1)) (r : Fin B) : Readout b (ℓ - k + 1) :=
  fun i => c ⟨r.1 * ℓ + i.1, block_readout_index_lt hkl r i⟩

/-- Applying `extractBlockReadout` to the channel output `feval f hB (blockEncode B msg)` on the
`r`-th block recovers the isolated block readout `feval f hkl (msg r).1` (`writeup.tex:416`). -/
@[simp]
theorem extractBlockReadout_feval_blockEncode {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hkl : k ≤ ℓ) {Sigma : Finset (Strand ℓ)} (B : ℕ) (hB : k ≤ B * ℓ)
    (msg : Fin B → Sigma) (r : Fin B) :
    extractBlockReadout hkl B hB (feval f hB (blockEncode B msg)) r =
      feval f hkl (msg r).1 := by
  funext i
  simp only [extractBlockReadout, feval_apply]
  congr 1
  funext j
  simp only [slidingWindow_apply]
  have hij : i.1 + j.1 < ℓ := by omega
  have hlt : r.1 * ℓ + (i.1 + j.1) < B * ℓ := by
    have hr : (r.1 + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ r.2
    linarith
  have hassoc : r.1 * ℓ + i.1 + j.1 = r.1 * ℓ + (i.1 + j.1) := Nat.add_assoc _ _ _
  have hidx : (⟨r.1 * ℓ + i.1 + j.1, by omega⟩ : Fin (B * ℓ)) =
      ⟨r.1 * ℓ + (i.1 + j.1), hlt⟩ := Fin.ext hassoc
  rw [hidx, blockEncode_mul_add B msg r ⟨i.1 + j.1, hij⟩ hlt]

/-- **Computable Single-Block Lookup `D` (`writeup.tex:412-416`)**:
Looks up a length-`(ℓ - k + 1)` readout `c` in `buildBlockTable f hkl` via `List.find?` and
returns the corresponding unique codeword in `blockAlphabet f hkl`. -/
def decodeSingleBlock {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (c : Readout b (ℓ - k + 1)) : blockAlphabet f hkl :=
  match h : (buildBlockTable f hkl).entries.find? (fun e => decide (e.2 = c)) with
  | some e =>
      ⟨e.1, List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some h, rfl⟩)⟩
  | none =>
      match hhead : (buildBlockTable f hkl).entries with
      | e :: _ =>
          ⟨e.1, List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨e, by rw [hhead]; exact List.mem_cons_self, rfl⟩)⟩
      | [] =>
          False.elim (buildBlockTable_entries_ne_nil f hkl hhead)

@[simp]
theorem decodeSingleBlock_feval {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (s : blockAlphabet f hkl) :
    decodeSingleBlock f hkl (feval f hkl s.1) = s := by
  have hinv := buildBlockTable_inv f hkl
  have hs_mem : s.1 ∈ ((buildBlockTable f hkl).entries.map Prod.fst).toFinset := s.2
  rw [List.mem_toFinset, List.mem_map] at hs_mem
  rcases hs_mem with ⟨e₀, he₀, he₀_fst⟩
  have he₀_snd : e₀.2 = feval f hkl s.1 := by
    rw [← he₀_fst, hinv.1 e₀ he₀]
  have hfind_ne :
      (buildBlockTable f hkl).entries.find? (fun e => decide (e.2 = feval f hkl s.1)) ≠ none := by
    intro hnone
    have hfalse := List.find?_eq_none.mp hnone e₀ he₀
    exact hfalse (decide_eq_true he₀_snd)
  ext1
  dsimp only [decodeSingleBlock]
  split
  · rename_i e hfind
    have he_mem : e ∈ (buildBlockTable f hkl).entries := List.mem_of_find?_eq_some hfind
    have he_snd : e.2 = feval f hkl s.1 := by
      simpa using List.find?_some hfind
    have he_eq : e = e₀ :=
      eq_of_mem_entries_snd_eq hinv.2 he_mem he₀ (he_snd.trans he₀_snd.symm)
    exact (congrArg Prod.fst he_eq).trans he₀_fst
  · rename_i hfind
    exact (hfind_ne hfind).elim

private def blockDecodeLoop {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (B : ℕ) (hB : k ≤ B * ℓ) (c : Readout b (B * ℓ - k + 1)) :
    (m : ℕ) → m ≤ B → (Fin m → blockAlphabet f hkl) × ℕ
  | 0, _ => (fun r => Fin.elim0 r, 0)
  | m + 1, hm =>
      let prev := blockDecodeLoop f hkl B hB c m (by omega)
      let blkReadout := extractBlockReadout hkl B hB c ⟨m, hm⟩
      let decoded := decodeSingleBlock f hkl blkReadout
      let out : Fin (m + 1) → blockAlphabet f hkl := fun r =>
        if hlt : r.1 < m then prev.1 ⟨r.1, hlt⟩ else decoded
      (out, prev.2 + (ℓ - k + 1) + 1)

private theorem blockDecodeLoop_steps {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (B : ℕ) (hB : k ≤ B * ℓ) (c : Readout b (B * ℓ - k + 1)) :
    ∀ (m : ℕ) (hm : m ≤ B),
      (blockDecodeLoop f hkl B hB c m hm).2 = m * (ℓ - k + 2)
  | 0, _ => by simp [blockDecodeLoop]
  | m + 1, hm => by
      simp only [blockDecodeLoop, blockDecodeLoop_steps f hkl B hB c m (by omega)]
      ring

private theorem blockDecodeLoop_apply {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (B : ℕ) (hB : k ≤ B * ℓ) (c : Readout b (B * ℓ - k + 1)) :
    ∀ (m : ℕ) (hm : m ≤ B) (r : Fin m),
      (blockDecodeLoop f hkl B hB c m hm).1 r =
        decodeSingleBlock f hkl (extractBlockReadout hkl B hB c ⟨r.1, by omega⟩)
  | 0, _, r => Fin.elim0 r
  | m + 1, hm, r => by
      by_cases hlt : r.1 < m
      · simp only [blockDecodeLoop, hlt, ↓reduceDIte]
        exact blockDecodeLoop_apply f hkl B hB c m (by omega) ⟨r.1, hlt⟩
      · have hr_eq : r.1 = m := by omega
        simp only [blockDecodeLoop, hlt, ↓reduceDIte]
        congr 2
        exact Fin.ext hr_eq.symm

/-- **Computable Step-Counted Multi-Block Decoder (`writeup.tex:416`)**:
Iterates over the `B` blocks of a length-`(B * ℓ - k + 1)` current readout, extracting each
block's `ℓ - k + 1` non-straddling current readings and performing one table lookup in `D`,
accumulating `ℓ - k + 2` steps per block. -/
def blockDecodeWithSteps {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (B : ℕ) (hB : k ≤ B * ℓ) (c : Readout b (B * ℓ - k + 1)) :
    (Fin B → blockAlphabet f hkl) × ℕ :=
  blockDecodeLoop f hkl B hB c B le_rfl

/-- **Computable Multi-Block Decoder (`writeup.tex:416`)**:
Decodes a length-`(B * ℓ - k + 1)` current readout into `B` block codewords in
`blockAlphabet f hkl`. -/
def blockDecode {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (B : ℕ) (hB : k ≤ B * ℓ) (c : Readout b (B * ℓ - k + 1)) :
    Fin B → blockAlphabet f hkl :=
  (blockDecodeWithSteps f hkl B hB c).1

@[simp]
theorem blockDecodeWithSteps_steps {k b ℓ : ℕ} (f : KMer k → Fin b) (hkl : k ≤ ℓ)
    (B : ℕ) (hB : k ≤ B * ℓ) (c : Readout b (B * ℓ - k + 1)) :
    (blockDecodeWithSteps f hkl B hB c).2 = B * (ℓ - k + 2) :=
  blockDecodeLoop_steps f hkl B hB c B le_rfl

/-- For `1 ≤ k ≤ ℓ`, decoding work is at most `2 * (B * ℓ)` (linear in the DNA strand length
`B * ℓ`, `writeup.tex:416`). -/
theorem blockDecodeWithSteps_steps_le {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) (B : ℕ) (hB : k ≤ B * ℓ) (c : Readout b (B * ℓ - k + 1)) :
    (blockDecodeWithSteps f hkl B hB c).2 ≤ 2 * (B * ℓ) := by
  rw [blockDecodeWithSteps_steps]
  have h1 : ℓ - k + 2 ≤ 2 * ℓ := by omega
  calc B * (ℓ - k + 2) ≤ B * (2 * ℓ) := Nat.mul_le_mul_left B h1
    _ = 2 * (B * ℓ) := by ring

/-- **Exact Round-Trip Block Recovery (`writeup.tex:416`)**:
For every `B`-block message `msg : Fin B → blockAlphabet f hkl`, computable encoding with
`blockEncodeWithSteps` and passing through the nanopore channel `feval f hB` is inverted exactly
by `blockDecodeWithSteps`. -/
@[simp]
theorem blockDecodeWithSteps_feval_blockEncodeWithSteps {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hkl : k ≤ ℓ) (B : ℕ) (hB : k ≤ B * ℓ) (msg : Fin B → blockAlphabet f hkl) :
    (blockDecodeWithSteps f hkl B hB (feval f hB (blockEncodeWithSteps B msg).1)).1 = msg := by
  funext r
  rw [blockDecodeWithSteps, blockDecodeLoop_apply]
  exact (by
    change decodeSingleBlock f hkl
      (extractBlockReadout hkl B hB (feval f hB (blockEncode B msg)) r) = msg r
    rw [extractBlockReadout_feval_blockEncode, decodeSingleBlock_feval])

@[simp]
theorem blockDecode_feval_blockEncode {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hkl : k ≤ ℓ) (B : ℕ) (hB : k ≤ B * ℓ) (msg : Fin B → blockAlphabet f hkl) :
    blockDecode f hkl B hB (feval f hB (blockEncode B msg)) = msg :=
  blockDecodeWithSteps_feval_blockEncodeWithSteps f hkl B hB msg

/-- The multi-block coding map `msg ↦ feval f hB (blockEncode B msg)` is injective on
`Fin B → blockAlphabet f hkl`. -/
theorem injective_feval_blockEncode {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hkl : k ≤ ℓ) (B : ℕ) (hB : k ≤ B * ℓ) :
    Function.Injective (fun msg : Fin B → blockAlphabet f hkl =>
      feval f hB (blockEncode B msg)) :=
  Function.LeftInverse.injective (blockDecode_feval_blockEncode f hkl B hB)

/-!
## Theorem 5: Quantitative Rate and Sharp Preprocessing Bound (`writeup.tex:394-417`)
-/

/-- **Theorem 5 Rate Lower Bound Chain (`writeup.tex:402-407`)**:
If `readoutCount f (ℓ - k + 1) ≥ C * (2^{C_f})^{ℓ - k + 1}` with `C > 0` and `1 ≤ k ≤ ℓ`, then
$$C_f(\ell) \ge \frac{\log_2 C + C_f (\ell - k + 1)}{\ell}
  = C_f - \frac{C_f (k - 1) - \log_2 C}{\ell}.$$ -/
theorem blockRate_ge_of_lower_bound {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) {C : ℝ} (hC_pos : 0 < C)
    (hbound : C * ((2 : ℝ) ^ capacity f) ^ (ℓ - k + 1) ≤
      (readoutCount f (ℓ - k + 1) : ℝ)) :
    (Real.logb 2 C + capacity f * ((ℓ - k + 1 : ℕ) : ℝ)) / (ℓ : ℝ) ≤ blockRate f ℓ ∧
      (Real.logb 2 C + capacity f * ((ℓ - k + 1 : ℕ) : ℝ)) / (ℓ : ℝ) =
        capacity f - (capacity f * ((k - 1 : ℕ) : ℝ) - Real.logb 2 C) / (ℓ : ℝ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : 0 < ((2 : ℝ) ^ capacity f) ^ (ℓ - k + 1) := by positivity
  have hlog :
      Real.logb 2 C + capacity f * ((ℓ - k + 1 : ℕ) : ℝ) ≤
        Real.logb 2 (readoutCount f (ℓ - k + 1) : ℝ) := by
    calc Real.logb 2 C + capacity f * ((ℓ - k + 1 : ℕ) : ℝ)
        = Real.logb 2 C + Real.logb 2 (((2 : ℝ) ^ capacity f) ^ (ℓ - k + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            Real.logb_rpow (by norm_num) (by norm_num)]
      _ = Real.logb 2 (C * ((2 : ℝ) ^ capacity f) ^ (ℓ - k + 1)) :=
          (Real.logb_mul hC_pos.ne' hpow_pos.ne').symm
      _ ≤ Real.logb 2 (readoutCount f (ℓ - k + 1) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (mul_pos hC_pos hpow_pos) hbound
  refine ⟨div_le_div_of_nonneg_right hlog hℓ_pos.le, ?_⟩
  have hcast : ((ℓ - k + 1 : ℕ) : ℝ) = (ℓ : ℝ) - ((k - 1 : ℕ) : ℝ) := by
    have h1 : (ℓ - k + 1 : ℕ) + (k - 1 : ℕ) = ℓ := by omega
    have h1r : ((ℓ - k + 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) = (ℓ : ℝ) := by exact_mod_cast h1
    linarith
  rw [hcast]
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  field_simp [hℓ_ne]
  ring

/-- **Theorem 5 Quantitative `C_f - ε` Bound (`writeup.tex:402-409`)**:
If `readoutCount f (ℓ - k + 1) ≥ C * (2^{C_f})^{ℓ - k + 1}` with `C > 0`, `1 ≤ k ≤ ℓ`, `ε > 0`,
and `(C_f (k - 1) - log₂ C) / ε ≤ ℓ`, then `C_f(ℓ) ≥ C_f - ε`. -/
theorem blockRate_ge_capacity_sub_of_lower_bound {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) {C ε : ℝ} (hC_pos : 0 < C) (hε : 0 < ε)
    (hbound : C * ((2 : ℝ) ^ capacity f) ^ (ℓ - k + 1) ≤
      (readoutCount f (ℓ - k + 1) : ℝ))
    (hℓ_ge : (capacity f * ((k - 1 : ℕ) : ℝ) - Real.logb 2 C) / ε ≤ (ℓ : ℝ)) :
    capacity f - ε ≤ blockRate f ℓ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases blockRate_ge_of_lower_bound f hk hkl hC_pos hbound with ⟨hle, heq⟩
  rw [heq] at hle
  have hnum : capacity f * ((k - 1 : ℕ) : ℝ) - Real.logb 2 C ≤ (ℓ : ℝ) * ε :=
    (div_le_iff₀ hε).mp hℓ_ge
  have hdiv : (capacity f * ((k - 1 : ℕ) : ℝ) - Real.logb 2 C) / (ℓ : ℝ) ≤ ε :=
    (div_le_iff₀ hℓ_pos).mpr (by linarith)
  linarith

/-- **Unconditional Block Rate Lower Bound (`writeup.tex:402-408` with `C = 1`)**:
By Fekete's subadditivity lower bound `readoutCount f (ℓ - k + 1) ≥ (2^{C_f})^{ℓ - k + 1}`, for
every mapping `f : KMer k → Fin b` with `1 ≤ k` and every block length `ℓ ≥ k`,
$$C_f(\ell) \ge C_f - \frac{C_f (k - 1)}{\ell}.$$ -/
theorem blockRate_ge_capacity_sub {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) :
    capacity f - capacity f * ((k - 1 : ℕ) : ℝ) / (ℓ : ℝ) ≤ blockRate f ℓ := by
  have hbound : (1 : ℝ) * ((2 : ℝ) ^ capacity f) ^ (ℓ - k + 1) ≤
      (readoutCount f (ℓ - k + 1) : ℝ) := by
    simpa using two_rpow_capacity_pow_le_readoutCount f (ℓ - k + 1)
  rcases blockRate_ge_of_lower_bound f hk hkl zero_lt_one hbound with ⟨hle, heq⟩
  rw [heq, Real.logb_one, sub_zero] at hle
  exact hle

/-- Whenever `1 ≤ k ≤ ℓ`, `ε > 0`, and `C_f (k - 1) / ε ≤ ℓ`, the block coding scheme of block
length `ℓ` achieves rate `C_f(ℓ) ≥ C_f - ε`. -/
theorem blockRate_ge_capacity_sub_eps {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) {ε : ℝ} (hε : 0 < ε)
    (hℓ_ge : capacity f * ((k - 1 : ℕ) : ℝ) / ε ≤ (ℓ : ℝ)) :
    capacity f - ε ≤ blockRate f ℓ := by
  have hbound : (1 : ℝ) * ((2 : ℝ) ^ capacity f) ^ (ℓ - k + 1) ≤
      (readoutCount f (ℓ - k + 1) : ℝ) := by
    simpa using two_rpow_capacity_pow_le_readoutCount f (ℓ - k + 1)
  refine blockRate_ge_capacity_sub_of_lower_bound f hk hkl zero_lt_one hε hbound ?_
  simpa using hℓ_ge

/-- **Theorem 5 (Sharp Computable Form, `writeup.tex:394-417`)**:
Given any mapping `f : KMer k → Fin b` (`1 ≤ k`) and any `ε > 0`, choosing block length
`ℓ = max k ⌈c_f / ε⌉₊` where `c_f = C_f * (k - 1)` yields the computable block coding scheme
(`buildBlockTable`, `blockAlphabet`, `blockEncodeWithSteps`, `blockDecodeWithSteps`) satisfying:
1. Valid computable block alphabet `IsBlockAlphabet f hkl (blockAlphabet f hkl)`,
2. Rate `capacity f - ε ≤ blockRate f ℓ`,
3. Exact computable round-trip decoding for every `B` (`k ≤ B * ℓ`) and message `msg`,
4. Linear encoding (`= B * ℓ`) and decoding (`≤ 2 * (B * ℓ)`) step counts,
5. Preprocessing work `((buildBlockTable f hkl).windowEvals : ℝ) ≤ (ℓ : ℝ) * (4 : ℝ) ^ ℓ`, and
   for `ε ≤ 1` the sharp asymptotic bound
   `((buildBlockTable f hkl).windowEvals : ℝ) ≤ (k + c_f + 1) * 4^(k + 1) * ((1 / ε) * 4^(c_f / ε))`
   (which specializes to `O_f((1 / ε) * 4^(1 / ε))` whenever `c_f ≤ 1`). -/
theorem exists_block_coding_scheme {k b : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    let c_f : ℝ := capacity f * ((k - 1 : ℕ) : ℝ)
    ∃ (ℓ : ℕ) (hkl : k ≤ ℓ),
      IsBlockAlphabet f hkl (blockAlphabet f hkl) ∧
      capacity f - ε ≤ blockRate f ℓ ∧
      (∀ (B : ℕ) (hB : k ≤ B * ℓ) (msg : Fin B → blockAlphabet f hkl),
        (blockDecodeWithSteps f hkl B hB (feval f hB (blockEncodeWithSteps B msg).1)).1 = msg ∧
        (blockEncodeWithSteps B msg).2 = B * ℓ ∧
        (blockDecodeWithSteps f hkl B hB (feval f hB (blockEncodeWithSteps B msg).1)).2 ≤
          2 * (B * ℓ)) ∧
      ((buildBlockTable f hkl).windowEvals : ℝ) ≤ (ℓ : ℝ) * (4 : ℝ) ^ ℓ ∧
      (ε ≤ 1 →
        ((buildBlockTable f hkl).windowEvals : ℝ) ≤
          ((k : ℝ) + c_f + 1) * (4 : ℝ) ^ (k + 1) * ((1 / ε) * (4 : ℝ) ^ (c_f / ε))) := by
  intro c_f
  let ℓ : ℕ := max k ⌈c_f / ε⌉₊
  have hkl : k ≤ ℓ := le_max_left _ _
  have hc_nonneg : 0 ≤ c_f := mul_nonneg (capacity_nonneg f) (Nat.cast_nonneg _)
  have hceil : c_f / ε ≤ (ℓ : ℝ) := by
    calc c_f / ε ≤ (⌈c_f / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (ℓ : ℝ) := by exact_mod_cast le_max_right k _
  have hℓ_ub : (ℓ : ℝ) ≤ (k : ℝ) + c_f / ε + 1 := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · have : 0 ≤ c_f / ε := div_nonneg hc_nonneg hε.le
      linarith
    · have hlt : (⌈c_f / ε⌉₊ : ℝ) < c_f / ε + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hc_nonneg hε.le)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
  have hevals_le : ((buildBlockTable f hkl).windowEvals : ℝ) ≤ (ℓ : ℝ) * (4 : ℝ) ^ ℓ := by
    exact_mod_cast buildBlockTable_windowEvals_le f hk hkl
  refine ⟨ℓ, hkl, isBlockAlphabet_blockAlphabet f hkl,
    blockRate_ge_capacity_sub_eps f hk hkl hε hceil, ?_, hevals_le, ?_⟩
  · intro B hB msg
    exact ⟨blockDecodeWithSteps_feval_blockEncodeWithSteps f hkl B hB msg,
      blockEncodeWithSteps_steps B msg,
      blockDecodeWithSteps_steps_le f hk hkl B hB _⟩
  · intro hε1
    have hinv_ge : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
    have hℓ_lin : (ℓ : ℝ) ≤ ((k : ℝ) + c_f + 1) * (1 / ε) := by
      have hk_le : (k : ℝ) ≤ (k : ℝ) * (1 / ε) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h1_le : (1 : ℝ) ≤ 1 * (1 / ε) := by linarith
      calc (ℓ : ℝ) ≤ (k : ℝ) + c_f / ε + 1 := hℓ_ub
        _ = (k : ℝ) + c_f * (1 / ε) + 1 := by rw [div_eq_mul_one_div]
        _ ≤ (k : ℝ) * (1 / ε) + c_f * (1 / ε) + 1 * (1 / ε) := by linarith
        _ = ((k : ℝ) + c_f + 1) * (1 / ε) := by ring
    have hpow_le : (4 : ℝ) ^ ℓ ≤ (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (c_f / ε) := by
      calc (4 : ℝ) ^ ℓ = (4 : ℝ) ^ (ℓ : ℝ) := (Real.rpow_natCast 4 ℓ).symm
        _ ≤ (4 : ℝ) ^ (((k + 1 : ℕ) : ℝ) + c_f / ε) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast
            linarith
        _ = (4 : ℝ) ^ ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (c_f / ε) :=
            Real.rpow_add (by norm_num) _ _
        _ = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (c_f / ε) := by rw [Real.rpow_natCast]
    have hℓ_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    have hpow_nonneg : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (c_f / ε) := by positivity
    calc ((buildBlockTable f hkl).windowEvals : ℝ)
        ≤ (ℓ : ℝ) * (4 : ℝ) ^ ℓ := hevals_le
      _ ≤ (((k : ℝ) + c_f + 1) * (1 / ε)) * ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (c_f / ε)) :=
          mul_le_mul hℓ_lin hpow_le (by positivity) (by positivity)
      _ = ((k : ℝ) + c_f + 1) * (4 : ℝ) ^ (k + 1) * ((1 / ε) * (4 : ℝ) ^ (c_f / ε)) := by ring

/-- When `c_f = C_f * (k - 1) ≤ 1` (e.g., `k = 2` and `C_f ≤ 1`), the sharp Theorem 5 preprocessing
bound recovers `O_f((1 / ε) * 4 ^ (1 / ε))` (`writeup.tex:395, 414`). -/
theorem block_preprocessing_le_four_pow_inv_eps_of_le_one {k b : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcf : capacity f * ((k - 1 : ℕ) : ℝ) ≤ 1) :
    let c_f : ℝ := capacity f * ((k - 1 : ℕ) : ℝ)
    let ℓ : ℕ := max k ⌈c_f / ε⌉₊
    ((buildBlockTable f (le_max_left k ⌈c_f / ε⌉₊ : k ≤ ℓ)).windowEvals : ℝ) ≤
      ((k : ℝ) + c_f + 1) * (4 : ℝ) ^ (k + 1) * ((1 / ε) * (4 : ℝ) ^ (1 / ε)) := by
  intro c_f ℓ
  have hkl : k ≤ ℓ := le_max_left _ _
  have hc_nonneg : 0 ≤ c_f := mul_nonneg (capacity_nonneg f) (Nat.cast_nonneg _)
  have hinv_ge : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
  have hℓ_ub : (ℓ : ℝ) ≤ (k : ℝ) + c_f / ε + 1 := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · have : 0 ≤ c_f / ε := div_nonneg hc_nonneg hε.le
      linarith
    · have hlt : (⌈c_f / ε⌉₊ : ℝ) < c_f / ε + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hc_nonneg hε.le)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
  have hℓ_lin : (ℓ : ℝ) ≤ ((k : ℝ) + c_f + 1) * (1 / ε) := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) * (1 / ε) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc (ℓ : ℝ) ≤ (k : ℝ) + c_f / ε + 1 := hℓ_ub
      _ = (k : ℝ) + c_f * (1 / ε) + 1 := by rw [div_eq_mul_one_div]
      _ ≤ (k : ℝ) * (1 / ε) + c_f * (1 / ε) + 1 * (1 / ε) := by linarith
      _ = ((k : ℝ) + c_f + 1) * (1 / ε) := by ring
  have hpow_le : (4 : ℝ) ^ ℓ ≤ (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (1 / ε) := by
    calc (4 : ℝ) ^ ℓ = (4 : ℝ) ^ (ℓ : ℝ) := (Real.rpow_natCast 4 ℓ).symm
      _ ≤ (4 : ℝ) ^ (((k + 1 : ℕ) : ℝ) + 1 / ε) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hdiv_le : c_f / ε ≤ 1 / ε := div_le_div_of_nonneg_right hcf hε.le
          push_cast
          linarith
      _ = (4 : ℝ) ^ ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (1 / ε) :=
          Real.rpow_add (by norm_num) _ _
      _ = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (1 / ε) := by rw [Real.rpow_natCast]
  have hevals_le : ((buildBlockTable f hkl).windowEvals : ℝ) ≤ (ℓ : ℝ) * (4 : ℝ) ^ ℓ := by
    exact_mod_cast buildBlockTable_windowEvals_le f hk hkl
  calc ((buildBlockTable f hkl).windowEvals : ℝ)
      ≤ (ℓ : ℝ) * (4 : ℝ) ^ ℓ := hevals_le
    _ ≤ (((k : ℝ) + c_f + 1) * (1 / ε)) * ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (1 / ε)) :=
        mul_le_mul hℓ_lin hpow_le (by positivity) (by positivity)
    _ = ((k : ℝ) + c_f + 1) * (4 : ℝ) ^ (k + 1) * ((1 / ε) * (4 : ℝ) ^ (1 / ε)) := by ring

/-!
## Worked Example (`writeup.tex:419-425`)
-/

/-- When every current readout is achievable (`∀ m, readoutCount f m = b ^ m`, with `1 ≤ b`), the
capacity is `C_f = log₂ b` (`writeup.tex:419`). -/
theorem capacity_eq_logb_of_readoutCount_eq_pow {k b : ℕ} (f : KMer k → Fin b)
    (hb : 1 ≤ b) (hfull : ∀ m : ℕ, readoutCount f m = b ^ m) :
    capacity f = Real.logb 2 (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h_const : Tendsto (fun m : ℕ => Real.logb 2 (readoutCount f m : ℝ) / (m : ℝ))
      atTop (𝓝 (Real.logb 2 (b : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfull m, Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hb_pos,
      mul_div_cancel_left₀ _ hm_ne]
  exact tendsto_nhds_unique (tendsto_logb_readoutCount_div_capacity f) h_const

/-- When every current readout is achievable (`∀ m, readoutCount f m = b ^ m`) and `1 ≤ k ≤ ℓ`,
the block rate equals `((ℓ - k + 1) log₂ b) / ℓ = C_f - ((k - 1) log₂ b) / ℓ`
(`writeup.tex:419-422`). -/
theorem blockRate_eq_of_readoutCount_eq_pow {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) (hb : 1 ≤ b)
    (hfull : ∀ m : ℕ, readoutCount f m = b ^ m) :
    blockRate f ℓ = ((ℓ - k + 1 : ℕ) : ℝ) * Real.logb 2 (b : ℝ) / (ℓ : ℝ) ∧
      blockRate f ℓ = capacity f - ((k - 1 : ℕ) : ℝ) * Real.logb 2 (b : ℝ) / (ℓ : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : blockRate f ℓ = ((ℓ - k + 1 : ℕ) : ℝ) * Real.logb 2 (b : ℝ) / (ℓ : ℝ) := by
    rw [blockRate, hfull (ℓ - k + 1), Nat.cast_pow, ← Real.rpow_natCast,
      Real.logb_rpow_eq_mul_logb_of_pos hb_pos]
  refine ⟨h1, ?_⟩
  rw [h1, capacity_eq_logb_of_readoutCount_eq_pow f hb hfull]
  have hcast : ((ℓ - k + 1 : ℕ) : ℝ) = (ℓ : ℝ) - ((k - 1 : ℕ) : ℝ) := by
    have hnat : (ℓ - k + 1 : ℕ) + (k - 1 : ℕ) = ℓ := by omega
    have hreal : ((ℓ - k + 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) = (ℓ : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hcast]
  field_simp [hℓ_ne]

/-- Exact block length dependence on `ε` when every readout is achievable (`writeup.tex:420-424`):
`C_f(ℓ) = C_f - ε ↔ ℓ = (k - 1) log₂ b / ε`. -/
theorem blockRate_eq_capacity_sub_iff_of_readoutCount_eq_pow {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkl : k ≤ ℓ) (hb : 1 ≤ b)
    (hfull : ∀ m : ℕ, readoutCount f m = b ^ m) {ε : ℝ} (hε : 0 < ε) :
    blockRate f ℓ = capacity f - ε ↔
      (ℓ : ℝ) = ((k - 1 : ℕ) : ℝ) * Real.logb 2 (b : ℝ) / ε := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hε_ne : ε ≠ 0 := hε.ne'
  rw [(blockRate_eq_of_readoutCount_eq_pow f hk hkl hb hfull).2]
  constructor
  · intro h
    have hdiv : ((k - 1 : ℕ) : ℝ) * Real.logb 2 (b : ℝ) / (ℓ : ℝ) = ε := by linarith
    rw [div_eq_iff hℓ_ne] at hdiv
    rw [eq_div_iff hε_ne]
    linarith
  · intro h
    have hmul : (ℓ : ℝ) * ε = ((k - 1 : ℕ) : ℝ) * Real.logb 2 (b : ℝ) :=
      (eq_div_iff hε_ne).mp h
    have hdiv : ((k - 1 : ℕ) : ℝ) * Real.logb 2 (b : ℝ) / (ℓ : ℝ) = ε := by
      rw [div_eq_iff hℓ_ne]
      linarith
    linarith

/-- Numerical example from `writeup.tex:425`: for `k = 2`, `b = 2`, and `ε = 0.1 = 1 / 10`, the
required block length is `ℓ = (2 - 1) log₂ 2 / 0.1 = 10`. -/
theorem worked_example_block_len :
    (((2 - 1 : ℕ) : ℝ) * Real.logb 2 (2 : ℝ)) / (1 / 10 : ℝ) = (10 : ℝ) := by
  have hlog : Real.logb 2 (2 : ℝ) = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  rw [hlog]
  norm_num

/-- Instantiation of the worked example (`writeup.tex:425`) on the explicit balanced mapping
`bestCaseMapTwo 2`: block length `ℓ = 10` achieves exact rate `C_f - 1 / 10`. -/
theorem worked_example_block_len_bestCaseMapTwo :
    blockRate (bestCaseMapTwo 2 (by omega)) 10 =
      capacity (bestCaseMapTwo 2 (by omega)) - (1 / 10 : ℝ) := by
  rw [blockRate_eq_capacity_sub_iff_of_readoutCount_eq_pow
    (bestCaseMapTwo 2 (by omega)) (by omega) (by omega) (by omega)
    (readoutCount_bestCaseMapTwo 2 (by omega)) (by norm_num)]
  exact worked_example_block_len.symm

/-!
## Case 1 Counterexample to Literal `O_f((1 / ε) * 4^(1 / ε))` (`writeup.tex:395, 414`)
-/

/-- The witness mapping `bestCaseMapGeFour 2 4` (`k = 2, b = 4, C_f = 2`) is balanced
(non-vacuity for the Theorem 5 preprocessing counterexample). -/
theorem isBalanced_bestCaseMapGeFour_two_four :
    IsBalanced (bestCaseMapGeFour 2 4 (by omega) (by omega)) := by
  have hcard : ∀ i : Fin 4,
      (Finset.univ.filter (fun w : KMer 2 =>
        bestCaseMapGeFour 2 4 (by omega) (by omega) w = i)).card = 4 := by
    intro i
    have hbij : (Finset.univ : Finset DNABase).card =
        (Finset.univ.filter (fun w : KMer 2 =>
          bestCaseMapGeFour 2 4 (by omega) (by omega) w = i)).card := by
      refine Finset.card_bij (fun x _ => fun j : Fin 2 =>
          if j.1 = 0 then dnaBaseEquivFin4.symm i else x) ?_ ?_ ?_
      · intro x _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext
        simp [bestCaseMapGeFour_apply]
      · intro x₁ _ x₂ _ hEq
        have h1 := congrFun hEq ⟨1, by omega⟩
        simpa using h1
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨w ⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
        funext ⟨j, hj⟩
        cases j with
        | zero =>
            simp only [↓reduceIte]
            have h0 : dnaBaseEquivFin4 (w ⟨0, by omega⟩) = i := by
              have hval := congrArg Fin.val hw.2
              rw [bestCaseMapGeFour_apply] at hval
              exact Fin.ext hval
            exact dnaBaseEquivFin4.symm_apply_eq.mpr h0.symm
        | succ m =>
            have hm : m = 0 := by omega
            subst hm
            rfl
    rw [← hbij, Finset.card_univ, card_dnaBase]
  rw [isBalanced_iff]
  intro i j
  rw [hcard i, hcard j]

private theorem bestCaseMapGeFour_two_four_eq_leFour :
    bestCaseMapGeFour 2 4 (by omega) (by omega) = bestCaseMapLeFour 2 4 (by omega) (by omega) := by
  funext s
  ext
  simp only [bestCaseMapGeFour_apply, bestCaseMapLeFour_apply]
  have hlt := (dnaBaseEquivFin4 (s ⟨0, by omega⟩)).2
  omega

/-- For `f = bestCaseMapGeFour 2 4`, every block length `ℓ ≥ 2` achieving rate `C_f - ε`
must satisfy `ℓ ≥ 2 / ε`. -/
theorem block_len_ge_two_div_eps_of_bestCaseMapGeFour {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hkl : 2 ≤ ℓ)
    (hrate : capacity (bestCaseMapGeFour 2 4 (by omega) (by omega)) - ε ≤
      blockRate (bestCaseMapGeFour 2 4 (by omega) (by omega)) ℓ) :
    2 / ε ≤ (ℓ : ℝ) := by
  let f := bestCaseMapGeFour 2 4 (by omega) (by omega)
  have hfull : ∀ m : ℕ, readoutCount f m = 4 ^ m := by
    intro m
    dsimp [f]
    rw [bestCaseMapGeFour_two_four_eq_leFour]
    exact readoutCount_bestCaseMapLeFour 2 4 (by omega) (by omega) (by omega) m
  have hrate_eq := (blockRate_eq_of_readoutCount_eq_pow f (by omega) hkl (by omega) hfull).2
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : blockRate f ℓ = capacity f - 2 / (ℓ : ℝ) := by
    simpa [hlog4] using hrate_eq
  have hle : 2 / (ℓ : ℝ) ≤ ε := by linarith
  have hmul : (2 : ℝ) ≤ ε * (ℓ : ℝ) := (div_le_iff₀ hℓ_pos).mp hle
  exact (div_le_iff₀ hε).mpr (by linarith)

private theorem nat_lt_four_pow (n : ℕ) : n < 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
      rw [pow_succ]
      omega

/-- **Case 1 Counterexample (`writeup.tex:395, 414`)**:
For the balanced mapping `f = bestCaseMapGeFour 2 4` (`k = 2, b = 4, C_f = 2`), no constant
`M : ℝ` satisfies `ℓ · 4^ℓ ≤ M · (1 / ε) · 4^(1 / ε)` (nor `windowEvals ≤ M · (1 / ε) · 4^(1 / ε)`)
uniformly over `ε ∈ (0, 1]` and block lengths `ℓ ≥ 2` achieving rate `C_f - ε`.
Indeed, `ℓ ≥ 2 / ε` forces preprocessing cost `Ω((1 / ε) · 4^(2 / ε))` rather than
`O_f((1 / ε) · 4^(1 / ε))`. -/
theorem block_preprocessing_not_bigO_four_pow_inv_eps (M : ℝ) :
    let f := bestCaseMapGeFour 2 4 (by omega) (by omega)
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (ℓ : ℕ) (hkl : 2 ≤ ℓ),
        capacity f - ε ≤ blockRate f ℓ →
          M * ((1 / ε) * (4 : ℝ) ^ (1 / ε)) < (ℓ : ℝ) * (4 : ℝ) ^ ℓ ∧
          M * ((1 / ε) * (4 : ℝ) ^ (1 / ε)) < ((buildBlockTable f hkl).windowEvals : ℝ) := by
  intro f
  let N : ℕ := max 1 (⌈M⌉₊ + 1)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let ε : ℝ := 1 / (N : ℝ)
  have hε_pos : 0 < ε := div_pos zero_lt_one hN_pos
  have hε_le : ε ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hN1)
  have hinv_eq : 1 / ε = (N : ℝ) := by simp [ε]
  have hM_lt : M < (4 : ℝ) ^ (1 / ε) := by
    have hM_le_ceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have hceil_lt_N : (⌈M⌉₊ : ℝ) < (N : ℝ) := by
      have : ⌈M⌉₊ + 1 ≤ N := le_max_right _ _
      exact_mod_cast (by omega : ⌈M⌉₊ < N)
    have hN_lt_pow : (N : ℝ) < (4 : ℝ) ^ N := by exact_mod_cast nat_lt_four_pow N
    rw [hinv_eq, Real.rpow_natCast]
    linarith
  refine ⟨ε, hε_pos, hε_le, fun ℓ hkl hrate => ?_⟩
  have hℓ_ge : 2 / ε ≤ (ℓ : ℝ) := block_len_ge_two_div_eps_of_bestCaseMapGeFour hε_pos hkl hrate
  have hℓ1_ge : 1 / ε ≤ ((ℓ - 1 : ℕ) : ℝ) := by
    have h2 : (ℓ : ℝ) ≤ 2 * ((ℓ - 1 : ℕ) : ℝ) := by
      have : ℓ ≤ 2 * (ℓ - 1) := by omega
      exact_mod_cast this
    have h2eps : 2 / ε = 2 * (1 / ε) := by ring
    linarith
  have hpow_ge : (4 : ℝ) ^ (1 / ε) * (4 : ℝ) ^ (1 / ε) ≤ (4 : ℝ) ^ ℓ := by
    calc (4 : ℝ) ^ (1 / ε) * (4 : ℝ) ^ (1 / ε)
        = (4 : ℝ) ^ (1 / ε + 1 / ε) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (4 : ℝ) ^ (2 / ε) := by ring_nf
      _ ≤ (4 : ℝ) ^ (ℓ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ_ge
      _ = (4 : ℝ) ^ ℓ := Real.rpow_natCast 4 ℓ
  have hevals_eq : ((buildBlockTable f hkl).windowEvals : ℝ) =
      ((ℓ - 1 : ℕ) : ℝ) * (4 : ℝ) ^ ℓ := by
    have hnat : (buildBlockTable f hkl).windowEvals = (ℓ - 1) * 4 ^ ℓ := by
      rw [buildBlockTable_windowEvals]
      congr 1
      omega
    exact_mod_cast hnat
  have hfactor_pos : 0 < (1 / ε) * (4 : ℝ) ^ (1 / ε) := by positivity
  have hstrict :
      M * ((1 / ε) * (4 : ℝ) ^ (1 / ε)) <
        ((buildBlockTable f hkl).windowEvals : ℝ) := by
    calc M * ((1 / ε) * (4 : ℝ) ^ (1 / ε))
        < (4 : ℝ) ^ (1 / ε) * ((1 / ε) * (4 : ℝ) ^ (1 / ε)) :=
          mul_lt_mul_of_pos_right hM_lt hfactor_pos
      _ = (1 / ε) * ((4 : ℝ) ^ (1 / ε) * (4 : ℝ) ^ (1 / ε)) := by ring
      _ ≤ ((ℓ - 1 : ℕ) : ℝ) * (4 : ℝ) ^ ℓ :=
          mul_le_mul hℓ1_ge hpow_ge (by positivity) (Nat.cast_nonneg _)
      _ = ((buildBlockTable f hkl).windowEvals : ℝ) := hevals_eq.symm
  have hevals_le_full : ((buildBlockTable f hkl).windowEvals : ℝ) ≤ (ℓ : ℝ) * (4 : ℝ) ^ ℓ := by
    exact_mod_cast buildBlockTable_windowEvals_le f (by omega) hkl
  exact ⟨lt_of_lt_of_le hstrict hevals_le_full, hstrict⟩

end Papers.arxiv_2102_01839
