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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Section 2: Abstract Model of Nanopore Sequencer (`arXiv:2102.01839v1`)

This module formalizes Section 2 of *On Coding for an Abstracted Nanopore Channel for DNA Storage*
(`arXiv:2102.01839v1`):

* `DNABase`: the 4-element nucleotide alphabet `{A, C, G, T}`.
* `KMer k`, `Strand n`, `Readout b m`: length-`k` windows, length-`n` DNA strands, and length-`m`
  current readouts taking values in `Fin b`.
* `feval` / `fevalList` (Definition 1, Abstract Nanopore Channel `f*`): maps a DNA strand
  `s₀ s₁ ⋯ s_{n-1}` to the sliding-window current readout
  `f(s₀ ⋯ s_{k-1}) ∘ f(s₁ ⋯ s_k) ∘ ⋯ ∘ f(s_{n-k} ⋯ s_{n-1})` of length `n - k + 1`.
* `achievableReadouts` and `readoutCount`: the finite set and cardinality `N_m` of achievable
  current readouts of length `m = n - k + 1` produced by DNA strands of length `n = m + k - 1`.
* Submultiplicativity `readoutCount f (m₁ + m₂) ≤ readoutCount f m₁ * readoutCount f m₂` and
  subadditivity of `m ↦ log₂ (readoutCount f m)`.
* `capacity` (Definition 2, equation `\label{eq:rf}`): the channel capacity `C_f` in
  bits-per-base and proof (`tendsto_capacity`) that the defining limit
  `lim_{n → ∞} (log₂ |achievableReadouts f n|) / n` always exists and equals `C_f`.
* `IsBalanced`: balanced mappings where every current level `i ∈ Fin b` has equal fiber size.
-/

public section

namespace Papers.arxiv_2102_01839

open Filter Topology Finset

/-- The four DNA nucleotide bases `{A, C, G, T}` (`intro.tex:13`, `writeup.tex:89`). -/
inductive DNABase : Type
  | A : DNABase
  | C : DNABase
  | G : DNABase
  | T : DNABase
  deriving DecidableEq, Repr

/-- Explicit equivalence between `DNABase` and `Fin 4`. -/
def dnaBaseEquivFin4 : DNABase ≃ Fin 4 where
  toFun
    | .A => 0
    | .C => 1
    | .G => 2
    | .T => 3
  invFun
    | ⟨0, _⟩ => .A
    | ⟨1, _⟩ => .C
    | ⟨2, _⟩ => .G
    | ⟨3, _⟩ => .T
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_ | _ | _ | _ | n, h⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

instance instFintypeDNABase : Fintype DNABase :=
  Fintype.ofEquiv (Fin 4) dnaBaseEquivFin4.symm

instance instInhabitedDNABase : Inhabited DNABase := ⟨.A⟩

@[simp]
theorem card_dnaBase : Fintype.card DNABase = 4 := by
  rw [Fintype.card_congr dnaBaseEquivFin4, Fintype.card_fin]

/-- A `k`-mer is a tuple of `k` DNA bases (`{A, C, G, T}^k`). -/
abbrev KMer (k : ℕ) : Type := Fin k → DNABase

/-- A DNA strand of length `n` (`{A, C, G, T}^n`). -/
abbrev Strand (n : ℕ) : Type := Fin n → DNABase

/-- A current readout of length `m` with `b` distinct current levels (`{0, …, b-1}^m`). -/
abbrev Readout (b m : ℕ) : Type := Fin m → Fin b

theorem card_kmer (k : ℕ) : Fintype.card (KMer k) = 4 ^ k := by
  simp [KMer]

theorem card_strand (n : ℕ) : Fintype.card (Strand n) = 4 ^ n := by
  simp [Strand]

theorem card_readout (b m : ℕ) : Fintype.card (Readout b m) = b ^ m := by
  simp [Readout]

/-- The `i`-th sliding window `(s_i, s_{i+1}, …, s_{i+k-1})` of length `k` inside a DNA strand `s`
of length `n` (`writeup.tex:89`). -/
def slidingWindow {k n : ℕ} (hkn : k ≤ n) (s : Strand n) (i : Fin (n - k + 1)) : KMer k :=
  fun j => s ⟨i.1 + j.1, by omega⟩

@[simp]
theorem slidingWindow_apply {k n : ℕ} (hkn : k ≤ n) (s : Strand n)
    (i : Fin (n - k + 1)) (j : Fin k) :
    slidingWindow hkn s i j = s ⟨i.1 + j.1, by omega⟩ := by
  rfl

/-- **Definition 1 (Abstract Nanopore Channel `f*` on length-`n` strands)** (`writeup.tex:91-96`):
Given a mapping `f : {A,C,G,T}^k → {0, …, b-1}` from `k`-mers to current levels and a DNA strand
`s ∈ {A,C,G,T}^n` (with `k ≤ n`), `feval f hkn s` is the full current readout of length
`n - k + 1` whose `i`-th entry is `f(s_i ⋯ s_{i+k-1})`. -/
def feval {k b n : ℕ} (f : KMer k → Fin b) (hkn : k ≤ n) (s : Strand n) :
    Readout b (n - k + 1) :=
  fun i => f (slidingWindow hkn s i)

@[simp]
theorem feval_apply {k b n : ℕ} (f : KMer k → Fin b) (hkn : k ≤ n) (s : Strand n)
    (i : Fin (n - k + 1)) :
    feval f hkn s i = f (slidingWindow hkn s i) := by
  rfl

/-- Variant of the abstract nanopore channel indexed directly by the output readout length `m`,
mapping a DNA strand of length `m + k - 1` (for `k ≥ 1`) to its current readout of length `m`. -/
def fevalOfLen {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) (s : Strand (m + (k - 1))) :
    Readout b m :=
  fun i => f (fun j => s ⟨i.1 + j.1, by omega⟩)

@[simp]
theorem fevalOfLen_apply {k b : ℕ} (f : KMer k → Fin b) (m : ℕ)
    (s : Strand (m + (k - 1))) (i : Fin m) :
    fevalOfLen f m s i = f (fun j => s ⟨i.1 + j.1, by omega⟩) := by
  rfl

/-- The set of achievable current readouts of length `n - k + 1` generated by DNA strands of
length `n` under `f*` (`writeup.tex:104`). -/
def achievableReadouts {k b n : ℕ} (f : KMer k → Fin b) (hkn : k ≤ n) :
    Finset (Readout b (n - k + 1)) :=
  Finset.univ.image (feval f hkn)

@[simp]
theorem mem_achievableReadouts_iff {k b n : ℕ} (f : KMer k → Fin b) (hkn : k ≤ n)
    (c : Readout b (n - k + 1)) :
    c ∈ achievableReadouts f hkn ↔ ∃ s : Strand n, feval f hkn s = c := by
  simp [achievableReadouts]

/-- The set of achievable current readouts of exact length `m` generated by DNA strands of length
`m + (k - 1)` (`writeup.tex:104, 134`). -/
def achievableReadoutsOfLen {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    Finset (Readout b m) :=
  Finset.univ.image (fevalOfLen f m)

@[simp]
theorem mem_achievableReadoutsOfLen_iff {k b : ℕ} (f : KMer k → Fin b) (m : ℕ)
    (c : Readout b m) :
    c ∈ achievableReadoutsOfLen f m ↔ ∃ s : Strand (m + (k - 1)), fevalOfLen f m s = c := by
  simp [achievableReadoutsOfLen]

/-- `readoutCount f m` (`N_m` in `writeup.tex:125, 134`) is the number of distinct current
readouts of length `m` that can be generated by some DNA strand of length `m + k - 1`. -/
def readoutCount {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) : ℕ :=
  (achievableReadoutsOfLen f m).card

theorem readoutCount_def {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    readoutCount f m = (achievableReadoutsOfLen f m).card := by
  rfl

/-- Equivalently, for `1 ≤ k ≤ n`, `achievableReadouts f hkn` has cardinality
`readoutCount f (n - k + 1)`. -/
theorem card_achievableReadouts_eq_readoutCount {k b n : ℕ} (f : KMer k → Fin b)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (achievableReadouts f hkn).card = readoutCount f (n - k + 1) := by
  have hlen : (n - k + 1) + (k - 1) = n := by omega
  let eStrand : Strand ((n - k + 1) + (k - 1)) ≃ Strand n :=
    Equiv.piCongrLeft' (fun _ => DNABase) (finCongr hlen)
  have hfeval : ∀ s : Strand ((n - k + 1) + (k - 1)),
      fevalOfLen f (n - k + 1) s = feval f hkn (eStrand s) := by
    intro s
    funext i
    simp only [fevalOfLen_apply, feval_apply]
    congr 1
  have himg : achievableReadoutsOfLen f (n - k + 1) = achievableReadouts f hkn := by
    ext c
    simp only [mem_achievableReadoutsOfLen_iff, mem_achievableReadouts_iff]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨eStrand s, (hfeval s).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨eStrand.symm s, ?_⟩
      rw [hfeval, Equiv.apply_symm_apply]
  rw [readoutCount, himg]

theorem readoutCount_pos {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    0 < readoutCount f m := by
  rw [readoutCount, Finset.card_pos]
  exact ⟨fevalOfLen f m (fun _ => .A), mem_image_of_mem _ (mem_univ _)⟩

theorem one_le_readoutCount {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    1 ≤ readoutCount f m :=
  readoutCount_pos f m

@[simp]
theorem readoutCount_zero {k b : ℕ} (f : KMer k → Fin b) :
    readoutCount f 0 = 1 := by
  have hpos : 0 < readoutCount f 0 := readoutCount_pos f 0
  have hle : readoutCount f 0 ≤ 1 := by
    calc readoutCount f 0 ≤ Fintype.card (Readout b 0) := card_le_univ _
      _ = 1 := by simp
  omega

theorem readoutCount_le_pow {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    readoutCount f m ≤ b ^ m := by
  calc readoutCount f m ≤ Fintype.card (Readout b m) := card_le_univ _
    _ = b ^ m := card_readout b m

theorem readoutCount_le_four_pow {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    readoutCount f m ≤ 4 ^ (m + (k - 1)) := by
  calc readoutCount f m = (Finset.univ.image (fevalOfLen f m)).card := rfl
    _ ≤ (Finset.univ : Finset (Strand (m + (k - 1)))).card := card_image_le
    _ = 4 ^ (m + (k - 1)) := by simp

/-- Monotonicity of the number of achievable current readouts (`writeup.tex:166`):
`readoutCount f m ≤ readoutCount f (m + 1)`. -/
theorem readoutCount_mono {k b : ℕ} (f : KMer k → Fin b) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    readoutCount f m₁ ≤ readoutCount f m₂ := by
  let proj : Readout b m₂ → Readout b m₁ := fun c i => c ⟨i.1, by omega⟩
  have hsub : achievableReadoutsOfLen f m₁ ⊆ (achievableReadoutsOfLen f m₂).image proj := by
    intro c hc
    rw [mem_achievableReadoutsOfLen_iff] at hc
    rcases hc with ⟨s, rfl⟩
    let s' : Strand (m₂ + (k - 1)) :=
      fun idx => if hlt : idx.1 < m₁ + (k - 1) then s ⟨idx.1, hlt⟩ else .A
    refine mem_image.mpr ⟨fevalOfLen f m₂ s', ?_, ?_⟩
    · exact mem_image_of_mem _ (mem_univ _)
    · funext i
      simp only [proj, fevalOfLen_apply, s']
      congr 1
      funext j
      have hlt : i.1 + j.1 < m₁ + (k - 1) := by omega
      simp only [hlt, ↓reduceDIte]
  calc readoutCount f m₁ ≤ ((achievableReadoutsOfLen f m₂).image proj).card := card_le_card hsub
    _ ≤ readoutCount f m₂ := card_image_le

/-- Submultiplicativity of achievable readout counts: every achievable current readout of length
`m₁ + m₂` splits into an achievable prefix of length `m₁` and an achievable suffix of length `m₂`,
so `N_{m₁ + m₂} ≤ N_{m₁} * N_{m₂}`. -/
theorem readoutCount_add_le_mul {k b : ℕ} (f : KMer k → Fin b) (m₁ m₂ : ℕ) :
    readoutCount f (m₁ + m₂) ≤ readoutCount f m₁ * readoutCount f m₂ := by
  let splitReadout : Readout b (m₁ + m₂) → Readout b m₁ × Readout b m₂ :=
    fun c => (fun i => c ⟨i.1, by omega⟩, fun i => c ⟨m₁ + i.1, by omega⟩)
  have hinj : Function.Injective splitReadout := by
    intro c₁ c₂ hEq
    have h1 : (splitReadout c₁).1 = (splitReadout c₂).1 := congrArg Prod.fst hEq
    have h2 : (splitReadout c₁).2 = (splitReadout c₂).2 := congrArg Prod.snd hEq
    funext ⟨i, hi⟩
    by_cases hlt : i < m₁
    · exact congrFun h1 ⟨i, hlt⟩
    · have hge : m₁ ≤ i := Nat.le_of_not_lt hlt
      have hidx : m₁ + (i - m₁) = i := Nat.add_sub_of_le hge
      have := congrFun h2 ⟨i - m₁, by omega⟩
      simpa [splitReadout, hidx] using this
  have hsub : (achievableReadoutsOfLen f (m₁ + m₂)).image splitReadout ⊆
      achievableReadoutsOfLen f m₁ ×ˢ achievableReadoutsOfLen f m₂ := by
    intro p hp
    rcases mem_image.mp hp with ⟨c, hc, rfl⟩
    rcases (mem_achievableReadoutsOfLen_iff f (m₁ + m₂) c).mp hc with ⟨s, rfl⟩
    rw [mem_product, mem_achievableReadoutsOfLen_iff, mem_achievableReadoutsOfLen_iff]
    refine ⟨⟨fun idx => s ⟨idx.1, by omega⟩, ?_⟩, ⟨fun idx => s ⟨m₁ + idx.1, by omega⟩, ?_⟩⟩
    · funext i
      rfl
    · funext i
      simp only [splitReadout, fevalOfLen_apply]
      congr 1
      funext j
      congr 1
      exact Fin.ext (Nat.add_assoc m₁ i.1 j.1).symm
  calc readoutCount f (m₁ + m₂)
      = ((achievableReadoutsOfLen f (m₁ + m₂)).image splitReadout).card :=
        (card_image_of_injective _ hinj).symm
    _ ≤ (achievableReadoutsOfLen f m₁ ×ˢ achievableReadoutsOfLen f m₂).card :=
        card_le_card hsub
    _ = readoutCount f m₁ * readoutCount f m₂ := card_product _ _

/-- The real-valued readout count sequence `m ↦ (readoutCount f m : ℝ)` is submultiplicative. -/
theorem submultiplicative_readoutCount {k b : ℕ} (f : KMer k → Fin b) :
    Submultiplicative (fun m : ℕ => (readoutCount f m : ℝ)) := by
  intro m₁ m₂
  dsimp
  exact_mod_cast readoutCount_add_le_mul f m₁ m₂

/-- The log-base-2 readout count sequence `m ↦ log₂ (readoutCount f m)` is subadditive. -/
theorem subadditive_logb_readoutCount {k b : ℕ} (f : KMer k → Fin b) :
    Subadditive (fun m : ℕ => Real.logb 2 (readoutCount f m : ℝ)) := by
  intro m₁ m₂
  have h1 : (0 : ℝ) < readoutCount f m₁ := by exact_mod_cast readoutCount_pos f m₁
  have h2 : (0 : ℝ) < readoutCount f m₂ := by exact_mod_cast readoutCount_pos f m₂
  have h12 : (0 : ℝ) < readoutCount f (m₁ + m₂) := by exact_mod_cast readoutCount_pos f (m₁ + m₂)
  have hle :
      (readoutCount f (m₁ + m₂) : ℝ) ≤ (readoutCount f m₁ : ℝ) * (readoutCount f m₂ : ℝ) := by
    exact_mod_cast readoutCount_add_le_mul f m₁ m₂
  calc Real.logb 2 (readoutCount f (m₁ + m₂) : ℝ)
      ≤ Real.logb 2 ((readoutCount f m₁ : ℝ) * (readoutCount f m₂ : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) h12 hle
    _ = Real.logb 2 (readoutCount f m₁ : ℝ) + Real.logb 2 (readoutCount f m₂ : ℝ) :=
        Real.logb_mul h1.ne' h2.ne'

theorem logb_readoutCount_nonneg {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    0 ≤ Real.logb 2 (readoutCount f m : ℝ) := by
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast one_le_readoutCount f m

theorem bddBelow_logb_readoutCount_div {k b : ℕ} (f : KMer k → Fin b) :
    BddBelow (Set.range fun m : ℕ => Real.logb 2 (readoutCount f m : ℝ) / m) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact div_nonneg (logb_readoutCount_nonneg f m) (Nat.cast_nonneg m)

/-- **Definition 2 (Capacity `C_f` of the Abstract Nanopore Channel)** (`writeup.tex:100-106`,
equation `\label{eq:rf}`):
The capacity `C_f` (in bits per base) of the abstract nanopore channel determined by `f` is
$$C_f = \lim_{n \to \infty} \frac{\log_2 |\{c \in \{0,\dots,b-1\}^{n-k+1} \mid
  \exists s \in \{A,C,G,T\}^n,\ f^*(s) = c\}|}{n}.$$ -/
noncomputable def capacity {k b : ℕ} (f : KMer k → Fin b) : ℝ :=
  limUnder atTop (fun n : ℕ => Real.logb 2 (readoutCount f (n - k + 1) : ℝ) / (n : ℝ))

theorem capacity_def {k b : ℕ} (f : KMer k → Fin b) :
    capacity f =
      limUnder atTop (fun n : ℕ => Real.logb 2 (readoutCount f (n - k + 1) : ℝ) / (n : ℝ)) := by
  rfl

/-- By Fekete's subadditive lemma (`Subadditive.tendsto_lim`), `(log₂ N_m) / m` converges as
`m → ∞` to `(subadditive_logb_readoutCount f).lim`. -/
theorem tendsto_logb_readoutCount_div {k b : ℕ} (f : KMer k → Fin b) :
    Tendsto (fun m : ℕ => Real.logb 2 (readoutCount f m : ℝ) / (m : ℝ))
      atTop (𝓝 (subadditive_logb_readoutCount f).lim) :=
  (subadditive_logb_readoutCount f).tendsto_lim (bddBelow_logb_readoutCount_div f)

private theorem tendsto_nat_sub_add_one_div (k : ℕ) :
    Tendsto (fun n : ℕ => ((n - k + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h_lim : Tendsto (fun n : ℕ => 1 - ((k : ℝ) - 1) * ((n : ℝ)⁻¹))
      atTop (𝓝 (1 - ((k : ℝ) - 1) * 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero, sub_zero] at h_lim
  refine Filter.Tendsto.congr' ?_ h_lim
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hk : k ≤ n := le_of_max_le_left hn
  have h1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
  rw [hcast]
  field_simp [hn_pos]
  ring

/-- The capacity `C_f` equals the Fekete subadditive limit
`(subadditive_logb_readoutCount f).lim`. -/
theorem capacity_eq_subadditive_lim {k b : ℕ} (f : KMer k → Fin b) :
    capacity f = (subadditive_logb_readoutCount f).lim := by
  have hshift : Tendsto (fun n : ℕ => n - k + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M + k, fun n hn => by omega⟩
  have hcomp : Tendsto (fun n : ℕ =>
      Real.logb 2 (readoutCount f (n - k + 1) : ℝ) / ((n - k + 1 : ℕ) : ℝ))
      atTop (𝓝 (subadditive_logb_readoutCount f).lim) :=
    (tendsto_logb_readoutCount_div f).comp hshift
  have hmul := hcomp.mul (tendsto_nat_sub_add_one_div k)
  rw [mul_one] at hmul
  have h_eq : (fun n : ℕ =>
      (Real.logb 2 (readoutCount f (n - k + 1) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) *
        (((n - k + 1 : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => Real.logb 2 (readoutCount f (n - k + 1) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop k] with n _
    have hne : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_mul_div_cancel₀ hne
  exact (hmul.congr' h_eq).limUnder_eq

/-- Convergence of the capacity limit in Definition 2 (`writeup.tex:103-105`, `\label{eq:rf}`):
$$\lim_{n \to \infty} \frac{\log_2 (\mathrm{readoutCount}\ f\ (n - k + 1))}{n} = C_f.$$ -/
theorem tendsto_capacity {k b : ℕ} (f : KMer k → Fin b) :
    Tendsto (fun n : ℕ => Real.logb 2 (readoutCount f (n - k + 1) : ℝ) / (n : ℝ))
      atTop (𝓝 (capacity f)) := by
  rw [capacity_eq_subadditive_lim]
  have hshift : Tendsto (fun n : ℕ => n - k + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M + k, fun n hn => by omega⟩
  have hcomp := (tendsto_logb_readoutCount_div f).comp hshift
  have hmul := hcomp.mul (tendsto_nat_sub_add_one_div k)
  rw [mul_one] at hmul
  have h_eq : (fun n : ℕ =>
      (Real.logb 2 (readoutCount f (n - k + 1) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) *
        (((n - k + 1 : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => Real.logb 2 (readoutCount f (n - k + 1) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop k] with n _
    have hne : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_mul_div_cancel₀ hne
  exact hmul.congr' h_eq

/-- Unshifted readout-length convergence: `(log₂ (readoutCount f m)) / m → C_f` as `m → ∞`. -/
theorem tendsto_logb_readoutCount_div_capacity {k b : ℕ} (f : KMer k → Fin b) :
    Tendsto (fun m : ℕ => Real.logb 2 (readoutCount f m : ℝ) / (m : ℝ))
      atTop (𝓝 (capacity f)) := by
  rw [capacity_eq_subadditive_lim]
  exact tendsto_logb_readoutCount_div f

/-- Fekete's lower bound for subadditive readout capacities: for every `m ≥ 1`,
`C_f ≤ (log₂ (readoutCount f m)) / m`. -/
theorem capacity_le_logb_readoutCount_div {k b : ℕ} (f : KMer k → Fin b) {m : ℕ} (hm : m ≠ 0) :
    capacity f ≤ Real.logb 2 (readoutCount f m : ℝ) / (m : ℝ) := by
  rw [capacity_eq_subadditive_lim]
  exact (subadditive_logb_readoutCount f).lim_le_div (bddBelow_logb_readoutCount_div f) hm

/-- Equivalent exponential form of Fekete's lower bound: for every `m ∈ ℕ`,
`(2 ^ C_f) ^ m ≤ readoutCount f m`. -/
theorem two_rpow_capacity_pow_le_readoutCount {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    (2 ^ capacity f) ^ m ≤ (readoutCount f m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hle := capacity_le_logb_readoutCount_div f hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hmul : capacity f * (m : ℝ) ≤ Real.logb 2 (readoutCount f m : ℝ) :=
      (le_div_iff₀ hm_pos).mp hle
    have hcnt_pos : (0 : ℝ) < (readoutCount f m : ℝ) := by
      exact_mod_cast readoutCount_pos f m
    calc (2 ^ capacity f) ^ m
        = (2 : ℝ) ^ (capacity f * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (readoutCount f m : ℝ)) :=
          Real.rpow_le_rpow_left_iff (by norm_num) |>.mpr hmul
      _ = (readoutCount f m : ℝ) :=
          Real.rpow_logb (by norm_num) (by norm_num) hcnt_pos

/-- Root-convergence form of the capacity limit (`writeup.tex:166`):
`(readoutCount f m) ^ (1 / m) → 2 ^ C_f` as `m → ∞`. -/
theorem tendsto_readoutCount_rpow_inv {k b : ℕ} (f : KMer k → Fin b) :
    Tendsto (fun m : ℕ => (readoutCount f m : ℝ) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 ((2 : ℝ) ^ capacity f)) := by
  have hlog := tendsto_logb_readoutCount_div_capacity f
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ (Real.logb 2 (readoutCount f m : ℝ) / (m : ℝ)))
      atTop (𝓝 ((2 : ℝ) ^ capacity f)) :=
    (Real.continuous_const_rpow (by norm_num)).continuousAt.tendsto.comp hlog
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  have hcnt_pos : (0 : ℝ) < (readoutCount f m : ℝ) := by
    exact_mod_cast readoutCount_pos f m
  rw [div_eq_mul_inv, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hcnt_pos]

/-- The capacity of any nanopore channel mapping is non-negative (`0 ≤ C_f`). -/
theorem capacity_nonneg {k b : ℕ} (f : KMer k → Fin b) :
    0 ≤ capacity f := by
  refine ge_of_tendsto (tendsto_logb_readoutCount_div_capacity f) ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  exact div_nonneg (logb_readoutCount_nonneg f m) (Nat.cast_nonneg m)

/-- **Observation (`writeup.tex:107-108`)**: If `S` is a collection of DNA strands of length `n`
such that `f*(s)` are all distinct for `s ∈ S` (i.e., `Set.InjOn (feval f hkn) S`), then the number
of distinct current readouts generated by `S` equals `|S|`, so `|S|` distinct messages can be
communicated injectively across the abstract nanopore channel. -/
theorem card_image_feval_eq_of_injOn {k b n : ℕ} (f : KMer k → Fin b) (hkn : k ≤ n)
    (S : Finset (Strand n)) (hinj : Set.InjOn (feval f hkn) (S : Set (Strand n))) :
    (S.image (feval f hkn)).card = S.card :=
  Finset.card_image_of_injOn hinj

/-- **Balanced mapping (`writeup.tex:110`)**: A mapping `f : {A,C,G,T}^k → {0, …, b-1}` is
*balanced* if `|f⁻¹(i)|` is the same for all current levels `i ∈ {0, …, b-1}`. -/
def IsBalanced {k b : ℕ} (f : KMer k → Fin b) : Prop :=
  ∀ i j : Fin b,
    (Finset.univ.filter (fun w : KMer k => f w = i)).card =
      (Finset.univ.filter (fun w : KMer k => f w = j)).card

@[simp]
theorem isBalanced_iff {k b : ℕ} (f : KMer k → Fin b) :
    IsBalanced f ↔ ∀ i j : Fin b,
      (Finset.univ.filter (fun w : KMer k => f w = i)).card =
        (Finset.univ.filter (fun w : KMer k => f w = j)).card := by
  rfl

theorem isBalanced_def {k b : ℕ} (f : KMer k → Fin b) :
    IsBalanced f ↔ ∀ i j : Fin b,
      (Finset.univ.filter (fun w : KMer k => f w = i)).card =
        (Finset.univ.filter (fun w : KMer k => f w = j)).card := by
  rfl

/-- For a balanced mapping `f : {A,C,G,T}^k → Fin b`, each fiber `f⁻¹(i)` has size satisfying
`|f⁻¹(i)| * b = 4^k`. -/
theorem IsBalanced.card_fiber_mul_eq {k b : ℕ} {f : KMer k → Fin b}
    (hf : IsBalanced f) (i : Fin b) :
    (Finset.univ.filter (fun w : KMer k => f w = i)).card * b = 4 ^ k := by
  have hsum : ∑ j : Fin b, (Finset.univ.filter (fun w : KMer k => f w = j)).card = 4 ^ k := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have hconst : ∑ j : Fin b, (Finset.univ.filter (fun w : KMer k => f w = j)).card =
      b * (Finset.univ.filter (fun w : KMer k => f w = i)).card := by
    calc ∑ j : Fin b, (Finset.univ.filter (fun w : KMer k => f w = j)).card
        = ∑ _j : Fin b, (Finset.univ.filter (fun w : KMer k => f w = i)).card := by
          refine Finset.sum_congr rfl fun j _ => hf j i
      _ = b * (Finset.univ.filter (fun w : KMer k => f w = i)).card := by
          simp
  linarith

/-- Every balanced mapping `f : {A,C,G,T}^k → Fin b` is surjective. -/
theorem IsBalanced.surjective {k b : ℕ} {f : KMer k → Fin b} (hf : IsBalanced f) :
    Function.Surjective f := by
  intro i
  have hmul := hf.card_fiber_mul_eq i
  have hpos : 0 < (Finset.univ.filter (fun w : KMer k => f w = i)).card := by
    by_contra h0
    have hzero : (Finset.univ.filter (fun w : KMer k => f w = i)).card = 0 := by omega
    rw [hzero, zero_mul] at hmul
    have : 0 < 4 ^ k := Nat.pos_of_ne_zero (by positivity)
    omega
  rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
  rw [Finset.mem_filter] at hw
  exact ⟨w, hw.2⟩

end Papers.arxiv_2102_01839
