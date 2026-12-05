module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Ugo Dal Lago, Paolo
   Pistone, "On Measure Quantifiers in First-Order Arithmetic (Long Version)", arXiv:2104.12124
   (v1), https://arxiv.org/abs/2104.12124. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12124.RandomFunctions
public import Mathlib.InformationTheory.Coding.PrefixFree
public import TauCeti.Computability.SingleOracle.Primrec

/-!
# Oracle Recursive Functions, Measurability, and Equivalence with PR

This module formalizes Section 4, Part 2 (`Arit.tex`, lines 358–590) and the appendix proof
(`lemma.tex`, lines 1–248) of Antonelli, Dal Lago, and Pistone, *On Measure Quantifiers in
First-Order Arithmetic (Long Version)* (`arXiv:2104.12124v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_12124.OraclePartFun`, `Papers.arxiv_2104_12124.orZero`,
  `Papers.arxiv_2104_12124.orSucc`, `Papers.arxiv_2104_12124.orProj`,
  `Papers.arxiv_2104_12124.orQuery`, `Papers.arxiv_2104_12124.orComp`,
  `Papers.arxiv_2104_12124.orPrec`, `Papers.arxiv_2104_12124.orMin`,
  `Papers.arxiv_2104_12124.InOR`, `Papers.arxiv_2104_12124.inOR_of_natPrimrec'`,
  `Papers.arxiv_2104_12124.inOR_of_natPartrec'`: class $\mathcal{OR}$ and deterministic lifts.
- `Papers.arxiv_2104_12124.auxSet`, `Papers.arxiv_2104_12124.measurableSet_auxSet`,
  `Papers.arxiv_2104_12124.toRandomFunction`: auxiliary sets $f^*$, Lemma 2, and $f^\#$.
- `Papers.arxiv_2104_12124.extCylinder`, `Papers.arxiv_2104_12124.ReturnsTreeAndFun`,
  `Papers.arxiv_2104_12124.exists_inOR_tree_of_inPR`,
  `Papers.arxiv_2104_12124.exists_inOR_of_inPR`: Lemma 3 and Proposition 2 ($\Rightarrow$).
- `Papers.arxiv_2104_12124.encodeNatVec`, `Papers.arxiv_2104_12124.decodeNatVec`,
  `Papers.arxiv_2104_12124.cantorOracle`,
  `Papers.arxiv_2104_12124.exists_singleOracleCode_of_inOR`,
  `Papers.arxiv_2104_12124.exists_inPR_of_inOR`,
  `Papers.arxiv_2104_12124.inPR_iff_exists_inOR_eq_toRandomFunction`: single-oracle compilation
  and Proposition 2 ($\Leftarrow$ and $\Leftrightarrow$).

## Source correspondence

Corresponds to `Arit.tex`, lines 358–590, and
`lemma.tex`, lines 1–248 (`arXiv:2104.12124v1`):
- Definition 8 (``, `Arit.tex`, lines 367–412): `OraclePartFun` through `InOR`.
- Definition 9 (``, lines 436–446), Lemma 2 (``, lines
  455–523), and $f^\#$ (lines 528–536): `auxSet`, `measurableSet_auxSet`, `toRandomFunction`.
- Prefix-free trees (`lemma.tex`, lines 11–41) and Lemma 3 (``, lines 44–228):
  `extCylinder`, `ReturnsTreeAndFun`, `exists_inOR_tree_of_inPR`.
- Proposition 2 (``, `Arit.tex`, lines 544–549, and `lemma.tex`, lines 239–246):
  `exists_inOR_of_inPR`, `exists_inPR_of_inOR`, `inPR_iff_exists_inOR_eq_toRandomFunction`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_12124

open scoped ENNReal

section VectorCoding

/-- Encode a length-`m` tuple of natural numbers into `ℕ` by iterated `Nat.pair`. -/
def encodeNatVec : ∀ {m : ℕ}, List.Vector ℕ m → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair v.head (encodeNatVec v.tail)

/-- Decode `n : ℕ` into a length-`m` tuple of natural numbers by iterated `Nat.unpair`. -/
def decodeNatVec : ∀ (m : ℕ), ℕ → List.Vector ℕ m
  | 0, _ => List.Vector.nil
  | m + 1, n => n.unpair.1 ::ᵥ decodeNatVec m n.unpair.2

@[simp] lemma encodeNatVec_nil : encodeNatVec (List.Vector.nil : List.Vector ℕ 0) = 0 := by rfl
@[simp] lemma encodeNatVec_cons {m : ℕ} (x : ℕ) (xs : List.Vector ℕ m) :
    encodeNatVec (x ::ᵥ xs) = Nat.pair x (encodeNatVec xs) := by rfl
@[simp] lemma decodeNatVec_zero (n : ℕ) : decodeNatVec 0 n = List.Vector.nil := by rfl
@[simp] lemma decodeNatVec_succ (m n : ℕ) :
    decodeNatVec (m + 1) n = n.unpair.1 ::ᵥ decodeNatVec m n.unpair.2 := by rfl

/-- `decodeNatVec m` is a left inverse to `encodeNatVec` on `List.Vector ℕ m`. -/
@[simp] theorem decodeNatVec_encodeNatVec :
    ∀ {m : ℕ} (xs : List.Vector ℕ m), decodeNatVec m (encodeNatVec xs) = xs
  | 0, xs => xs.eq_nil.symm
  | _ + 1, xs => by
    rw [← List.Vector.cons_head_tail xs, encodeNatVec_cons, decodeNatVec_succ, Nat.unpair_pair,
      decodeNatVec_encodeNatVec]

theorem encodeNatVec_injective (m : ℕ) :
    Function.Injective (encodeNatVec : List.Vector ℕ m → ℕ) :=
  Function.LeftInverse.injective (decodeNatVec_encodeNatVec (m := m))

theorem primrec_encodeNatVec : ∀ {m : ℕ}, Primrec (encodeNatVec : List.Vector ℕ m → ℕ)
  | 0 => Primrec.const 0
  | m + 1 => Primrec₂.natPair.comp Primrec.vector_head
      ((primrec_encodeNatVec (m := m)).comp Primrec.vector_tail)

theorem primrec_decodeNatVec : ∀ (m : ℕ), Primrec (decodeNatVec m)
  | 0 => Primrec.const List.Vector.nil
  | m + 1 => Primrec.vector_cons.comp (Primrec.fst.comp Primrec.unpair)
      ((primrec_decodeNatVec m).comp (Primrec.snd.comp Primrec.unpair))

end VectorCoding

section ClassOR

/-- An $m$-ary partial oracle function $f : \mathbb{N}^m \times \mathbb{B}^{\mathbb{N}}
\rightharpoonup \mathbb{N}$. -/
abbrev OraclePartFun (m : ℕ) : Type := List.Vector ℕ m → CantorSpace → Part ℕ

/-- The $k$-ary zero oracle function $f_0(\vec{x}, \omega) = 0$. -/
def orZero (k : ℕ) : OraclePartFun k := fun _ _ ↦ Part.some 0
@[simp] lemma orZero_apply (k : ℕ) (xs : List.Vector ℕ k) (ω : CantorSpace) :
    orZero k xs ω = Part.some 0 := by rfl

/-- The unary successor oracle function $f_s(x, \omega) = x + 1$. -/
def orSucc : OraclePartFun 1 := fun xs _ ↦ Part.some (xs.head + 1)
@[simp] lemma orSucc_apply (xs : List.Vector ℕ 1) (ω : CantorSpace) :
    orSucc xs ω = Part.some (xs.head + 1) := by rfl

/-- The $k$-ary projection oracle function $f_{\pi_i}(x_1, \dots, x_k, \omega) = x_i$. -/
def orProj {k : ℕ} (i : Fin k) : OraclePartFun k := fun xs _ ↦ Part.some (xs.get i)
@[simp] lemma orProj_apply {k : ℕ} (i : Fin k) (xs : List.Vector ℕ k) (ω : CantorSpace) :
    orProj i xs ω = Part.some (xs.get i) := by rfl

/-- The unary oracle query function $f_q(x, \omega) = \omega(x) \in \{0, 1\}$. -/
def orQuery : OraclePartFun 1 := fun xs ω ↦ Part.some (if ω xs.head then 1 else 0)
@[simp] lemma orQuery_apply (xs : List.Vector ℕ 1) (ω : CantorSpace) :
    orQuery xs ω = Part.some (if ω xs.head then 1 else 0) := by rfl

private lemma mem_mOfFn_iff :
    ∀ {n : ℕ} (g : Fin n → Part ℕ) (vs : List.Vector ℕ n),
      vs ∈ List.Vector.mOfFn g ↔ ∀ j : Fin n, vs.get j ∈ g j
  | 0, _, vs => by rw [vs.eq_nil]; simp [List.Vector.mOfFn, pure]
  | n + 1, g, vs => by
    simp only [List.Vector.mOfFn, pure, Bind.bind, Part.mem_bind_iff, Part.mem_some_iff,
      mem_mOfFn_iff (fun j : Fin n ↦ g j.succ), Fin.forall_fin_succ]
    exact ⟨fun ⟨a, ha, tl, htl, hvs⟩ ↦ by subst hvs; simp [ha, htl], fun ⟨h0, htl⟩ ↦
      ⟨vs.head, by simpa [List.Vector.get_zero] using h0, vs.tail,
        fun j ↦ by simpa [List.Vector.get_tail_succ] using htl j,
        (List.Vector.cons_head_tail vs).symm⟩⟩

/-- Oracle composition $h(g_1(\vec{x}, \omega), \dots, g_n(\vec{x}, \omega), \omega)$. -/
def orComp {n m : ℕ} (h : OraclePartFun n) (gs : Fin n → OraclePartFun m) : OraclePartFun m :=
  fun xs ω ↦ (List.Vector.mOfFn fun i ↦ gs i xs ω) >>= fun vs ↦ h vs ω
lemma orComp_def {n m : ℕ} (h : OraclePartFun n) (gs : Fin n → OraclePartFun m) :
    orComp h gs = fun xs ω ↦ (List.Vector.mOfFn fun i ↦ gs i xs ω) >>= fun vs ↦ h vs ω := by rfl
@[simp] theorem mem_orComp_iff {n m : ℕ} {h : OraclePartFun n} {gs : Fin n → OraclePartFun m}
    {xs : List.Vector ℕ m} {ω : CantorSpace} {y : ℕ} :
    y ∈ orComp h gs xs ω ↔
      ∃ vs : List.Vector ℕ n, (∀ i : Fin n, vs.get i ∈ gs i xs ω) ∧ y ∈ h vs ω := by
  simp only [orComp, Bind.bind, Part.mem_bind_iff, mem_mOfFn_iff]

lemma orComp_of_eq_some {n m : ℕ} (h : OraclePartFun n) {gs : Fin n → OraclePartFun m}
    {xs : List.Vector ℕ m} {ω : CantorSpace} {v : Fin n → ℕ}
    (hv : ∀ i, gs i xs ω = Part.some (v i)) :
    orComp h gs xs ω = h (List.Vector.ofFn v) ω := by
  refine Part.ext fun y ↦ mem_orComp_iff.trans
    ⟨fun ⟨vs, hvs, hy⟩ ↦ ?_, fun hy ↦ ⟨List.Vector.ofFn v, fun i ↦ by simp [hv i], hy⟩⟩
  have heq : vs = List.Vector.ofFn v := by
    ext i; have hi := hvs i; rw [hv i, Part.mem_some_iff] at hi; simpa using hi
  exact heq ▸ hy

private def orPrecAux {n : ℕ} (h : OraclePartFun n) (g : OraclePartFun (n + 2))
    (rest : List.Vector ℕ n) (ω : CantorSpace) : ℕ → Part ℕ
  | 0 => h rest ω
  | x + 1 => orPrecAux h g rest ω x >>= fun r ↦ g (r ::ᵥ x ::ᵥ rest) ω

/-- Oracle primitive recursion on the head coordinate. -/
def orPrec {n : ℕ} (h : OraclePartFun n) (g : OraclePartFun (n + 2)) : OraclePartFun (n + 1) :=
  fun xs ω ↦ orPrecAux h g xs.tail ω xs.head
@[simp] theorem orPrec_zero {n : ℕ} (h : OraclePartFun n) (g : OraclePartFun (n + 2))
    (rest : List.Vector ℕ n) (ω : CantorSpace) :
    orPrec h g (0 ::ᵥ rest) ω = h rest ω := by simp [orPrec, orPrecAux]
@[simp] theorem orPrec_succ {n : ℕ} (h : OraclePartFun n) (g : OraclePartFun (n + 2))
    (x : ℕ) (rest : List.Vector ℕ n) (ω : CantorSpace) :
    orPrec h g ((x + 1) ::ᵥ rest) ω =
      (orPrec h g (x ::ᵥ rest) ω >>= fun r ↦ g (r ::ᵥ x ::ᵥ rest) ω) := by
  simp [orPrec, orPrecAux]

/-- Oracle minimization $f(\vec{x}, \omega) = \mu x\,(g(\vec{x}, x, \omega) = 0)$. -/
def orMin {n : ℕ} (g : OraclePartFun (n + 1)) : OraclePartFun n :=
  fun xs ω ↦ Nat.rfind fun x ↦ (fun v ↦ decide (v = 0)) <$> g (vecSnoc xs x) ω
lemma orMin_def {n : ℕ} (g : OraclePartFun (n + 1)) :
    orMin g = fun xs ω ↦ Nat.rfind fun x ↦ (fun v ↦ decide (v = 0)) <$> g (vecSnoc xs x) ω := by
  rfl
@[simp] theorem mem_orMin_iff {n : ℕ} {g : OraclePartFun (n + 1)} {xs : List.Vector ℕ n}
    {ω : CantorSpace} {x : ℕ} :
    x ∈ orMin g xs ω ↔ 0 ∈ g (vecSnoc xs x) ω ∧ ∀ z < x, ∃ v > 0, v ∈ g (vecSnoc xs z) ω := by
  refine (Nat.mem_rfind (p := fun x ↦ (fun v ↦ decide (v = 0)) <$> g (vecSnoc xs x) ω)
    (n := x)).trans ?_
  simp only [Functor.map, Part.mem_map_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨fun ⟨⟨v, hv, hv0⟩, hlt⟩ ↦ ⟨hv0 ▸ hv, fun z hz ↦
      let ⟨u, hu, hne⟩ := hlt hz; ⟨u, Nat.pos_of_ne_zero hne, hu⟩⟩,
    fun ⟨h0, hlt⟩ ↦ ⟨⟨0, h0, rfl⟩, fun {z} hz ↦ let ⟨u, hp, hu⟩ := hlt z hz; ⟨u, hu, hp.ne'⟩⟩⟩

/-- Inductive predicate characterizing the class $\mathcal{OR}$ of oracle recursive functions. -/
inductive InOR : ∀ {m : ℕ}, OraclePartFun m → Prop
  | zero (k : ℕ) : InOR (orZero k)
  | succ : InOR orSucc
  | proj {k : ℕ} (i : Fin k) : InOR (orProj i)
  | query : InOR orQuery
  | comp {n m : ℕ} {h : OraclePartFun n} {gs : Fin n → OraclePartFun m} :
      InOR h → (∀ i, InOR (gs i)) → InOR (orComp h gs)
  | prec {n : ℕ} {h : OraclePartFun n} {g : OraclePartFun (n + 2)} :
      InOR h → InOR g → InOR (orPrec h g)
  | min {n : ℕ} {g : OraclePartFun (n + 1)} : InOR g → InOR (orMin g)

lemma InOR.of_eq {m : ℕ} {f g : OraclePartFun m} (hf : InOR f)
    (heq : ∀ xs ω, f xs ω = g xs ω) : InOR g := (funext fun xs ↦ funext fun ω ↦ heq xs ω) ▸ hf
lemma InOR.reindex {n m : ℕ} {f : OraclePartFun n} (hf : InOR f) (σ : Fin n → Fin m) :
    InOR (fun xs ω ↦ f (List.Vector.ofFn fun i ↦ xs.get (σ i)) ω) :=
  (InOR.comp hf fun i ↦ InOR.proj (σ i)).of_eq fun _ _ ↦ orComp_of_eq_some f fun _ ↦ rfl

/-- Every total primitive recursive function (`Nat.Primrec'`) embeds into `InOR`. -/
theorem inOR_of_natPrimrec' {m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : Nat.Primrec' f) :
    InOR (fun xs _ ↦ Part.some (f xs)) := by
  induction hf with
  | zero => exact InOR.zero 0
  | succ => exact InOR.succ
  | get i => exact InOR.proj i
  | comp _ _ _ ihf ihgs =>
    exact (InOR.comp ihf ihgs).of_eq fun _ _ ↦ orComp_of_eq_some _ fun _ ↦ rfl
  | @prec n f₀ g₀ _ _ ihf ihg =>
    let σ : Fin (n + 2) → Fin (n + 2) :=
      Fin.cases (Fin.succ 0) (Fin.cases 0 fun i : Fin n ↦ i.succ.succ)
    refine (InOR.prec ihf (ihg.reindex σ)).of_eq fun xs ω ↦ ?_
    have hrec : ∀ (x : ℕ) (rest : List.Vector ℕ n),
        orPrec (fun v _ ↦ Part.some (f₀ v))
          (fun w _ ↦ Part.some (g₀ (List.Vector.ofFn fun j ↦ w.get (σ j)))) (x ::ᵥ rest) ω =
          Part.some (x.rec (f₀ rest) fun y IH ↦ g₀ (y ::ᵥ IH ::ᵥ rest)) := by
      intro x rest; induction x with
      | zero => simp
      | succ x ih =>
        rw [orPrec_succ, ih]; simp only [Bind.bind, Part.bind_some]; congr 2; ext j
        refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun i ↦ by simp [σ]) j') j <;>
          { rw [List.Vector.get_ofFn]; dsimp only [σ]
            simp only [Fin.cases_zero, Fin.cases_succ, List.Vector.get_cons_zero,
              List.Vector.get_cons_succ] }
    simpa [List.Vector.cons_head_tail] using hrec xs.head xs.tail

/-- Every deterministic partial recursive function (`Nat.Partrec'`) embeds into `InOR`. -/
theorem inOR_of_natPartrec' {m : ℕ} {f : List.Vector ℕ m →. ℕ} (hf : Nat.Partrec' f) :
    InOR (fun xs _ ↦ f xs) := by
  induction hf with
  | prim hp => exact inOR_of_natPrimrec' hp
  | comp _ _ _ ihf ihgs => exact InOR.comp ihf ihgs
  | @rfind n g₀ _ ihg =>
    let σ : Fin (n + 1) → Fin (n + 1) := Fin.cases (Fin.last n) fun i : Fin n ↦ i.castSucc
    refine (InOR.min (ihg.reindex σ)).of_eq fun xs ω ↦ Part.ext fun x ↦ ?_
    let p : ℕ →. Bool := fun n_1 ↦ Part.some (decide (g₀ (n_1 ::ᵥ xs) = 0))
    refine (mem_orMin_iff (xs := xs) (ω := ω) (x := x)).trans
      ((Nat.mem_rfind (p := p) (n := x)).trans ?_).symm
    have hvec : ∀ z : ℕ, (List.Vector.ofFn fun i ↦ (vecSnoc xs z).get (σ i)) = z ::ᵥ xs :=
      fun z ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [σ]
    simp [p, hvec, eq_comm, Nat.pos_iff_ne_zero]

lemma inOR_of_primrec {m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : Primrec f) :
    InOR (fun xs _ ↦ Part.some (f xs)) := inOR_of_natPrimrec' (Nat.Primrec'.of_prim hf)

/-- Monadic bind appending the intermediate result via `vecSnoc` preserves `InOR`. -/
lemma InOR.bind_snoc {m : ℕ} {f : OraclePartFun m} {g : OraclePartFun (m + 1)}
    (hf : InOR f) (hg : InOR g) :
    InOR (fun xs ω ↦ f xs ω >>= fun r ↦ g (vecSnoc xs r) ω) := by
  let gs : Fin (m + 1) → OraclePartFun m :=
    Fin.snoc (α := fun _ ↦ OraclePartFun m) (fun i ↦ orProj i) f
  refine (InOR.comp (gs := gs) hg fun j ↦ Fin.lastCases (by simpa [gs] using hf)
    (fun i ↦ by simpa [gs] using InOR.proj i) j).of_eq fun xs ω ↦ Part.ext fun y ↦ ?_
  simp only [mem_orComp_iff, Bind.bind, Part.mem_bind_iff]
  refine ⟨fun ⟨vs, hvs, hy⟩ ↦ ⟨vs.get (Fin.last m), by simpa [gs] using hvs (Fin.last m), ?_⟩,
    fun ⟨r, hr, hy⟩ ↦ ⟨vecSnoc xs r, fun j ↦
      Fin.lastCases (by simpa [gs] using hr) (fun i ↦ by simp [gs]) j, hy⟩⟩
  have hveq : vs = vecSnoc xs (vs.get (Fin.last m)) := by
    ext j; refine Fin.lastCases (by simp) (fun i ↦ ?_) j
    have hi := hvs i.castSucc
    simp only [gs, Fin.snoc_castSucc, orProj_apply, Part.mem_some_iff] at hi; simpa using hi
  exact hveq ▸ hy

/-- Post-composing an `InOR` function with a unary primitive recursive map preserves `InOR`. -/
lemma InOR.map_primrec {m : ℕ} {f : OraclePartFun m} {φ : ℕ → ℕ}
    (hf : InOR f) (hφ : Primrec φ) : InOR (fun xs ω ↦ φ <$> f xs ω) := by
  refine (InOR.comp (gs := fun _ : Fin 1 ↦ f)
    (inOR_of_primrec (hφ.comp (Primrec.vector_head (n := 0))))
    (fun _ ↦ hf)).of_eq fun xs ω ↦ Part.ext fun y ↦ ?_
  simp only [mem_orComp_iff, Functor.map, Part.mem_map_iff, Part.mem_some_iff]
  exact ⟨fun ⟨vs, hvs, hy⟩ ↦ ⟨vs.head, by simpa [List.Vector.get_zero] using hvs 0, hy.symm⟩,
    fun ⟨r, hr, hy⟩ ↦ ⟨r ::ᵥ List.Vector.nil, fun i ↦ by rw [Fin.eq_zero i]; simpa using hr,
      by simpa using hy.symm⟩⟩

end ClassOR

section AuxSetAndMeasurability

/-- Auxiliary function $f^*(x_1, \dots, x_m, y) = \{\omega \in \mathbb{B}^{\mathbb{N}} \mid
f(x_1, \dots, x_m, \omega) = y\}$ associated with an oracle function `f`. -/
def auxSet {m : ℕ} (f : OraclePartFun m) (xs : List.Vector ℕ m) (y : ℕ) : Set CantorSpace :=
  {ω | y ∈ f xs ω}
lemma auxSet_def {m : ℕ} (f : OraclePartFun m) (xs : List.Vector ℕ m) (y : ℕ) :
    auxSet f xs y = {ω | y ∈ f xs ω} := by rfl
@[simp] lemma mem_auxSet_iff {m : ℕ} {f : OraclePartFun m} {xs : List.Vector ℕ m} {y : ℕ}
    {ω : CantorSpace} : ω ∈ auxSet f xs y ↔ y ∈ f xs ω := Iff.rfl
lemma pairwise_disjoint_auxSet {m : ℕ} (f : OraclePartFun m) (xs : List.Vector ℕ m) :
    Pairwise fun y₁ y₂ ↦ Disjoint (auxSet f xs y₁) (auxSet f xs y₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Part.mem_unique h₁ h₂)

/-- **Lemma 2** (``): for every oracle recursive function `f` (`InOR f`),
tuple `xs`, and output `y`, the preimage event `auxSet f xs y` is measurable in Cantor space. -/
theorem measurableSet_auxSet {m : ℕ} {f : OraclePartFun m} (hf : InOR f)
    (xs : List.Vector ℕ m) (y : ℕ) : MeasurableSet (auxSet f xs y) := by
  induction hf generalizing y with
  | zero _ => convert MeasurableSet.const (y = 0) using 1; ext; simp
  | succ => convert MeasurableSet.const (y = xs.head + 1) using 1; ext; simp
  | proj i => convert MeasurableSet.const (y = xs.get i) using 1; ext; simp
  | query =>
    rcases y with _ | _ | y
    · convert measurableSet_bitCylinder xs.head false using 1; ext; simp
    · convert measurableSet_bitCylinder xs.head true using 1; ext; simp
    · convert MeasurableSet.empty using 1
      ext ω; simp only [mem_auxSet_iff, orQuery_apply, Set.mem_empty_iff_false, iff_false]
      intro h; rw [Part.mem_some_iff] at h; cases hBit : ω xs.head <;> simp [hBit] at h
  | @comp n _ h gs _ _ ihh ihgs =>
    have heq : auxSet (orComp h gs) xs y =
        ⋃ vs : List.Vector ℕ n, (⋂ i : Fin n, auxSet (gs i) xs (vs.get i)) ∩ auxSet h vs y := by
      ext ω; simp [auxSet]
    rw [heq]; exact MeasurableSet.iUnion fun vs ↦
      (MeasurableSet.iInter fun i ↦ ihgs i xs (vs.get i)).inter (ihh vs y)
  | @prec n h g _ _ ihh ihg =>
    have hrec : ∀ (x : ℕ) (rest : List.Vector ℕ n) (z : ℕ),
        MeasurableSet (auxSet (orPrec h g) (x ::ᵥ rest) z) := by
      intro x rest; induction x with
      | zero => intro z; simpa [auxSet] using ihh rest z
      | succ x ih =>
        intro z
        have heq : auxSet (orPrec h g) ((x + 1) ::ᵥ rest) z =
            ⋃ r : ℕ, auxSet (orPrec h g) (x ::ᵥ rest) r ∩ auxSet g (r ::ᵥ x ::ᵥ rest) z := by
          ext ω; simp [auxSet, Bind.bind]
        rw [heq]; exact MeasurableSet.iUnion fun r ↦ (ih r).inter (ihg (r ::ᵥ x ::ᵥ rest) z)
    simpa [List.Vector.cons_head_tail] using hrec xs.head xs.tail y
  | @min _ g _ ihg =>
    have heq : auxSet (orMin g) xs y = auxSet g (vecSnoc xs y) 0 ∩
        ⋂ z : Fin y, ⋃ v : ℕ, auxSet g (vecSnoc xs z.1) (v + 1) := by
      ext ω
      simp only [mem_auxSet_iff, mem_orMin_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      exact ⟨fun ⟨h0, hlt⟩ ↦ ⟨h0, fun z ↦ let ⟨v, hvpos, hv⟩ := hlt z.1 z.2
          ⟨v - 1, by simpa [Nat.sub_add_cancel hvpos] using hv⟩⟩,
        fun ⟨h0, hlt⟩ ↦ ⟨h0, fun z hz ↦ let ⟨v, hv⟩ := hlt ⟨z, hz⟩; ⟨v + 1, Nat.succ_pos v, hv⟩⟩⟩
    rw [heq]; exact (ihg (vecSnoc xs y) 0).inter
      (MeasurableSet.iInter fun z ↦ MeasurableSet.iUnion fun v ↦ ihg (vecSnoc xs z.1) (v + 1))

private noncomputable def auxWeightENNReal {m : ℕ} (f : OraclePartFun m) (xs : List.Vector ℕ m)
    (y : ℕ) : ℝ≥0∞ := by
  classical
  exact if MeasurableSet (auxSet f xs y) then Computability.fairCoinMeasure (auxSet f xs y) else 0
private lemma tsum_auxWeightENNReal_le_one {m : ℕ} (f : OraclePartFun m)
    (xs : List.Vector ℕ m) : (∑' y : ℕ, auxWeightENNReal f xs y) ≤ 1 := by
  classical
  let S : ℕ → Set CantorSpace := fun y ↦ if MeasurableSet (auxSet f xs y) then auxSet f xs y else ∅
  have hS_meas : ∀ y, MeasurableSet (S y) := fun y ↦ by
    dsimp only [S]; split_ifs with h; exacts [h, MeasurableSet.empty]
  have hS_disj : Pairwise fun y₁ y₂ ↦ Disjoint (S y₁) (S y₂) := fun _ _ hne ↦ by
    refine Disjoint.mono ?_ ?_ (pairwise_disjoint_auxSet f xs hne) <;>
      { dsimp only [S]; split_ifs <;> simp }
  have hS_eq : ∀ y, auxWeightENNReal f xs y = Computability.fairCoinMeasure (S y) := fun y ↦ by
    dsimp only [auxWeightENNReal, S]; split_ifs <;> simp
  simp_rw [hS_eq]; rw [← MeasureTheory.measure_iUnion hS_disj hS_meas]
  exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq Computability.fairCoinMeasure_univ

/-- Associated random function $f^\# : \mathbb{N}^m \to \mathcal{D}(\mathbb{N})$ of `f`. -/
noncomputable def toRandomFunction {m : ℕ} (f : OraclePartFun m) : RandomFunction m :=
  fun xs ↦ PseudoDist.ofENNReal (auxWeightENNReal f xs) (tsum_auxWeightENNReal_le_one f xs)
theorem toRandomFunction_apply_of_measurable {m : ℕ} {f : OraclePartFun m} {xs : List.Vector ℕ m}
    (hmeas : ∀ y, MeasurableSet (auxSet f xs y)) (y : ℕ) :
    toRandomFunction f xs y = Computability.fairCoinMeasure.real (auxSet f xs y) := by
  classical simp [toRandomFunction, auxWeightENNReal, hmeas y, MeasureTheory.measureReal_def]
@[simp] theorem toRandomFunction_apply_of_inOR {m : ℕ} {f : OraclePartFun m} (hf : InOR f)
    (xs : List.Vector ℕ m) (y : ℕ) :
    toRandomFunction f xs y = Computability.fairCoinMeasure.real (auxSet f xs y) :=
  toRandomFunction_apply_of_measurable (measurableSet_auxSet hf xs) y

end AuxSetAndMeasurability

section PrefixFreeTreesAndLemma3

/-- Set $\mathsf{EXT}^n_t$ of $n$-extensions of a finite binary word `t : List Bool`. -/
def extCylinder (n : ℕ) (t : List Bool) : Set CantorSpace :=
  {ω | ∀ i : Fin t.length, ω (n + i.1) = t[i]}
lemma extCylinder_def (n : ℕ) (t : List Bool) :
    extCylinder n t = {ω | ∀ i : Fin t.length, ω (n + i.1) = t[i]} := by rfl
@[simp] lemma mem_extCylinder_iff {n : ℕ} {t : List Bool} {ω : CantorSpace} :
    ω ∈ extCylinder n t ↔ ∀ i : Fin t.length, ω (n + i.1) = t[i] := Iff.rfl
@[simp] lemma extCylinder_nil (n : ℕ) : extCylinder n [] = Set.univ := by ext ω; simp

/-- At offset `0`, `extCylinder 0 t` coincides with `PiNat.wordCylinder t`. -/
@[simp] theorem extCylinder_zero (t : List Bool) : extCylinder 0 t = PiNat.wordCylinder t := by
  ext ω; simp only [mem_extCylinder_iff, zero_add, PiNat.mem_wordCylinder_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- Concatenation decomposition $\mathsf{EXT}^n_{t_1 \cdot t_2} = \mathsf{EXT}^n_{t_1} \cap
\mathsf{EXT}^{n + |t_1|}_{t_2}$. -/
theorem extCylinder_append (n : ℕ) (t₁ t₂ : List Bool) :
    extCylinder n (t₁ ++ t₂) = extCylinder n t₁ ∩ extCylinder (n + t₁.length) t₂ := by
  ext ω; simp only [mem_extCylinder_iff, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  · have hk : i.1 < (t₁ ++ t₂).length := by rw [List.length_append]; omega
    simpa [List.getElem_append_left i.2] using h ⟨i.1, hk⟩
  · have hk : t₁.length + j.1 < (t₁ ++ t₂).length := by rw [List.length_append]; omega
    simpa [Nat.add_assoc, List.getElem_append_right (Nat.le_add_right t₁.length j.1)] using
      h ⟨t₁.length + j.1, hk⟩
  · by_cases hk : k.1 < t₁.length
    · simpa [List.getElem_append_left hk] using h₁ ⟨k.1, hk⟩
    · have hle : t₁.length ≤ k.1 := Nat.le_of_not_lt hk
      have hklen : k.1 < t₁.length + t₂.length := List.length_append ▸ k.2
      have hidx : n + t₁.length + (k.1 - t₁.length) = n + k.1 := by omega
      simpa [hidx, List.getElem_append_right hle] using h₂ ⟨k.1 - t₁.length, by omega⟩

/-- Every $n$-extension cylinder `extCylinder n t` is measurable in Cantor space. -/
theorem measurableSet_extCylinder (n : ℕ) (t : List Bool) : MeasurableSet (extCylinder n t) := by
  have heq : extCylinder n t = ⋂ i : Fin t.length, bitCylinder (n + i.1) t[i] := by ext ω; simp
  rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_bitCylinder (n + i.1) t[i]

/-- Every $n$-extension cylinder `extCylinder n t` has fair-coin measure `2⁻¹ ^ t.length`. -/
@[simp] theorem fairCoinMeasure_extCylinder (n : ℕ) (t : List Bool) :
    Computability.fairCoinMeasure (extCylinder n t) = (2 : ℝ≥0∞)⁻¹ ^ t.length := by
  let s : Finset ℕ := (Finset.range t.length).map ⟨fun i ↦ n + i, add_right_injective n⟩
  let B : ℕ → Set Bool := fun m ↦ if hm : m - n < t.length then {t[m - n]} else Set.univ
  have heq : extCylinder n t = Set.pi (s : Set ℕ) B := by
    ext ω; simp only [mem_extCylinder_iff, Set.mem_pi, Finset.mem_coe]
    refine ⟨fun h m hm ↦ ?_, fun h i ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      have hi' : i < t.length := Finset.mem_range.mp hi; simp [B, hi', h ⟨i, hi'⟩]
    · simpa [B, i.2] using h (n + i.1) (Finset.mem_map.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩)
  rw [heq, Computability.fairCoinMeasure_def, MeasureTheory.Measure.infinitePi_pi]
  · rw [Finset.prod_map, Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, Finset.card_range]
    have hi' : i < t.length := Finset.mem_range.mp hi; simp [B, hi']
  · exact fun _ _ ↦ MeasurableSet.of_discrete

/-- Real fair-coin measure of `extCylinder n t` equals `(1 / 2) ^ t.length`. -/
@[simp] theorem fairCoinMeasure_real_extCylinder (n : ℕ) (t : List Bool) :
    Computability.fairCoinMeasure.real (extCylinder n t) = (1 / 2 : ℝ) ^ t.length := by
  rw [MeasureTheory.measureReal_def, fairCoinMeasure_extCylinder, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma prefix_of_mem_extCylinder {n : ℕ} {t₁ t₂ : List Bool} {ω : CantorSpace}
    (h₁ : ω ∈ extCylinder n t₁) (h₂ : ω ∈ extCylinder n t₂) (hle : t₁.length ≤ t₂.length) :
    t₁ <+: t₂ := by
  have htake : t₁ = t₂.take t₁.length := List.ext_getElem (by simp [hle]) fun i hi₁ _ ↦ by
    rw [List.getElem_take]; exact (h₁ ⟨i, hi₁⟩).symm.trans (h₂ ⟨i, Nat.lt_of_lt_of_le hi₁ hle⟩)
  exact htake ▸ List.take_prefix t₁.length t₂

theorem eq_of_mem_extCylinder_of_isPrefixFree {X : Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) {n : ℕ} {t₁ t₂ : List Bool}
    (ht₁ : t₁ ∈ X) (ht₂ : t₂ ∈ X) {ω : CantorSpace}
    (h₁ : ω ∈ extCylinder n t₁) (h₂ : ω ∈ extCylinder n t₂) : t₁ = t₂ := by
  rcases le_total t₁.length t₂.length with hle | hle
  · exact hX t₁ ht₁ t₂ ht₂ (prefix_of_mem_extCylinder h₁ h₂ hle)
  · exact (hX t₂ ht₂ t₁ ht₁ (prefix_of_mem_extCylinder h₂ h₁ hle)).symm

theorem disjoint_extCylinder_of_isPrefixFree {X : Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (n : ℕ) {t₁ t₂ : List Bool}
    (ht₁ : t₁ ∈ X) (ht₂ : t₂ ∈ X) (hne : t₁ ≠ t₂) :
    Disjoint (extCylinder n t₁) (extCylinder n t₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_extCylinder_of_isPrefixFree hX ht₁ ht₂ h₁ h₂)

/-- Predicate stating that `g : OraclePartFun (n + 1)` returns a prefix-free tree `X` and an
`X`-function `h : X → ℕ` on input tuple `ms` (`lemma.tex`, lines 29–41). -/
def ReturnsTreeAndFun {n : ℕ} (g : OraclePartFun (n + 1)) (ms : List.Vector ℕ n)
    (X : Set (List Bool)) (h : X → ℕ) : Prop :=
  InformationTheory.IsPrefixFree X ∧ ∀ (k : ℕ) (ω : CantorSpace),
    ((g (vecSnoc ms k) ω).Dom ↔ ∃ t : X, ω ∈ extCylinder k t.1) ∧
    ∀ (t : X), ω ∈ extCylinder k t.1 → Nat.pair (h t) t.1.length ∈ g (vecSnoc ms k) ω
lemma returnsTreeAndFun_def {n : ℕ} (g : OraclePartFun (n + 1)) (ms : List.Vector ℕ n)
    (X : Set (List Bool)) (h : X → ℕ) :
    ReturnsTreeAndFun g ms X h = (InformationTheory.IsPrefixFree X ∧ ∀ (k : ℕ) (ω : CantorSpace),
      ((g (vecSnoc ms k) ω).Dom ↔ ∃ t : X, ω ∈ extCylinder k t.1) ∧
      ∀ (t : X), ω ∈ extCylinder k t.1 → Nat.pair (h t) t.1.length ∈ g (vecSnoc ms k) ω) := by rfl
lemma ReturnsTreeAndFun.mem_iff {n : ℕ} {g : OraclePartFun (n + 1)} {ms : List.Vector ℕ n}
    {X : Set (List Bool)} {h : X → ℕ} (hg : ReturnsTreeAndFun g ms X h)
    (k : ℕ) (ω : CantorSpace) (q : ℕ) :
    q ∈ g (vecSnoc ms k) ω ↔ ∃ t : X, ω ∈ extCylinder k t.1 ∧ q = Nat.pair (h t) t.1.length := by
  refine ⟨fun hq ↦ ?_, fun ⟨t, ht, hq⟩ ↦ hq ▸ (hg.2 k ω).2 t ht⟩
  obtain ⟨t, ht⟩ := (hg.2 k ω).1.mp (Part.dom_iff_mem.mpr ⟨q, hq⟩)
  exact ⟨t, ht, Part.mem_unique hq ((hg.2 k ω).2 t ht)⟩
private lemma ReturnsTreeAndFun.congr_fun {n₁ n₂ : ℕ}
    {g₁ : OraclePartFun (n₁ + 1)} {g₂ : OraclePartFun (n₂ + 1)}
    {ms₁ : List.Vector ℕ n₁} {ms₂ : List.Vector ℕ n₂} {X : Set (List Bool)} {h : X → ℕ}
    (hg : ReturnsTreeAndFun g₁ ms₁ X h)
    (heq : ∀ k ω, g₂ (vecSnoc ms₂ k) ω = g₁ (vecSnoc ms₁ k) ω) :
    ReturnsTreeAndFun g₂ ms₂ X h := ⟨hg.1, fun k ω ↦ by rw [heq k ω]; exact hg.2 k ω⟩

private noncomputable def treeWeightENNReal (X : Set (List Bool)) (h : X → ℕ) (y : ℕ) : ℝ≥0∞ :=
  ∑' t : X, if h t = y then (2 : ℝ≥0∞)⁻¹ ^ t.1.length else 0
private lemma tsum_tree_le_one {X : Set (List Bool)} (hX : InformationTheory.IsPrefixFree X) :
    (∑' t : X, (2 : ℝ≥0∞)⁻¹ ^ t.1.length) ≤ 1 := by
  rw [← Computability.fairCoinMeasure_biUnion_of_isPrefixFree hX]
  exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq Computability.fairCoinMeasure_univ
private lemma treeWeightENNReal_le_one {X : Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (h : X → ℕ) (y : ℕ) :
    treeWeightENNReal X h y ≤ 1 :=
  (tsum_le_tsum fun t ↦ by split_ifs <;> simp).trans (tsum_tree_le_one hX)
private lemma toReal_treeWeightENNReal (X : Set (List Bool)) (h : X → ℕ) (y : ℕ) :
    (treeWeightENNReal X h y).toReal =
      ∑' t : X, if h t = y then (1 / 2 : ℝ) ^ t.1.length else 0 := by
  rw [treeWeightENNReal, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun t ↦ ?_; split_ifs <;> simp [ENNReal.toReal_pow, one_div]
  · intro t; split_ifs; exacts [ENNReal.pow_ne_top (by simp), by simp]
private lemma ennreal_eq_treeWeightENNReal {d : PseudoDist} {X : Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) {h : X → ℕ}
    (hd : ∀ y, d y = ∑' t : X, if h t = y then (1 / 2 : ℝ) ^ t.1.length else 0) (y : ℕ) :
    d.ennreal y = treeWeightENNReal X h y := by
  rw [PseudoDist.ennreal_apply, hd y, ← toReal_treeWeightENNReal X h y]
  exact ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (treeWeightENNReal_le_one hX h y))
private lemma tsum_subTree_eq {X : Set (List Bool)} (P : X → Prop) [DecidablePred P] :
    (∑' s : {s | ∃ ht : s ∈ X, P ⟨s, ht⟩}, (2 : ℝ≥0∞)⁻¹ ^ s.1.length) =
      ∑' t : X, if P t then (2 : ℝ≥0∞)⁻¹ ^ t.1.length else 0 := by
  let e : {s | ∃ ht : s ∈ X, P ⟨s, ht⟩} ≃ {t : X | P t} :=
    ⟨fun s ↦ ⟨⟨s.1, s.2.1⟩, s.2.2⟩, fun t ↦ ⟨t.1.1, t.1.2, t.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (e.tsum_eq (fun t : {t : X | P t} ↦ (2 : ℝ≥0∞)⁻¹ ^ t.1.1.length)).trans ?_
  rw [tsum_subtype {t : X | P t} (fun t : X ↦ (2 : ℝ≥0∞)⁻¹ ^ t.1.length)]
  exact tsum_congr fun t ↦ by simp [Set.indicator_apply]

private def depConcatTree (X : Set (List Bool)) (Y : X → Set (List Bool)) : Set (List Bool) :=
  {v | ∃ (t : X) (s : Y t), t.1 ++ s.1 = v}
private lemma depConcat_prefix {X : Set (List Bool)} {Y : X → Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (hY : ∀ t : X, InformationTheory.IsPrefixFree (Y t))
    {t₁ t₂ : X} {s₁ : Y t₁} {s₂ : Y t₂} (hpref : t₁.1 ++ s₁.1 <+: t₂.1 ++ s₂.1) :
    ∃ h : t₁ = t₂, h ▸ s₁ = s₂ := by
  obtain ⟨r, hr⟩ := hpref; rw [List.append_assoc] at hr
  have ht_eq : t₁ = t₂ := Subtype.ext <| by
    rcases List.append_eq_append_iff.mp hr with ⟨as, has, _⟩ | ⟨bs, hbs, _⟩
    · exact hX t₁.1 t₁.2 t₂.1 t₂.2 ⟨as, has.symm⟩
    · exact (hX t₂.1 t₂.2 t₁.1 t₁.2 ⟨bs, hbs.symm⟩).symm
  subst ht_eq
  exact ⟨rfl, Subtype.ext (hY t₁ s₁.1 s₁.2 s₂.1 s₂.2 ⟨r, List.append_cancel_left hr⟩)⟩
private lemma isPrefixFree_depConcatTree {X : Set (List Bool)} {Y : X → Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (hY : ∀ t : X, InformationTheory.IsPrefixFree (Y t)) :
    InformationTheory.IsPrefixFree (depConcatTree X Y) := by
  rintro v₁ ⟨t₁, s₁, rfl⟩ v₂ ⟨t₂, s₂, rfl⟩ hpref
  obtain ⟨ht, hs⟩ := depConcat_prefix hX hY hpref; subst ht; subst hs; rfl
private noncomputable def depConcatEquiv {X : Set (List Bool)} {Y : X → Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (hY : ∀ t : X, InformationTheory.IsPrefixFree (Y t)) :
    (Σ t : X, Y t) ≃ depConcatTree X Y :=
  Equiv.ofBijective (fun p ↦ ⟨p.1.1 ++ p.2.1, p.1, p.2, rfl⟩) ⟨by
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ heq
    obtain ⟨ht, hs⟩ := depConcat_prefix hX hY ⟨[], by simpa using congr_arg Subtype.val heq⟩
    subst ht; subst hs; rfl, fun ⟨_, t, s, rfl⟩ ↦ ⟨⟨t, s⟩, rfl⟩⟩
private noncomputable def depConcatLabel {X : Set (List Bool)} {Y : X → Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (hY : ∀ t : X, InformationTheory.IsPrefixFree (Y t))
    (H : (Σ t : X, Y t) → ℕ) : depConcatTree X Y → ℕ :=
  fun u ↦ H ((depConcatEquiv hX hY).symm u)
@[simp] private lemma depConcatLabel_equiv {X : Set (List Bool)} {Y : X → Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (hY : ∀ t : X, InformationTheory.IsPrefixFree (Y t))
    (H : (Σ t : X, Y t) → ℕ) (p : Σ t : X, Y t) :
    depConcatLabel hX hY H (depConcatEquiv hX hY p) = H p :=
  congr_arg H ((depConcatEquiv hX hY).symm_apply_apply p)
@[simp] private lemma depConcatLabel_mk {X : Set (List Bool)} {Y : X → Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (hY : ∀ t : X, InformationTheory.IsPrefixFree (Y t))
    (H : (Σ t : X, Y t) → ℕ) (t : X) (s : Y t) :
    depConcatLabel hX hY H ⟨t.1 ++ s.1, t, s, rfl⟩ = H ⟨t, s⟩ := depConcatLabel_equiv hX hY H ⟨t, s⟩

private lemma treeWeightENNReal_depConcat {X : Set (List Bool)} {Y : ℕ → Set (List Bool)}
    (hX : InformationTheory.IsPrefixFree X) (hY : ∀ v : ℕ, InformationTheory.IsPrefixFree (Y v))
    (h₁ : X → ℕ) (h₂ : ∀ v : ℕ, Y v → ℕ) (φ : ℕ → ℕ → ℕ) (y : ℕ) :
    treeWeightENNReal (depConcatTree X (fun t ↦ Y (h₁ t)))
      (depConcatLabel hX (fun t ↦ hY (h₁ t)) (fun p ↦ φ (h₁ p.1) (h₂ (h₁ p.1) p.2))) y =
      ∑' v : ℕ, treeWeightENNReal X h₁ v *
        ∑' s : Y v, if φ v (h₂ v s) = y then (2 : ℝ≥0∞)⁻¹ ^ s.1.length else 0 := by
  let G : ℕ → ℝ≥0∞ := fun v ↦ ∑' s : Y v, if φ v (h₂ v s) = y then (2 : ℝ≥0∞)⁻¹ ^ s.1.length else 0
  have hbij := (depConcatEquiv hX (fun t : X ↦ hY (h₁ t))).tsum_eq
    (fun u ↦ if depConcatLabel hX (fun t ↦ hY (h₁ t))
      (fun p ↦ φ (h₁ p.1) (h₂ (h₁ p.1) p.2)) u = y then (2 : ℝ≥0∞)⁻¹ ^ u.1.length else 0)
  rw [treeWeightENNReal, ← hbij, tsum_sigma']
  have hlhs : (∑' (t : X) (s : Y (h₁ t)),
      if depConcatLabel hX (fun t ↦ hY (h₁ t)) (fun p ↦ φ (h₁ p.1) (h₂ (h₁ p.1) p.2))
        (depConcatEquiv hX (fun t ↦ hY (h₁ t)) ⟨t, s⟩) = y then
        (2 : ℝ≥0∞)⁻¹ ^ (depConcatEquiv hX (fun t ↦ hY (h₁ t)) ⟨t, s⟩).1.length else 0) =
      ∑' t : X, (2 : ℝ≥0∞)⁻¹ ^ t.1.length * G (h₁ t) := by
    refine tsum_congr fun t ↦ ?_; rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun s ↦ ?_
    have hlen : (depConcatEquiv hX (fun t ↦ hY (h₁ t)) ⟨t, s⟩).1.length =
        t.1.length + s.1.length := List.length_append
    rw [depConcatLabel_equiv, hlen, pow_add]; split_ifs <;> simp
  have hsplit : ∀ t : X, (2 : ℝ≥0∞)⁻¹ ^ t.1.length * G (h₁ t) =
      ∑' v : ℕ, (if h₁ t = v then (2 : ℝ≥0∞)⁻¹ ^ t.1.length else 0) * G v := fun t ↦ by
    rw [tsum_eq_single (h₁ t) (fun v hv ↦ by simp [hv.symm])]; simp
  rw [hlhs]; simp_rw [hsplit]; rw [tsum_comm]
  exact tsum_congr fun v ↦ by rw [ENNReal.tsum_mul_right, treeWeightENNReal]

private lemma primrec_vec_get {k : ℕ} (i : Fin k) :
    Primrec (fun v : List.Vector ℕ k ↦ v.get i) := (Nat.Primrec'.get i).to_prim
private lemma primrec_vecInit {k : ℕ} :
    Primrec (vecInit : List.Vector ℕ (k + 1) → List.Vector ℕ k) :=
  (Primrec.vector_ofFn fun i : Fin k ↦ primrec_vec_get i.castSucc).of_eq fun v ↦ by ext i; simp
private lemma primrec_vecLast {k : ℕ} : Primrec (List.Vector.last : List.Vector ℕ (k + 1) → ℕ) :=
  (primrec_vec_get (Fin.last k)).of_eq fun _ ↦ rfl
private lemma primrec_vecSnoc {α : Type*} [Primcodable α] {k : ℕ}
    {f : α → List.Vector ℕ k} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ vecSnoc (f a) (g a)) :=
  Primrec.vector_toList_iff.mp <| (Primrec.list_concat.comp (Primrec.vector_toList.comp hf)
    hg).of_eq fun a ↦ (toList_vecSnoc (f a) (g a)).symm
private lemma InOR.comp_primrec_vec {n m : ℕ} {f : OraclePartFun n}
    {Φ : List.Vector ℕ m → List.Vector ℕ n} (hf : InOR f) (hΦ : Primrec Φ) :
    InOR (fun xs ω ↦ f (Φ xs) ω) :=
  (InOR.comp hf fun i ↦ inOR_of_primrec ((primrec_vec_get i).comp hΦ)).of_eq fun xs ω ↦ by
    rw [orComp_of_eq_some f fun _ ↦ rfl]; exact congr_arg (fun v ↦ f v ω) (by ext i; simp)

private lemma inOR_map_pair_len {m a : ℕ} {φ : ℕ → ℕ → ℕ} {g : OraclePartFun a}
    {arg : List.Vector ℕ (m + 1) → List.Vector ℕ a}
    (hφ : Primrec₂ φ) (hg : InOR g) (harg : Primrec arg) :
    InOR (fun u ω ↦
      (fun q₂ ↦ Nat.pair (φ u.last.unpair.1 q₂.unpair.1) (u.last.unpair.2 + q₂.unpair.2)) <$>
        g (arg u) ω) := by
  let hq₁ := primrec_vecLast.comp (primrec_vecInit (k := m + 1))
  let hq₂ := primrec_vecLast (k := m + 1)
  let hcomb : Primrec (fun v : List.Vector ℕ (m + 2) ↦
      Nat.pair (φ (vecInit v).last.unpair.1 v.last.unpair.1)
        ((vecInit v).last.unpair.2 + v.last.unpair.2)) :=
    Primrec₂.natPair.comp
      (hφ.comp (Primrec.fst.comp (Primrec.unpair.comp hq₁))
        (Primrec.fst.comp (Primrec.unpair.comp hq₂)))
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.unpair.comp hq₁))
        (Primrec.snd.comp (Primrec.unpair.comp hq₂)))
  exact (InOR.bind_snoc (hg.comp_primrec_vec harg) (inOR_of_primrec hcomb)).of_eq
    fun _ _ ↦ Part.ext fun _ ↦ by simp [Bind.bind, Functor.map, eq_comm]

private def orPrecSnoc {m : ℕ} (base : OraclePartFun m) (step : OraclePartFun (m + 2)) :
    OraclePartFun (m + 1) :=
  fun v ω ↦ Nat.rec (motive := fun _ ↦ Part ℕ) (base (vecInit v) ω)
    (fun y ih ↦ ih >>= fun r ↦ step (vecSnoc (vecSnoc (vecInit v) y) r) ω) v.last
@[simp] private lemma orPrecSnoc_zero {m : ℕ} (base : OraclePartFun m)
    (step : OraclePartFun (m + 2)) (xs : List.Vector ℕ m) (ω : CantorSpace) :
    orPrecSnoc base step (vecSnoc xs 0) ω = base xs ω := by simp [orPrecSnoc]
@[simp] private lemma orPrecSnoc_succ {m : ℕ} (base : OraclePartFun m)
    (step : OraclePartFun (m + 2)) (xs : List.Vector ℕ m) (y : ℕ) (ω : CantorSpace) :
    orPrecSnoc base step (vecSnoc xs (y + 1)) ω =
      (orPrecSnoc base step (vecSnoc xs y) ω >>= fun r ↦ step (vecSnoc (vecSnoc xs y) r) ω) := by
  simp [orPrecSnoc]
private lemma InOR.prec_snoc {m : ℕ} {base : OraclePartFun m} {step : OraclePartFun (m + 2)}
    (hbase : InOR base) (hstep : InOR step) : InOR (orPrecSnoc base step) := by
  let rearrangeStep : List.Vector ℕ (m + 2) → List.Vector ℕ (m + 2) :=
    fun w ↦ vecSnoc (vecSnoc w.tail.tail w.tail.head) w.head
  have hRearr : Primrec rearrangeStep :=
    primrec_vecSnoc (primrec_vecSnoc (Primrec.vector_tail.comp Primrec.vector_tail)
      (Primrec.vector_head.comp Primrec.vector_tail)) Primrec.vector_head
  refine ((InOR.prec hbase (hstep.comp_primrec_vec hRearr)).comp_primrec_vec
    (Primrec.vector_cons.comp primrec_vecLast primrec_vecInit)).of_eq fun v ω ↦ ?_
  have hrec : ∀ (z : ℕ) (xs : List.Vector ℕ m),
      orPrec base (fun w ω' ↦ step (rearrangeStep w) ω') (z ::ᵥ xs) ω =
        Nat.rec (motive := fun _ ↦ Part ℕ) (base xs ω)
          (fun y ih ↦ ih >>= fun r ↦ step (vecSnoc (vecSnoc xs y) r) ω) z := by
    intro z xs; induction z with
    | zero => simp
    | succ z ih =>
      rw [orPrec_succ, ih]; exact congr_arg (Part.bind _) (funext fun r ↦ by simp [rearrangeStep])
  exact hrec v.last (vecInit v)

private def seqTreeOR {n : ℕ} (φ : ℕ → ℕ → ℕ) (g₁ : OraclePartFun (n + 1))
    (g₂ : OraclePartFun (n + 2)) : OraclePartFun (n + 1) :=
  fun w ω ↦ g₁ w ω >>= fun q₁ ↦
    (fun q₂ ↦ Nat.pair (φ q₁.unpair.1 q₂.unpair.1) (q₁.unpair.2 + q₂.unpair.2)) <$>
      g₂ (vecSnoc (vecSnoc (vecInit w) q₁.unpair.1) (w.last + q₁.unpair.2)) ω
private lemma inOR_seqTreeOR {n : ℕ} {φ : ℕ → ℕ → ℕ} {g₁ : OraclePartFun (n + 1)}
    {g₂ : OraclePartFun (n + 2)} (hφ : Primrec₂ φ) (hg₁ : InOR g₁) (hg₂ : InOR g₂) :
    InOR (seqTreeOR φ g₁ g₂) :=
  (InOR.bind_snoc hg₁ (inOR_map_pair_len hφ hg₂ (primrec_vecSnoc
    (primrec_vecSnoc (primrec_vecInit.comp primrec_vecInit)
      (Primrec.fst.comp (Primrec.unpair.comp primrec_vecLast)))
    (Primrec.nat_add.comp (primrec_vecLast.comp primrec_vecInit)
      (Primrec.snd.comp (Primrec.unpair.comp primrec_vecLast)))))).of_eq fun _ _ ↦ by
    simp [seqTreeOR, Bind.bind]

private lemma returnsTreeAndFun_seqTreeOR {n : ℕ} {φ : ℕ → ℕ → ℕ}
    {g₁ : OraclePartFun (n + 1)} {g₂ : OraclePartFun (n + 2)} {ms : List.Vector ℕ n}
    {X : Set (List Bool)} {h₁ : X → ℕ} {Y : ℕ → Set (List Bool)} {h₂ : ∀ v, Y v → ℕ}
    (hg₁ : ReturnsTreeAndFun g₁ ms X h₁)
    (hg₂ : ∀ v, ReturnsTreeAndFun g₂ (vecSnoc ms v) (Y v) (h₂ v)) :
    ReturnsTreeAndFun (seqTreeOR φ g₁ g₂) ms (depConcatTree X (fun t ↦ Y (h₁ t)))
      (depConcatLabel hg₁.1 (fun t ↦ (hg₂ (h₁ t)).1) (fun p ↦ φ (h₁ p.1) (h₂ (h₁ p.1) p.2))) := by
  have hmem : ∀ (k : ℕ) (ω : CantorSpace) (u : depConcatTree X (fun t ↦ Y (h₁ t))),
      ω ∈ extCylinder k u.1 → Nat.pair (depConcatLabel hg₁.1 (fun t ↦ (hg₂ (h₁ t)).1)
        (fun p ↦ φ (h₁ p.1) (h₂ (h₁ p.1) p.2)) u) u.1.length ∈
        seqTreeOR φ g₁ g₂ (vecSnoc ms k) ω := by
    rintro k ω ⟨_, t, s, rfl⟩ hu; rw [extCylinder_append] at hu; rw [depConcatLabel_mk]
    simp only [seqTreeOR, Bind.bind, Part.mem_bind_iff, Functor.map, Part.mem_map_iff,
      vecInit_vecSnoc, last_vecSnoc, List.length_append]
    refine ⟨Nat.pair (h₁ t) t.1.length, (hg₁.2 k ω).2 t hu.1, ?_⟩; rw [Nat.unpair_pair]
    exact ⟨Nat.pair (h₂ (h₁ t) s) s.1.length, ((hg₂ (h₁ t)).2 (k + t.1.length) ω).2 s hu.2, by simp⟩
  refine ⟨isPrefixFree_depConcatTree hg₁.1 (fun t ↦ (hg₂ (h₁ t)).1),
    fun k ω ↦ ⟨⟨fun hdom ↦ ?_, fun ⟨u, hu⟩ ↦ Part.dom_iff_mem.mpr ⟨_, hmem k ω u hu⟩⟩, hmem k ω⟩⟩
  obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp hdom
  simp only [seqTreeOR, Bind.bind, Part.mem_bind_iff, Functor.map, Part.mem_map_iff,
    vecInit_vecSnoc, last_vecSnoc] at hq
  obtain ⟨q₁, hq₁, q₂, hq₂, _⟩ := hq
  obtain ⟨t, ht, rfl⟩ := (hg₁.mem_iff k ω q₁).mp hq₁; rw [Nat.unpair_pair] at hq₂
  obtain ⟨s, hs, _⟩ := ((hg₂ (h₁ t)).mem_iff (k + t.1.length) ω q₂).mp hq₂
  exact ⟨⟨t.1 ++ s.1, t, s, rfl⟩, (extCylinder_append k t.1 s.1).symm ▸ ⟨ht, hs⟩⟩

private lemma exists_inOR_tree_of_det {n : ℕ} (f : RandomFunction n)
    (φ : List.Vector ℕ n → ℕ) (hφ : Primrec φ)
    (hf : ∀ ms y, f ms y = if y = φ ms then 1 else 0) :
    ∃ (g : OraclePartFun (n + 1)), InOR g ∧
      ∃ (X : List.Vector ℕ n → Set (List Bool)) (h : ∀ ms, X ms → ℕ),
        (∀ ms, ReturnsTreeAndFun g ms (X ms) (h ms)) ∧
        ∀ (ms : List.Vector ℕ n) (y : ℕ),
          f ms y = ∑' t : X ms, if h ms t = y then (1 / 2 : ℝ) ^ t.1.length else 0 := by
  let g : OraclePartFun (n + 1) := fun w _ ↦ Part.some (Nat.pair (φ (vecInit w)) 0)
  have hpf : InformationTheory.IsPrefixFree ({[]} : Set (List Bool)) := by rintro _ rfl _ rfl _; rfl
  refine ⟨g, inOR_of_primrec (Primrec₂.natPair.comp (hφ.comp primrec_vecInit) (Primrec.const 0)),
    fun _ ↦ {[]}, fun ms _ ↦ φ ms, fun ms ↦ ⟨hpf, fun k ω ↦ ⟨?_, ?_⟩⟩, fun ms y ↦ ?_⟩
  · simp only [g, Part.some_dom, true_iff]; exact ⟨⟨[], rfl⟩, by simp⟩
  · rintro ⟨t, ht⟩ _; rw [Set.mem_singleton_iff] at ht; subst ht; simp [g]
  · rw [tsum_eq_single ⟨[], rfl⟩ (fun ⟨_, ht⟩ hne ↦ False.elim (hne (Subtype.ext ht))), hf ms y]
    simp [eq_comm]

private lemma exists_inOR_tree_vec {n : ℕ} :
    ∀ {p : ℕ} (fs : Fin p → RandomFunction n) (gs : Fin p → OraclePartFun (n + 1))
      (Xs : Fin p → List.Vector ℕ n → Set (List Bool)) (hs : ∀ j ms, Xs j ms → ℕ),
      (∀ j, InOR (gs j)) → (∀ j ms, ReturnsTreeAndFun (gs j) ms (Xs j ms) (hs j ms)) →
      (∀ j ms v, treeWeightENNReal (Xs j ms) (hs j ms) v = (fs j ms).ennreal v) →
      ∃ (gVec : OraclePartFun (n + 1)), InOR gVec ∧
        ∃ (XVec : List.Vector ℕ n → Set (List Bool)) (hVec : ∀ ms, XVec ms → ℕ),
          (∀ ms, ReturnsTreeAndFun gVec ms (XVec ms) (hVec ms)) ∧
          ∀ (ms : List.Vector ℕ n) (c : ℕ),
            treeWeightENNReal (XVec ms) (hVec ms) c =
              ∑' vs : List.Vector ℕ p,
                if encodeNatVec vs = c then ∏ j : Fin p, (fs j ms).ennreal (vs.get j) else 0
  | 0, _, _, _, _, _, _, _ => by
    obtain ⟨g₀, hg₀, X₀, h₀, hret₀, hw₀⟩ :=
      exists_inOR_tree_of_det (detToRandom fun _ : List.Vector ℕ n ↦ 0)
        (fun _ ↦ 0) (Primrec.const 0) fun _ _ ↦ detToRandom_apply _ _ _
    refine ⟨g₀, hg₀, X₀, h₀, hret₀, fun ms c ↦ ?_⟩
    rw [← ennreal_eq_treeWeightENNReal (hret₀ ms).1 (hw₀ ms) c,
      tsum_eq_single List.Vector.nil (fun v hne ↦ False.elim (hne v.eq_nil))]
    simp only [PseudoDist.ennreal_apply, detToRandom_apply, encodeNatVec_nil, eq_comm,
      Finset.univ_eq_empty, Finset.prod_empty]; split_ifs <;> simp
  | p + 1, fs, gs, Xs, hs, hgs, hret, hw => by
    obtain ⟨gTail, hgTail, XTail, hTail, hretTail, hwTail⟩ :=
      exists_inOR_tree_vec (fun i : Fin p ↦ fs i.succ) (fun i ↦ gs i.succ)
        (fun i ↦ Xs i.succ) (fun i ↦ hs i.succ) (fun i ↦ hgs i.succ)
        (fun i ↦ hret i.succ) (fun i ↦ hw i.succ)
    let gTailLift : OraclePartFun (n + 2) :=
      fun w ω ↦ gTail (vecSnoc (vecInit (vecInit w)) w.last) ω
    have hgStep : InOR (seqTreeOR Nat.pair (gs 0) gTailLift) :=
      inOR_seqTreeOR Primrec₂.natPair (hgs 0) (hgTail.comp_primrec_vec
        (primrec_vecSnoc (primrec_vecInit.comp primrec_vecInit) primrec_vecLast))
    refine ⟨_, hgStep, fun ms ↦ depConcatTree (Xs 0 ms) (fun _ ↦ XTail ms),
      fun ms ↦ depConcatLabel (hret 0 ms).1 (fun _ ↦ (hretTail ms).1)
        (fun q ↦ Nat.pair (hs 0 ms q.1) (hTail ms q.2)),
      fun ms ↦ returnsTreeAndFun_seqTreeOR (hret 0 ms)
        (fun _ ↦ (hretTail ms).congr_fun fun _ _ ↦ by simp [gTailLift]), fun ms c ↦ ?_⟩
    rw [treeWeightENNReal_depConcat (hret 0 ms).1 (fun _ ↦ (hretTail ms).1)
      (hs 0 ms) (fun _ ↦ hTail ms) Nat.pair c]
    have dinner : ∀ v₀ : ℕ,
        (∑' s : XTail ms, if Nat.pair v₀ (hTail ms s) = c then (2 : ℝ≥0∞)⁻¹ ^ s.1.length else 0) =
          if v₀ = c.unpair.1 then treeWeightENNReal (XTail ms) (hTail ms) c.unpair.2 else 0 := by
      intro v₀; split_ifs with hv₀
      · subst hv₀; rw [treeWeightENNReal]; refine tsum_congr fun s ↦ ?_
        have hp : (Nat.pair c.unpair.1 (hTail ms s) = c) ↔ (hTail ms s = c.unpair.2) :=
          ⟨fun h ↦ by rw [← h, Nat.unpair_pair], fun h ↦ by rw [h, Nat.pair_unpair]⟩
        simp [hp]
      · convert tsum_zero with s
        exact ite_eq_right_iff.mpr fun hp ↦ False.elim (hv₀ (by rw [← hp, Nat.unpair_pair]))
    simp_rw [dinner, hw 0 ms]
    rw [tsum_eq_single c.unpair.1 (by intro v hv; simp [hv])]
    simp only [↓reduceIte, hwTail ms c.unpair.2]
    let consEquiv : ℕ × List.Vector ℕ p ≃ List.Vector ℕ (p + 1) :=
      ⟨fun q ↦ q.1 ::ᵥ q.2, fun v ↦ (v.head, v.tail), fun ⟨_, _⟩ ↦ by simp,
        List.Vector.cons_head_tail⟩
    rw [← consEquiv.tsum_eq, tsum_prod', tsum_eq_single c.unpair.1 (by
      intro v₀ hv₀; convert tsum_zero with tl; exact ite_eq_right_iff.mpr fun hp ↦
        False.elim (hv₀ (by simpa [consEquiv] using congr_arg (fun u ↦ u.unpair.1) hp))),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun tl ↦ ?_
    have hp : (encodeNatVec (consEquiv (c.unpair.1, tl)) = c) ↔ (encodeNatVec tl = c.unpair.2) := by
      simp only [consEquiv, Equiv.coe_fn_mk, encodeNatVec_cons]
      exact ⟨fun h ↦ by rw [← h, Nat.unpair_pair], fun h ↦ by rw [h, Nat.pair_unpair]⟩
    simp only [hp]; split_ifs <;> simp [consEquiv, Fin.prod_univ_succ]

/-- **Lemma 3** (``, `lemma.tex`, lines 44–228): for every probabilistic recursive
function `f` (`InPR f`), there is an oracle recursive function `g` (`InOR g`) returning
a prefix-free tree `X ms` and labeling `h ms : X ms → ℕ` on every input tuple `ms` whose dyadic
leaf weights sum to `f ms y`. -/
theorem exists_inOR_tree_of_inPR {n : ℕ} {f : RandomFunction n} (hf : InPR f) :
    ∃ (g : OraclePartFun (n + 1)), InOR g ∧
      ∃ (X : List.Vector ℕ n → Set (List Bool)) (h : ∀ ms, X ms → ℕ),
        (∀ ms, ReturnsTreeAndFun g ms (X ms) (h ms)) ∧
        ∀ (ms : List.Vector ℕ n) (y : ℕ),
          f ms y = ∑' t : X ms, if h ms t = y then (1 / 2 : ℝ) ^ t.1.length else 0 := by
  induction hf with
  | zero => exact exists_inOR_tree_of_det prZero _ (Primrec.const 0) fun _ _ ↦ prZero_apply _ _
  | succ =>
    exact exists_inOR_tree_of_det prSucc (fun xs ↦ xs.head + 1)
      (Primrec.succ.comp Primrec.vector_head) fun _ _ ↦ prSucc_apply _ _
  | proj i =>
    exact exists_inOR_tree_of_det (prProj i) (fun xs ↦ xs.get i) (primrec_vec_get i)
      fun _ _ ↦ prProj_apply _ _ _
  | fairCoin =>
    let qLast : OraclePartFun 2 := fun w ω ↦ orQuery (w.last ::ᵥ List.Vector.nil) ω
    have hqLast : InOR qLast :=
      InOR.query.comp_primrec_vec (Primrec.vector_cons.comp primrec_vecLast (Primrec.const _))
    let g : OraclePartFun 2 :=
      fun w ω ↦ qLast w ω >>= fun bit ↦ Part.some (Nat.pair (w.head + bit) 1)
    have hg : InOR g := (InOR.bind_snoc hqLast (inOR_of_primrec
      (Primrec₂.natPair.comp (Primrec.nat_add.comp (Primrec.vector_head.comp primrec_vecInit)
        primrec_vecLast) (Primrec.const 1)))).of_eq fun u ω ↦ by simp [g, Bind.bind]
    let X : List.Vector ℕ 1 → Set (List Bool) := fun _ ↦ {[false], [true]}
    let h : ∀ ms, X ms → ℕ := fun ms t ↦ if t.1 = [true] then ms.head + 1 else ms.head
    have hpf : InformationTheory.IsPrefixFree ({[false], [true]} : Set (List Bool)) := by
      rintro t₁ (rfl | rfl) t₂ (rfl | rfl) ⟨_, h'⟩ <;> try rfl
      all_goals injection h' with h''; cases h''
    refine ⟨g, hg, X, h, fun ms ↦ ⟨hpf, fun k ω ↦ ⟨?_, ?_⟩⟩, fun ms y ↦ ?_⟩
    · simp only [g, qLast, orQuery_apply, Bind.bind, Part.bind_some, Part.some_dom, true_iff]
      cases hbit : ω k
      · exact ⟨⟨[false], Or.inl rfl⟩, fun i ↦ by rw [Fin.eq_zero i]; simpa using hbit⟩
      · exact ⟨⟨[true], Or.inr rfl⟩, fun i ↦ by rw [Fin.eq_zero i]; simpa using hbit⟩
    · have hhead : (vecSnoc ms k).head = ms.head := by
        simpa [← List.Vector.get_zero] using get_vecSnoc_castSucc ms k 0
      rintro ⟨t, rfl | rfl⟩ ht <;>
        { have hbit := ht ⟨0, Nat.zero_lt_one⟩; simp [g, qLast, h, hhead] at hbit ⊢; simp [hbit] }
    · let eB : Bool ≃ X ms :=
        ⟨fun b ↦ if b then ⟨[true], Or.inr rfl⟩ else ⟨[false], Or.inl rfl⟩,
          fun t ↦ decide (t.1 = [true]), fun b ↦ by cases b <;> rfl,
          fun ⟨_, ht⟩ ↦ by rcases ht with rfl | rfl <;> rfl⟩
      rw [← eB.tsum_eq, tsum_fintype, Fintype.sum_bool]
      simp [eB, h, prFairCoin_apply, eq_comm, add_comm]
  | @comp p n₀ f' fs _ _ ihf' ihfs =>
    obtain ⟨g', hg', Y, h', hret', hw'⟩ := ihf'
    choose gs hgs_all using ihfs; choose Xs hs hret_hw using fun j ↦ (hgs_all j).2
    have hw_enn : ∀ j ms v, treeWeightENNReal (Xs j ms) (hs j ms) v = (fs j ms).ennreal v :=
      fun j ms v ↦ (ennreal_eq_treeWeightENNReal ((hret_hw j).1 ms).1 ((hret_hw j).2 ms) v).symm
    obtain ⟨gVec, hgVec, XVec, hVec, hretVec, hwVec⟩ :=
      exists_inOR_tree_vec fs gs Xs hs (fun j ↦ (hgs_all j).1) (fun j ms ↦ (hret_hw j).1 ms) hw_enn
    let g'Lift : OraclePartFun (n₀ + 2) :=
      fun w ω ↦ g' (vecSnoc (decodeNatVec p (vecInit w).last) w.last) ω
    have hgComp : InOR (seqTreeOR (fun _ v₂ ↦ v₂) gVec g'Lift) :=
      inOR_seqTreeOR Primrec.snd.to₂ hgVec (hg'.comp_primrec_vec
        (primrec_vecSnoc ((primrec_decodeNatVec p).comp (primrec_vecLast.comp primrec_vecInit))
          primrec_vecLast))
    refine ⟨_, hgComp, fun ms ↦ depConcatTree (XVec ms) (fun t ↦ Y (decodeNatVec p (hVec ms t))),
      fun ms ↦ depConcatLabel (hretVec ms).1 (fun t ↦ (hret' (decodeNatVec p (hVec ms t))).1)
        (fun q ↦ h' (decodeNatVec p (hVec ms q.1)) q.2),
      fun ms ↦ returnsTreeAndFun_seqTreeOR (hretVec ms)
        (fun c ↦ (hret' (decodeNatVec p c)).congr_fun fun _ _ ↦ by simp [g'Lift]), fun ms y ↦ ?_⟩
    rw [← toReal_treeWeightENNReal _ _ y,
      treeWeightENNReal_depConcat (hretVec ms).1 (fun c ↦ (hret' (decodeNatVec p c)).1)
        (hVec ms) (fun c ↦ h' (decodeNatVec p c)) (fun _ v₂ ↦ v₂) y]
    have hY_enn : ∀ c : ℕ, (∑' s : Y (decodeNatVec p c),
        if h' (decodeNatVec p c) s = y then (2 : ℝ≥0∞)⁻¹ ^ s.1.length else 0) =
        (f' (decodeNatVec p c)).ennreal y :=
      fun c ↦ (ennreal_eq_treeWeightENNReal (hret' (decodeNatVec p c)).1
        (hw' (decodeNatVec p c)) y).symm
    simp_rw [hY_enn, hwVec ms, ← ENNReal.tsum_mul_right]; rw [tsum_comm]
    have hcomm : (∑' vs : List.Vector ℕ p, ∑' c : ℕ,
        (if encodeNatVec vs = c then ∏ j : Fin p, (fs j ms).ennreal (vs.get j) else 0) *
          (f' (decodeNatVec p c)).ennreal y) =
        ∑' vs : List.Vector ℕ p, (f' vs).ennreal y * ∏ j : Fin p, (fs j ms).ennreal (vs.get j) :=
      tsum_congr fun vs ↦ by
        rw [tsum_eq_single (encodeNatVec vs) (by intro c hc; simp [hc.symm])]; simp [mul_comm]
    rw [hcomm, ENNReal.tsum_toReal_eq fun vs ↦ ENNReal.mul_ne_top ((f' vs).ennreal_ne_top y)
      (ENNReal.prod_ne_top fun j _ ↦ (fs j ms).ennreal_ne_top (vs.get j)), prComp_apply]
    refine tsum_congr fun vs ↦ ?_
    rw [ENNReal.toReal_mul, (f' vs).toReal_ennreal, ENNReal.toReal_prod]
    exact congr_arg _ (Finset.prod_congr rfl fun j _ ↦ ((fs j ms).toReal_ennreal _).symm)
  | @prec k f₀ fStep _ _ ih₀ ihStep =>
    obtain ⟨g₀, hg₀, X₀, h₀, hret₀, hw₀⟩ := ih₀
    obtain ⟨gStep, hgStep, XStep, hStep, hretStep, hwStep⟩ := ihStep
    let argStep : List.Vector ℕ ((k + 1) + 2) → List.Vector ℕ (k + 3) := fun u ↦
      let msk := vecInit (vecInit u)
      vecSnoc (vecSnoc (vecSnoc (vecInit msk) (vecInit u).last) u.last.unpair.1)
        (msk.last + u.last.unpair.2)
    have hArgStep : Primrec argStep := by
      let hmsk := primrec_vecInit.comp (primrec_vecInit (k := k + 1 + 1))
      exact primrec_vecSnoc (primrec_vecSnoc
        (primrec_vecSnoc (primrec_vecInit.comp hmsk) (primrec_vecLast.comp primrec_vecInit))
        (Primrec.fst.comp (Primrec.unpair.comp primrec_vecLast)))
        (Primrec.nat_add.comp (primrec_vecLast.comp hmsk)
          (Primrec.snd.comp (Primrec.unpair.comp primrec_vecLast)))
    let stepComb : OraclePartFun ((k + 1) + 2) := fun u ω ↦
      (fun q₂ ↦ Nat.pair q₂.unpair.1 (u.last.unpair.2 + q₂.unpair.2)) <$> gStep (argStep u) ω
    let gRec := orPrecSnoc g₀ stepComb
    let swapLastTwo : List.Vector ℕ ((k + 1) + 1) → List.Vector ℕ ((k + 1) + 1) :=
      fun w ↦ vecSnoc (vecSnoc (vecInit (vecInit w)) w.last) (vecInit w).last
    let gOut : OraclePartFun ((k + 1) + 1) := fun w ω ↦ gRec (swapLastTwo w) ω
    have hgOut : InOR gOut :=
      (InOR.prec_snoc hg₀ (inOR_map_pair_len Primrec.snd.to₂ hgStep hArgStep)).comp_primrec_vec
        (primrec_vecSnoc (primrec_vecSnoc (primrec_vecInit.comp primrec_vecInit) primrec_vecLast)
          (primrec_vecLast.comp primrec_vecInit))
    let PFBundle := Σ S : {S : Set (List Bool) // InformationTheory.IsPrefixFree S}, S.1 → ℕ
    let XH : List.Vector ℕ k → ℕ → PFBundle :=
      fun ms ↦ Nat.rec (motive := fun _ ↦ PFBundle) ⟨⟨X₀ ms, (hret₀ ms).1⟩, h₀ ms⟩ fun y ih ↦
        ⟨⟨depConcatTree ih.1.1 (fun t ↦ XStep (vecSnoc (vecSnoc ms y) (ih.2 t))),
          isPrefixFree_depConcatTree ih.1.2 fun t ↦ (hretStep (vecSnoc (vecSnoc ms y) (ih.2 t))).1⟩,
         depConcatLabel ih.1.2 (fun t ↦ (hretStep (vecSnoc (vecSnoc ms y) (ih.2 t))).1)
           (fun p ↦ hStep (vecSnoc (vecSnoc ms y) (ih.2 p.1)) p.2)⟩
    have hXH : ∀ (ms : List.Vector ℕ k) (z : ℕ),
        ReturnsTreeAndFun (fun u ω ↦ gOut (vecSnoc (vecSnoc (vecInit u) z) u.last) ω)
          ms (XH ms z).1.1 (XH ms z).2 ∧
        ∀ y : ℕ, treeWeightENNReal (XH ms z).1.1 (XH ms z).2 y =
          (prPrec f₀ fStep (vecSnoc ms z)).ennreal y := by
      intro ms z; induction z with
      | zero =>
        refine ⟨(hret₀ ms).congr_fun fun _ _ ↦ by simp [gOut, gRec, swapLastTwo], fun y ↦ ?_⟩
        dsimp only [XH]; rw [prPrec_vecSnoc_zero]
        exact (ennreal_eq_treeWeightENNReal (hret₀ ms).1 (hw₀ ms) y).symm
      | succ z ih =>
        have hret_succ : ReturnsTreeAndFun
            (fun u ω ↦ gOut (vecSnoc (vecSnoc (vecInit u) (z + 1)) u.last) ω)
            ms (XH ms (z + 1)).1.1 (XH ms (z + 1)).2 :=
          (returnsTreeAndFun_seqTreeOR (φ := fun _ v₂ ↦ v₂) ih.1
            (g₂ := fun w ω ↦ gStep (vecSnoc (vecSnoc (vecSnoc (vecInit (vecInit w)) z)
              (vecInit w).last) w.last) ω)
            (fun v ↦ (hretStep (vecSnoc (vecSnoc ms z) v)).congr_fun fun _ _ ↦ by simp)).congr_fun
            fun _ _ ↦ by simp [gOut, gRec, swapLastTwo, stepComb, argStep, seqTreeOR]
        refine ⟨hret_succ, fun y ↦ ?_⟩
        have hW_le := treeWeightENNReal_le_one hret_succ.1 (XH ms (z + 1)).2 y
        have hW_eq : treeWeightENNReal (XH ms (z + 1)).1.1 (XH ms (z + 1)).2 y =
            ∑' v : ℕ, (prPrec f₀ fStep (vecSnoc ms z)).ennreal v *
              (fStep (vecSnoc (vecSnoc ms z) v)).ennreal y := by
          dsimp only [XH]
          rw [treeWeightENNReal_depConcat (XH ms z).1.2
            (fun v ↦ (hretStep (vecSnoc (vecSnoc ms z) v)).1)
            (XH ms z).2 (fun v ↦ hStep (vecSnoc (vecSnoc ms z) v)) (fun _ v₂ ↦ v₂) y]
          have hStep_enn : ∀ v : ℕ, (∑' s : XStep (vecSnoc (vecSnoc ms z) v),
              if hStep (vecSnoc (vecSnoc ms z) v) s = y then (2 : ℝ≥0∞)⁻¹ ^ s.1.length else 0) =
              (fStep (vecSnoc (vecSnoc ms z) v)).ennreal y :=
            fun v ↦ (ennreal_eq_treeWeightENNReal (hretStep (vecSnoc (vecSnoc ms z) v)).1
              (hwStep (vecSnoc (vecSnoc ms z) v)) y).symm
          simp_rw [hStep_enn, ih.2]
        have htoReal : (treeWeightENNReal (XH ms (z + 1)).1.1 (XH ms (z + 1)).2 y).toReal =
            prPrec f₀ fStep (vecSnoc ms (z + 1)) y := by
          rw [hW_eq, ENNReal.tsum_toReal_eq fun v ↦ ENNReal.mul_ne_top
            (PseudoDist.ennreal_ne_top _ _) (PseudoDist.ennreal_ne_top _ _), prPrec_vecSnoc_succ]
          exact tsum_congr fun _ ↦ by
            rw [ENNReal.toReal_mul, PseudoDist.toReal_ennreal, PseudoDist.toReal_ennreal]
        rw [PseudoDist.ennreal_apply, ← htoReal,
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hW_le)]
    refine ⟨gOut, hgOut, fun v ↦ (XH (vecInit v) v.last).1.1, fun v ↦ (XH (vecInit v) v.last).2,
      fun v ↦ ((hXH (vecInit v) v.last).1).congr_fun fun _ _ ↦ by simp, fun v y ↦ ?_⟩
    rw [← toReal_treeWeightENNReal _ _ y, (hXH (vecInit v) v.last).2 y, vecSnoc_vecInit_last,
      PseudoDist.toReal_ennreal]
  | @min n₀ f₁ _ ih₁ =>
    obtain ⟨g₁, hg₁, X₁, h₁, hret₁, hw₁⟩ := ih₁
    let XPos := fun ms z ↦ {s | ∃ ht : s ∈ X₁ (vecSnoc ms z), 0 < h₁ (vecSnoc ms z) ⟨s, ht⟩}
    let XZero := fun ms z ↦ {s | ∃ ht : s ∈ X₁ (vecSnoc ms z), h₁ (vecSnoc ms z) ⟨s, ht⟩ = 0}
    have hpfPos : ∀ ms z, InformationTheory.IsPrefixFree (XPos ms z) :=
      fun ms z ↦ (hret₁ (vecSnoc ms z)).1.anti fun _ ⟨ht, _⟩ ↦ ht
    have hpfZero : ∀ ms z, InformationTheory.IsPrefixFree (XZero ms z) :=
      fun ms z ↦ (hret₁ (vecSnoc ms z)).1.anti fun _ ⟨ht, _⟩ ↦ ht
    let XPref : List.Vector ℕ n₀ → ℕ → Set (List Bool) :=
      fun ms ↦ Nat.rec ({[]} : Set (List Bool)) fun z acc ↦ depConcatTree acc (fun _ ↦ XPos ms z)
    have hpfPref : ∀ ms y, InformationTheory.IsPrefixFree (XPref ms y) := fun ms y ↦ by
      induction y with
      | zero => rintro _ rfl _ rfl _; rfl
      | succ z ih => exact isPrefixFree_depConcatTree ih (fun _ ↦ hpfPos ms z)
    let XStop := fun ms y ↦ depConcatTree (XPref ms y) (fun _ ↦ XZero ms y)
    have hpfStop : ∀ ms y, InformationTheory.IsPrefixFree (XStop ms y) :=
      fun ms y ↦ isPrefixFree_depConcatTree (hpfPref ms y) (fun _ ↦ hpfZero ms y)
    have hPrefSplit : ∀ ms z d u, u ∈ XPref ms (z + 1 + d) →
        ∃ (p : XPref ms z) (t : XPos ms z) (r : List Bool), p.1 ++ t.1 ++ r = u := by
      intro ms z d; induction d with
      | zero => rintro u ⟨p, t, rfl⟩; exact ⟨p, t, [], by simp⟩
      | succ d ih =>
        rintro u ⟨p', t', rfl⟩; obtain ⟨p, t, r, hp⟩ := ih p'.1 p'.2
        exact ⟨p, t, r ++ t'.1, by simp [← hp, List.append_assoc]⟩
    have hEqOfAppend : ∀ {S : Set (List Bool)}, InformationTheory.IsPrefixFree S →
        ∀ {a b c d : List Bool}, a ∈ S → b ∈ S → a ++ c = b ++ d → a = b := by
      intro S hS a b c d ha hb h
      rcases List.append_eq_append_iff.mp h with ⟨as, has, _⟩ | ⟨bs, hbs, _⟩
      · exact hS a ha b hb ⟨as, has.symm⟩
      · exact (hS b hb a ha ⟨bs, hbs.symm⟩).symm
    have hStopLtFalse : ∀ ms {y₁ y₂ u₁ u₂} (r₁ r₂ : List Bool),
        y₁ < y₂ → u₁ ∈ XStop ms y₁ → u₂ ∈ XStop ms y₂ → u₁ ++ r₁ = u₂ ++ r₂ → False := by
      rintro ms y₁ y₂ u₁ u₂ r₁ r₂ hlt ⟨p₁, ⟨t₁, ht₁, hz₁⟩, rfl⟩ ⟨p₂', t₂', rfl⟩ heq0
      have hd : y₂ = y₁ + 1 + (y₂ - (y₁ + 1)) := by omega
      obtain ⟨p₂, ⟨t₂, ht₂, hp₂⟩, r₂', hp₂_eq⟩ :=
        hPrefSplit ms y₁ (y₂ - (y₁ + 1)) p₂'.1 (hd ▸ p₂'.2)
      have heq : p₁.1 ++ (t₁ ++ r₁) = p₂.1 ++ (t₂ ++ (r₂' ++ t₂'.1 ++ r₂)) := by
        simpa [← hp₂_eq, List.append_assoc] using heq0
      have hp_eq := hEqOfAppend (hpfPref ms y₁) p₁.2 p₂.2 heq; rw [hp_eq] at heq
      have ht_eq := hEqOfAppend (hret₁ (vecSnoc ms y₁)).1 ht₁ ht₂ (List.append_cancel_left heq)
      subst ht_eq; exact hp₂.ne' hz₁
    have hStopNoPrefix : ∀ ms {y₁ y₂ u₁ u₂},
        u₁ ∈ XStop ms y₁ → u₂ ∈ XStop ms y₂ → u₁ <+: u₂ → y₁ = y₂ ∧ u₁ = u₂ := by
      intro ms y₁ y₂ u₁ u₂ hu₁ hu₂ ⟨r, hr⟩
      rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · exact False.elim (hStopLtFalse ms r [] hlt hu₁ hu₂ (by simpa using hr))
      · exact ⟨rfl, hpfStop ms y₁ u₁ hu₁ u₂ hu₂ ⟨r, hr⟩⟩
      · exact False.elim (hStopLtFalse ms [] r hgt hu₂ hu₁ (by simpa using hr.symm))
    let XMin : List.Vector ℕ n₀ → Set (List Bool) := fun ms ↦ ⋃ y : ℕ, XStop ms y
    have hpfMin : ∀ ms, InformationTheory.IsPrefixFree (XMin ms) := fun ms u₁ hu₁ u₂ hu₂ hpref ↦ by
      obtain ⟨y₁, hy₁⟩ := Set.mem_iUnion.mp hu₁; obtain ⟨y₂, hy₂⟩ := Set.mem_iUnion.mp hu₂
      exact (hStopNoPrefix ms hy₁ hy₂ hpref).2
    let hMin : ∀ ms, XMin ms → ℕ := fun ms u ↦ Classical.choose (Set.mem_iUnion.mp u.2)
    have hhMin_eq : ∀ ms (u : XMin ms) y, u.1 ∈ XStop ms y → hMin ms u = y := fun ms u y hy ↦
      (hStopNoPrefix ms (Classical.choose_spec (Set.mem_iUnion.mp u.2)) hy (List.prefix_refl u.1)).1
    let baseChain : OraclePartFun (n₀ + 1) :=
      fun msk ω ↦ g₁ (vecSnoc (vecSnoc (vecInit msk) 0) msk.last) ω
    let argChain : List.Vector ℕ ((n₀ + 1) + 2) → List.Vector ℕ (n₀ + 2) := fun u ↦
      let msk := vecInit (vecInit u)
      vecSnoc (vecSnoc (vecInit msk) ((vecInit u).last + 1)) (msk.last + u.last.unpair.2)
    have hArgChain : Primrec argChain := by
      let hmsk := primrec_vecInit.comp (primrec_vecInit (k := n₀ + 1 + 1))
      exact primrec_vecSnoc (primrec_vecSnoc (primrec_vecInit.comp hmsk)
        (Primrec.succ.comp (primrec_vecLast.comp primrec_vecInit)))
        (Primrec.nat_add.comp (primrec_vecLast.comp hmsk)
          (Primrec.snd.comp (Primrec.unpair.comp primrec_vecLast)))
    let stepChain : OraclePartFun ((n₀ + 1) + 2) := fun u ω ↦
      (fun qNext ↦ Nat.pair qNext.unpair.1 (u.last.unpair.2 + qNext.unpair.2)) <$> g₁ (argChain u) ω
    let gChain := orPrecSnoc baseChain stepChain
    have hgChain : InOR gChain := InOR.prec_snoc
      (hg₁.comp_primrec_vec
        (primrec_vecSnoc (primrec_vecSnoc primrec_vecInit (Primrec.const 0)) primrec_vecLast))
      (inOR_map_pair_len Primrec.snd.to₂ hg₁ hArgChain)
    let gTest : OraclePartFun (n₀ + 2) := fun v ω ↦ (fun q ↦ q.unpair.1) <$> gChain v ω
    let gMin : OraclePartFun (n₀ + 1) := fun msk ω ↦
      orMin gTest msk ω >>= fun y ↦ (fun q ↦ Nat.pair y q.unpair.2) <$> gChain (vecSnoc msk y) ω
    have hgMin : InOR gMin := by
      have hAfter : InOR (fun msky : List.Vector ℕ (n₀ + 2) ↦ fun ω ↦
          gChain msky ω >>= fun q ↦ Part.some (Nat.pair msky.last q.unpair.2)) :=
        (InOR.bind_snoc hgChain (inOR_of_primrec
          (Primrec₂.natPair.comp (primrec_vecLast.comp primrec_vecInit)
            (Primrec.snd.comp (Primrec.unpair.comp primrec_vecLast))))).of_eq fun _ _ ↦ by
          simp [Bind.bind]
      exact (InOR.bind_snoc (InOR.min (hgChain.map_primrec (Primrec.fst.comp Primrec.unpair)))
        hAfter).of_eq fun _ _ ↦ Part.ext fun _ ↦ by
        simp [gMin, gTest, Bind.bind, Functor.map, eq_comm]
    have hChainSpec : ∀ (ms : List.Vector ℕ n₀) (k : ℕ) (ω : CantorSpace) (y : ℕ),
        (∀ p : XPref ms y, ω ∈ extCylinder k p.1 →
          ∀ t : X₁ (vecSnoc ms y), ω ∈ extCylinder (k + p.1.length) t.1 →
            Nat.pair (h₁ (vecSnoc ms y) t) (p.1.length + t.1.length) ∈
              gChain (vecSnoc (vecSnoc ms k) y) ω) ∧
        (∀ q ∈ gChain (vecSnoc (vecSnoc ms k) y) ω,
          (∀ z < y, ∃ u > 0, u ∈ gTest (vecSnoc (vecSnoc ms k) z) ω) →
          ∃ (p : XPref ms y) (t : X₁ (vecSnoc ms y)),
            ω ∈ extCylinder k p.1 ∧ ω ∈ extCylinder (k + p.1.length) t.1 ∧
            q = Nat.pair (h₁ (vecSnoc ms y) t) (p.1.length + t.1.length)) := by
      intro ms k ω y; induction y with
      | zero =>
        refine ⟨fun ⟨p, hp⟩ _ t ht ↦ ?_, fun q hq _ ↦ ?_⟩
        · change p ∈ ({[]} : Set (List Bool)) at hp; rw [Set.mem_singleton_iff] at hp; subst hp
          simpa [gChain, baseChain] using ((hret₁ (vecSnoc ms 0)).2 k ω).2 t (by simpa using ht)
        · simp only [gChain, orPrecSnoc_zero, baseChain, vecInit_vecSnoc, last_vecSnoc] at hq
          obtain ⟨t, ht, rfl⟩ := ((hret₁ (vecSnoc ms 0)).mem_iff k ω q).mp hq
          exact ⟨⟨[], rfl⟩, t, by simp, by simpa using ht, by simp⟩
      | succ y ih =>
        refine ⟨fun ⟨_, p, ⟨t₀, ht₀, _⟩, rfl⟩ hp t ht ↦ ?_, fun q hq hpos_all ↦ ?_⟩
        · rw [extCylinder_append] at hp
          simp only [gChain, orPrecSnoc_succ, stepChain, argChain, Bind.bind, Part.mem_bind_iff,
            Functor.map, Part.mem_map_iff, vecInit_vecSnoc, last_vecSnoc]
          refine ⟨Nat.pair (h₁ (vecSnoc ms y) ⟨t₀, ht₀⟩) (p.1.length + t₀.length),
            ih.1 p hp.1 ⟨t₀, ht₀⟩ hp.2, ?_⟩
          rw [Nat.unpair_pair]
          exact ⟨Nat.pair (h₁ (vecSnoc ms (y + 1)) t) t.1.length,
            ((hret₁ (vecSnoc ms (y + 1))).2 (k + (p.1.length + t₀.length)) ω).2 t
              (by simpa [List.length_append, Nat.add_assoc] using ht),
            by simp [List.length_append, Nat.add_assoc]⟩
        · simp only [gChain, orPrecSnoc_succ, stepChain, argChain, Bind.bind, Part.mem_bind_iff,
            Functor.map, Part.mem_map_iff, vecInit_vecSnoc, last_vecSnoc] at hq
          obtain ⟨qPrev, hqPrev, qNext, hqNext, rfl⟩ := hq
          obtain ⟨p, t₀, hp, ht₀, rfl⟩ :=
            ih.2 qPrev hqPrev (fun z hz ↦ hpos_all z (Nat.lt_succ_of_lt hz))
          rw [Nat.unpair_pair] at hqNext
          obtain ⟨u, hu_pos, hu_mem⟩ := hpos_all y (Nat.lt_succ_self y)
          simp only [gTest, Functor.map, Part.mem_map_iff] at hu_mem
          obtain ⟨q', hq', rfl⟩ := hu_mem
          rw [Part.mem_unique hq' hqPrev, Nat.unpair_pair] at hu_pos
          obtain ⟨tNext, htNext, rfl⟩ := ((hret₁ (vecSnoc ms (y + 1))).mem_iff
            (k + (p.1.length + t₀.1.length)) ω qNext).mp hqNext
          rw [Nat.unpair_pair]
          exact ⟨⟨p.1 ++ t₀.1, p, ⟨t₀.1, t₀.2, hu_pos⟩, rfl⟩, tNext,
            (extCylinder_append k p.1 t₀.1).symm ▸ ⟨hp, ht₀⟩,
            by simpa [List.length_append, Nat.add_assoc] using htNext,
            by simp [List.length_append, Nat.add_assoc]⟩
    have hPrefixPos : ∀ (ms : List.Vector ℕ n₀) (k : ℕ) (ω : CantorSpace) (y : ℕ)
        (p : XPref ms y), ω ∈ extCylinder k p.1 →
        ∀ z < y, ∃ u > 0, u ∈ gTest (vecSnoc (vecSnoc ms k) z) ω := by
      intro ms k ω y; induction y with
      | zero => intro _ _ _ hz; omega
      | succ y ih =>
        rintro ⟨_, p, ⟨t₀, ht₀, hpos₀⟩, rfl⟩ hp z hz; rw [extCylinder_append] at hp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | heq
        · exact ih p hp.1 z hlt
        · subst heq; refine ⟨h₁ (vecSnoc ms z) ⟨t₀, ht₀⟩, hpos₀, ?_⟩
          simp only [gTest, Functor.map, Part.mem_map_iff]
          exact ⟨_, (hChainSpec ms k ω z).1 p hp.1 ⟨t₀, ht₀⟩ hp.2, by simp⟩
    have hMemGMin : ∀ (ms : List.Vector ℕ n₀) (k : ℕ) (ω : CantorSpace) (y : ℕ)
        {u : List Bool}, u ∈ XStop ms y → ω ∈ extCylinder k u →
        Nat.pair y u.length ∈ gMin (vecSnoc ms k) ω := by
      rintro ms k ω y _ ⟨p, ⟨t, ht, hz⟩, rfl⟩ hu_ext; rw [extCylinder_append] at hu_ext
      have hmemChain := (hChainSpec ms k ω y).1 p hu_ext.1 ⟨t, ht⟩ hu_ext.2
      have hmin_y : y ∈ orMin gTest (vecSnoc ms k) ω :=
        mem_orMin_iff.mpr ⟨by simp only [gTest, Functor.map, Part.mem_map_iff]; exact
          ⟨_, hmemChain, by simp [hz]⟩, hPrefixPos ms k ω y p hu_ext.1⟩
      simp only [gMin, Bind.bind, Part.mem_bind_iff, Functor.map, Part.mem_map_iff,
        List.length_append]
      exact ⟨y, hmin_y, _, hmemChain, by simp⟩
    refine ⟨gMin, hgMin, XMin, hMin, fun ms ↦ ⟨hpfMin ms, fun k ω ↦ ⟨⟨fun hdom ↦ ?_, ?_⟩, ?_⟩⟩,
      fun ms y ↦ ?_⟩
    · obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp hdom
      simp only [gMin, Bind.bind, Part.mem_bind_iff, Functor.map, Part.mem_map_iff,
        mem_orMin_iff] at hq
      obtain ⟨y, ⟨h0, hlt⟩, qChain, hqChain, _⟩ := hq
      simp only [gTest, Functor.map, Part.mem_map_iff] at h0; obtain ⟨q₀, hq₀, hq₀_fst⟩ := h0
      obtain ⟨p, t, hp, ht, hpair⟩ := (hChainSpec ms k ω y).2 qChain hqChain hlt
      have hz : h₁ (vecSnoc ms y) t = 0 := by
        rw [Part.mem_unique hq₀ hqChain, hpair, Nat.unpair_pair] at hq₀_fst; exact hq₀_fst
      exact ⟨⟨p.1 ++ t.1, Set.mem_iUnion.mpr ⟨y, p, ⟨t.1, t.2, hz⟩, rfl⟩⟩,
        (extCylinder_append k p.1 t.1).symm ▸ ⟨hp, ht⟩⟩
    · rintro ⟨⟨u, hu⟩, hu_ext⟩; obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hu
      exact Part.dom_iff_mem.mpr ⟨_, hMemGMin ms k ω y hy hu_ext⟩
    · rintro ⟨u, hu⟩ hu_ext; obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hu
      rw [hhMin_eq ms ⟨u, hu⟩ y hy]; exact hMemGMin ms k ω y hy hu_ext
    · have hConcatProd : ∀ {A B : Set (List Bool)}
          (hA : InformationTheory.IsPrefixFree A) (hB : InformationTheory.IsPrefixFree B),
          (∑' u : depConcatTree A (fun _ ↦ B), (2 : ℝ≥0∞)⁻¹ ^ u.1.length) =
            (∑' p : A, (2 : ℝ≥0∞)⁻¹ ^ p.1.length) * ∑' s : B, (2 : ℝ≥0∞)⁻¹ ^ s.1.length := by
        intro A B hA hB
        rw [← (depConcatEquiv hA (fun _ ↦ hB)).tsum_eq
          (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.1.length), tsum_sigma', ← ENNReal.tsum_mul_right]
        refine tsum_congr fun p ↦ ?_; rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun s ↦ ?_
        change (2 : ℝ≥0∞)⁻¹ ^ (p.1 ++ s.1).length = _; rw [List.length_append, pow_add]
      have hPosWeight : ∀ z : ℕ, (∑' t : XPos ms z, (2 : ℝ≥0∞)⁻¹ ^ t.1.length) =
          ∑' m : ℕ, (f₁ (vecSnoc ms z)).ennreal (m + 1) := by
        intro z; dsimp only [XPos]
        refine (tsum_subTree_eq (fun t : X₁ (vecSnoc ms z) ↦ 0 < h₁ (vecSnoc ms z) t)).trans ?_
        simp_rw [ennreal_eq_treeWeightENNReal (hret₁ (vecSnoc ms z)).1 (hw₁ (vecSnoc ms z))]
        simp only [treeWeightENNReal]; rw [tsum_comm]; refine tsum_congr fun t ↦ ?_
        rcases eq_or_ne (h₁ (vecSnoc ms z) t) 0 with h0 | hne0
        · simp only [h0, lt_self_iff_false, ↓reduceIte]; symm; convert tsum_zero with m; simp
        · have hpos : 0 < h₁ (vecSnoc ms z) t := Nat.pos_of_ne_zero hne0
          simp only [hpos, ↓reduceIte]
          rw [tsum_eq_single (h₁ (vecSnoc ms z) t - 1)
            (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by omega))]
          simp [Nat.sub_add_cancel hpos]
      have hZeroWeight : ∀ z, (∑' t : XZero ms z, (2 : ℝ≥0∞)⁻¹ ^ t.1.length) =
          (f₁ (vecSnoc ms z)).ennreal 0 := fun z ↦ (tsum_subTree_eq _).trans
        (ennreal_eq_treeWeightENNReal (hret₁ (vecSnoc ms z)).1 (hw₁ (vecSnoc ms z)) 0).symm
      have hPrefWeight : ∀ r : ℕ, (∑' p : XPref ms r, (2 : ℝ≥0∞)⁻¹ ^ p.1.length) =
          ∏ z ∈ Finset.range r, ∑' m : ℕ, (f₁ (vecSnoc ms z)).ennreal (m + 1) := fun r ↦ by
        induction r with
        | zero =>
          rw [tsum_eq_single ⟨[], rfl⟩ (fun ⟨_, ht⟩ hne ↦ False.elim (hne (Subtype.ext ht)))]; simp
        | succ r ih =>
          rw [hConcatProd (hpfPref ms r) (hpfPos ms r), ih, hPosWeight r, Finset.prod_range_succ]
      have hSetEq : {s | ∃ ht : s ∈ XMin ms, hMin ms ⟨s, ht⟩ = y} = XStop ms y := by
        ext s; exact ⟨fun ⟨ht, hy⟩ ↦ hy ▸ Classical.choose_spec (Set.mem_iUnion.mp ht),
          fun hs ↦ ⟨Set.mem_iUnion.mpr ⟨y, hs⟩, hhMin_eq ms ⟨s, Set.mem_iUnion.mpr ⟨y, hs⟩⟩ y hs⟩⟩
      have hStopWeight : treeWeightENNReal (XMin ms) (hMin ms) y = (f₁ (vecSnoc ms y)).ennreal 0 *
          ∏ z ∈ Finset.range y, ∑' m : ℕ, (f₁ (vecSnoc ms z)).ennreal (m + 1) := by
        rw [treeWeightENNReal, ← tsum_subTree_eq (fun u : XMin ms ↦ hMin ms u = y), hSetEq,
          hConcatProd (hpfPref ms y) (hpfZero ms y), mul_comm, hZeroWeight y, hPrefWeight y]
      rw [← toReal_treeWeightENNReal (XMin ms) (hMin ms) y, hStopWeight,
        ENNReal.toReal_mul, PseudoDist.toReal_ennreal, ENNReal.toReal_prod, prMin_apply]
      congr 1; refine Finset.prod_congr rfl fun z _ ↦ ?_
      rw [ENNReal.tsum_toReal_eq (fun m ↦ PseudoDist.ennreal_ne_top _ _)]
      exact tsum_congr fun m ↦ (PseudoDist.toReal_ennreal _ _).symm

/-- **Proposition 2 ($\Rightarrow$)** (``, `Arit.tex`, lines 544–546, and `lemma.tex`,
lines 239–246): for every probabilistic recursive function `f` (`InPR f`), there is an oracle
recursive function `g` (`InOR g`) such that `f = toRandomFunction g`. -/
theorem exists_inOR_of_inPR {n : ℕ} {f : RandomFunction n} (hf : InPR f) :
    ∃ g : OraclePartFun n, InOR g ∧ f = toRandomFunction g := by
  obtain ⟨gTree, hgTree, X, h, hret, hw⟩ := exists_inOR_tree_of_inPR hf
  let g₀ : OraclePartFun n := fun ms ω ↦ (fun q ↦ q.unpair.1) <$> gTree (vecSnoc ms 0) ω
  have hg₀ : InOR g₀ :=
    (hgTree.comp_primrec_vec (primrec_vecSnoc Primrec.id (Primrec.const 0))).map_primrec
      (Primrec.fst.comp Primrec.unpair)
  refine ⟨g₀, hg₀, ?_⟩; ext ms y; rw [toRandomFunction_apply_of_inOR hg₀ ms y]
  let Xy : Set (List Bool) := {s | ∃ ht : s ∈ X ms, h ms ⟨s, ht⟩ = y}
  have hpfXy : InformationTheory.IsPrefixFree Xy := (hret ms).1.anti fun _ ⟨ht, _⟩ ↦ ht
  have haux : auxSet g₀ ms y = ⋃ s ∈ Xy, PiNat.wordCylinder s := by
    ext ω; simp only [mem_auxSet_iff, g₀, Functor.map, Part.mem_map_iff, Set.mem_iUnion]
    simp_rw [(hret ms).mem_iff 0 ω, extCylinder_zero]
    exact ⟨fun ⟨_, ⟨t, ht, hq⟩, hy⟩ ↦ by
        subst hq; rw [Nat.unpair_pair] at hy; exact ⟨t.1, ⟨t.2, hy⟩, ht⟩,
      fun ⟨s, ⟨ht, hty⟩, hcyl⟩ ↦ ⟨Nat.pair y s.length, ⟨⟨s, ht⟩, hcyl, by rw [hty]⟩, by simp⟩⟩
  rw [haux, MeasureTheory.measureReal_def,
    Computability.fairCoinMeasure_biUnion_of_isPrefixFree hpfXy,
    tsum_subTree_eq (fun t : X ms ↦ h ms t = y), ← treeWeightENNReal,
    toReal_treeWeightENNReal (X ms) (h ms) y, hw ms y]

end PrefixFreeTreesAndLemma3

section SingleOracleCompilationAndProp2

open TauCeti.Oracle.Single

/-- Cantor-space bit oracle mapping query `x : ℕ` to `1` if `ω x = true` and `0` otherwise. -/
def cantorOracle (ω : CantorSpace) : ℕ →. ℕ := fun x ↦ Part.some (if ω x then 1 else 0)
@[simp] lemma cantorOracle_apply (ω : CantorSpace) (x : ℕ) :
    cantorOracle ω x = Part.some (if ω x then 1 else 0) := by rfl
lemma mem_cantorOracle_iff {ω : CantorSpace} {x y : ℕ} :
    y ∈ cantorOracle ω x ↔ y = if ω x then 1 else 0 := Part.mem_some_iff

private lemma exists_code_of_primrec {φ : ℕ → ℕ} (hφ : Primrec φ) :
    ∃ c : Code, ∀ O n, c.eval O n = Part.some (φ n) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec hφ.to_comp.partrec
  exact ⟨c, fun O n ↦ by simpa using congr_fun (hc O) n⟩
private lemma eval_comp_of_eq_some {O : ℕ →. ℕ} (cf : Code) {cg : Code} {n a : ℕ}
    (h : cg.eval O n = Part.some a) : (cf.comp cg).eval O n = cf.eval O a := by
  rw [Code.eval_comp, h]; exact Part.bind_some a (cf.eval O)
private lemma mem_eval_comp {O : ℕ →. ℕ} {cf cg : Code} {n y : ℕ} :
    y ∈ (cf.comp cg).eval O n ↔ ∃ a ∈ cg.eval O n, y ∈ cf.eval O a := by
  rw [Code.eval_comp]; exact Part.mem_bind_iff
private def codeVec : ∀ {n : ℕ}, (Fin n → Code) → Code
  | 0, _ => Code.zero
  | _ + 1, cs => Code.pair (cs 0) (codeVec fun i ↦ cs i.succ)
private lemma mem_eval_codeVec :
    ∀ {n : ℕ} (cs : Fin n → Code) (O : ℕ →. ℕ) (a y : ℕ),
      y ∈ (codeVec cs).eval O a ↔
        ∃ vs : List.Vector ℕ n, (∀ i, vs.get i ∈ (cs i).eval O a) ∧ encodeNatVec vs = y
  | 0, _, O, a, y => by
    simp only [codeVec, Code.eval_zero, Part.mem_some_iff]
    exact ⟨fun hy ↦ ⟨List.Vector.nil, fun i ↦ i.elim0, hy.symm⟩,
      fun ⟨vs, _, hy⟩ ↦ by rw [← hy, vs.eq_nil, encodeNatVec_nil]⟩
  | n + 1, cs, O, a, y => by
    simp only [codeVec, Code.mem_eval_pair, mem_eval_codeVec (fun i : Fin n ↦ cs i.succ),
      Fin.forall_fin_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨v0, hv0, _, ⟨tl, htl, rfl⟩, rfl⟩
      exact ⟨v0 ::ᵥ tl, ⟨by simpa using hv0, fun i ↦ by simpa using htl i⟩, rfl⟩
    · rintro ⟨vs, ⟨h0, htl⟩, hy⟩
      refine ⟨vs.head, by simpa using h0, encodeNatVec vs.tail,
        ⟨vs.tail, fun i ↦ by simpa using htl i, rfl⟩, ?_⟩
      rw [← hy]; conv_rhs => rw [← List.Vector.cons_head_tail vs]
      rfl

/-- Every oracle recursive function `f` (`InOR f`) compiles to a `TauCeti.Oracle.Single.Code`
evaluating `f xs ω` under `cantorOracle ω` on `encodeNatVec xs`. -/
theorem exists_singleOracleCode_of_inOR {m : ℕ} {f : OraclePartFun m} (hf : InOR f) :
    ∃ c : Code, ∀ (xs : List.Vector ℕ m) (ω : CantorSpace),
      c.eval (cantorOracle ω) (encodeNatVec xs) = f xs ω := by
  induction hf with
  | zero _ => exact ⟨Code.zero, fun _ _ ↦ Code.eval_zero _⟩
  | succ =>
    refine ⟨Code.comp Code.succ Code.left, fun xs ω ↦ ?_⟩
    rw [eval_comp_of_eq_some _ (Code.eval_left _), Code.eval_succ, orSucc_apply]
    conv_lhs => rw [← List.Vector.cons_head_tail xs]
    simp
  | @proj k i =>
    obtain ⟨c, hc⟩ := exists_code_of_primrec ((primrec_vec_get i).comp (primrec_decodeNatVec k))
    exact ⟨c, fun xs ω ↦ by rw [hc, decodeNatVec_encodeNatVec]; rfl⟩
  | query =>
    refine ⟨Code.comp Code.oracle Code.left, fun xs ω ↦ ?_⟩
    rw [eval_comp_of_eq_some _ (Code.eval_left _), Code.eval_oracle, cantorOracle_apply,
      orQuery_apply]
    conv_lhs => rw [← List.Vector.cons_head_tail xs]
    simp
  | @comp n _ h gs _ _ ihh ihgs =>
    obtain ⟨ch, hch⟩ := ihh; choose cg hcg using ihgs
    refine ⟨Code.comp ch (codeVec cg), fun xs ω ↦ Part.ext fun y ↦ ?_⟩
    rw [mem_eval_comp, mem_orComp_iff]; simp_rw [mem_eval_codeVec]
    exact ⟨fun ⟨_, ⟨vs, hvs, rfl⟩, hy⟩ ↦
        ⟨vs, fun i ↦ by simpa [hcg i xs ω] using hvs i, (hch vs ω) ▸ hy⟩,
      fun ⟨vs, hvs, hy⟩ ↦ ⟨encodeNatVec vs,
        ⟨vs, fun i ↦ by simpa [hcg i xs ω] using hvs i, rfl⟩, (hch vs ω).symm ▸ hy⟩⟩
  | @prec n h g _ _ ihh ihg =>
    obtain ⟨ch, hch⟩ := ihh; obtain ⟨cg, hcg⟩ := ihg
    obtain ⟨cRearr, hcRearr⟩ := exists_code_of_primrec (Primrec₂.natPair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.snd.comp Primrec.unpair))) (Primrec.fst.comp Primrec.unpair)))
    obtain ⟨cSwap, hcSwap⟩ := exists_code_of_primrec
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair))
    let cRec := Code.prec ch (Code.comp cg cRearr)
    have hRec : ∀ (x : ℕ) (rest : List.Vector ℕ n) (ω : CantorSpace),
        cRec.eval (cantorOracle ω) (Nat.pair (encodeNatVec rest) x) =
          orPrec h g (x ::ᵥ rest) ω := fun x rest ω ↦ by
      induction x with
      | zero => simp [cRec, Code.eval_prec_zero, hch]
      | succ x ih =>
        rw [orPrec_succ]; dsimp only [cRec]; rw [Code.eval_prec_succ, ih]
        refine congr_arg (Part.bind _) (funext fun r ↦ ?_)
        rw [eval_comp_of_eq_some _ (hcRearr _ _), ← hcg (r ::ᵥ x ::ᵥ rest) ω]; simp
    refine ⟨Code.comp cRec cSwap, fun xs ω ↦ ?_⟩
    have hxs : encodeNatVec xs = Nat.pair xs.head (encodeNatVec xs.tail) := by
      conv_lhs => rw [← List.Vector.cons_head_tail xs]
      rfl
    rw [eval_comp_of_eq_some _ (hcSwap _ _), hxs]
    simpa [List.Vector.cons_head_tail] using hRec xs.head xs.tail ω
  | @min n g _ ihg =>
    obtain ⟨cg, hcg⟩ := ihg
    obtain ⟨cSnoc, hcSnoc⟩ := exists_code_of_primrec (primrec_encodeNatVec.comp (primrec_vecSnoc
      ((primrec_decodeNatVec n).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.snd.comp Primrec.unpair)))
    obtain ⟨cPairZero, hcPairZero⟩ := exists_code_of_primrec
      (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))
    refine ⟨Code.comp (Code.rfind' (Code.comp cg cSnoc)) cPairZero, fun xs ω ↦ ?_⟩
    rw [eval_comp_of_eq_some _ (hcPairZero _ _), id_eq, Code.eval_rfind']
    have hstep : (fun x ↦ (fun m ↦ decide (m = 0)) <$>
        (Code.comp cg cSnoc).eval (cantorOracle ω) (Nat.pair (encodeNatVec xs) (x + 0))) =
        fun x ↦ (fun v ↦ decide (v = 0)) <$> g (vecSnoc xs x) ω := by
      ext x b; rw [add_zero, eval_comp_of_eq_some _ (hcSnoc _ _)]; simp [hcg]
    rw [hstep, orMin_def]; exact Part.ext fun y ↦ by simp

private def listBitAnswers (t : List Bool) : List ℕ := t.map fun b ↦ if b then 1 else 0
private def haltAt (c : Code) (n : ℕ) (t : List Bool) : Option Code.Halt :=
  Code.evaln (fun z ↦ (listBitAnswers t)[z]?) t.length c n
private def isMinHalt (c : Code) (n : ℕ) (t : List Bool) : Bool :=
  (haltAt c n t).isSome && decide (∀ j < t.length, (haltAt c n (t.take j)).isSome = false)
private def outOfHalt (c : Code) (n : ℕ) (t : List Bool) : ℕ :=
  Option.casesOn (haltAt c n t) 0 Code.Halt.output
private lemma primrec_boolToNat : Primrec (fun b : Bool ↦ if b then (1 : ℕ) else 0) :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
private lemma primrec_haltAt (c : Code) : Primrec₂ (haltAt c) :=
  Code.primrec_evaln_list.comp (Primrec.pair
    ((Primrec.list_map Primrec.id (primrec_boolToNat.comp Primrec.snd).to₂).comp Primrec.snd)
    (Primrec.pair (Primrec.list_length.comp Primrec.snd)
      (Primrec.pair (Primrec.const c) Primrec.fst)))
private lemma primrec_isMinHalt (c : Code) : Primrec₂ (isMinHalt c) := by
  let R : ℕ → ℕ × List Bool → Prop := fun j p ↦ (haltAt c p.1 (p.2.take j)).isSome = false
  have hR : PrimrecRel R := Primrec.eq.comp
    (Primrec.option_isSome.comp ((primrec_haltAt c).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_take.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))) (Primrec.const false)
  have hAll : PrimrecPred (fun p : ℕ × List Bool ↦ ∀ j ∈ List.range p.2.length, R j (id p)) :=
    hR.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.id (α := ℕ × List Bool))
  have hSome : PrimrecPred (fun p : ℕ × List Bool ↦ (haltAt c p.1 p.2).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (primrec_haltAt c)) (Primrec.const true)
  exact (Primrec.ite (hSome.and hAll) (Primrec.const true) (Primrec.const false)).of_eq
    fun ⟨n, t⟩ ↦ by
      simp only [isMinHalt, id_eq, List.mem_range]
      by_cases hs : (haltAt c n t).isSome = true <;> simp [R, hs]
private lemma primrec_outOfHalt (c : Code) : Primrec₂ (outOfHalt c) :=
  Primrec.option_casesOn (primrec_haltAt c) (Primrec.const 0)
    (Code.Halt.primrec_output.comp Primrec.snd).to₂
private lemma haltAt_eq_evaln_of_mem_wordCylinder (c : Code) (n : ℕ) {t : List Bool}
    {ω : CantorSpace} (hω : ω ∈ PiNat.wordCylinder t) :
    haltAt c n t = Code.evaln (fun z ↦ some (if ω z then 1 else 0)) t.length c n := by
  have hmap : listBitAnswers t = (List.range t.length).map (fun z ↦ if ω z then 1 else 0) :=
    List.ext_getElem (by simp [listBitAnswers]) fun i hi₁ _ ↦ by
      simp only [listBitAnswers, List.getElem_map, List.getElem_range]
      rw [PiNat.mem_wordCylinder_iff.mp hω i (by simpa [listBitAnswers] using hi₁)]
  rw [haltAt, hmap, Code.evaln_range_map]
private lemma isPrefixFree_isMinHalt (c : Code) (n : ℕ) :
    InformationTheory.IsPrefixFree {t : List Bool | isMinHalt c n t = true} := by
  intro t₁ ht₁ t₂ ht₂ hpref
  simp only [Set.mem_ofPred, isMinHalt, Bool.and_eq_true, decide_eq_true_eq] at ht₁ ht₂
  by_contra hne
  have hlt : t₁.length < t₂.length := lt_of_le_of_ne hpref.length_le fun heq ↦ hne <| by
    obtain ⟨r, rfl⟩ := hpref; have hr : r = [] := by simpa using heq
    simp [hr]
  have htake : t₂.take t₁.length = t₁ := by obtain ⟨r, rfl⟩ := hpref; simp
  have hnone := ht₂.2 t₁.length hlt; rw [htake, ht₁.1] at hnone; cases hnone

private def treeActive (c : Code) {m : ℕ} (w : List.Vector ℕ (m + 1)) : Bool :=
  Option.casesOn (Encodable.decode₂ (List Bool) w.last) false
    (isMinHalt c (encodeNatVec (vecInit w)))
private def treeBitLen {m : ℕ} (w : List.Vector ℕ (m + 1)) : ℕ :=
  Option.casesOn (Encodable.decode₂ (List Bool) w.last) 0 List.length
private def treeOut (c : Code) {m : ℕ} (w : List.Vector ℕ (m + 1)) : ℕ :=
  Option.casesOn (Encodable.decode₂ (List Bool) w.last) 0 (outOfHalt c (encodeNatVec (vecInit w)))

/-- **Proposition 2 ($\Leftarrow$)** (``, `Arit.tex`, lines 547–549): for every oracle
recursive function `f` (`InOR f`), there is a probabilistic recursive function `g` (`InPR g`) such
that `g = toRandomFunction f`. -/
theorem exists_inPR_of_inOR {m : ℕ} {f : OraclePartFun m} (hf : InOR f) :
    ∃ g : RandomFunction m, InPR g ∧ g = toRandomFunction f := by
  obtain ⟨c, hc⟩ := exists_singleOracleCode_of_inOR hf
  have hDec : Primrec (fun w : List.Vector ℕ (m + 1) ↦ Encodable.decode₂ (List Bool) w.last) :=
    Primrec.decode₂.comp primrec_vecLast
  have hEncInit := primrec_encodeNatVec.comp (primrec_vecInit (k := m))
  have hActiveBool : Primrec (treeActive c (m := m)) := Primrec.option_casesOn hDec
    (Primrec.const false) ((primrec_isMinHalt c).comp (hEncInit.comp Primrec.fst) Primrec.snd).to₂
  have hActive : Nat.Primrec' (fun w : List.Vector ℕ (m + 1) ↦ if treeActive c w then 1 else 0) :=
    Nat.Primrec'.of_prim (primrec_boolToNat.comp hActiveBool)
  have hLen : Nat.Primrec' (treeBitLen (m := m)) := Nat.Primrec'.of_prim <|
    Primrec.option_casesOn hDec (Primrec.const 0) (Primrec.list_length.comp Primrec.snd).to₂
  have hOut : Nat.Primrec' (treeOut c (m := m)) := Nat.Primrec'.of_prim <|
    Primrec.option_casesOn hDec (Primrec.const 0)
      ((primrec_outOfHalt c).comp (hEncInit.comp Primrec.fst) Primrec.snd).to₂
  have hSum : ∀ xs : List.Vector ℕ m, (∑' z : ℕ,
      if treeActive c (vecSnoc xs z) then (2 : ℝ≥0∞)⁻¹ ^ treeBitLen (vecSnoc xs z) else 0) ≤ 1 := by
    intro xs; let n := encodeNatVec xs; let S : Set (List Bool) := {t | isMinHalt c n t = true}
    have hinj : Function.Injective (fun t : S ↦ Encodable.encode t.1) :=
      fun _ _ heq ↦ Subtype.ext (Encodable.encode_injective heq)
    have htsum : (∑' z : ℕ,
        if treeActive c (vecSnoc xs z) then (2 : ℝ≥0∞)⁻¹ ^ treeBitLen (vecSnoc xs z) else 0) =
        ∑' t : S, (2 : ℝ≥0∞)⁻¹ ^ t.1.length := by
      rw [← hinj.tsum_eq]
      · exact tsum_congr fun t ↦ by
          have ht : isMinHalt c n t.1 = true := t.2
          simp [treeActive, treeBitLen, vecInit_vecSnoc, last_vecSnoc,
            Encodable.decode₂_eq_some.mpr rfl, n, ht]
      · intro z hz
        simp only [Function.mem_support, ne_eq, treeActive, vecInit_vecSnoc, last_vecSnoc] at hz
        cases hdec : Encodable.decode₂ (List Bool) z with
        | none => simp [hdec] at hz
        | some t =>
          rw [hdec] at hz
          dsimp only at hz
          have ht : isMinHalt c n t = true := by
            by_contra hnot
            apply hz
            simp [n, hnot]
          exact ⟨⟨t, ht⟩, Encodable.decode₂_eq_some.mp hdec⟩
    rw [htsum]; exact tsum_tree_le_one (isPrefixFree_isMinHalt c n)
  obtain ⟨g, hg, hg_eq⟩ :=
    inPR_of_primrec_dyadic_tree (treeActive c) treeBitLen (treeOut c) hActive hLen hOut hSum
  refine ⟨g, hg, ?_⟩; ext xs y; rw [hg_eq xs y, toRandomFunction_apply_of_inOR hf xs y]
  let n := encodeNatVec xs; let Sy := {t | isMinHalt c n t = true ∧ outOfHalt c n t = y}
  have hpfSy : InformationTheory.IsPrefixFree Sy := (isPrefixFree_isMinHalt c n).anti fun _ h ↦ h.1
  have haux : auxSet f xs y = ⋃ t ∈ Sy, PiNat.wordCylinder t := by
    ext ω; let σ : ℕ → Option ℕ := fun z ↦ some (if ω z then 1 else 0)
    have hσ : ∀ z v, σ z = some v ↔ v ∈ cantorOracle ω z := fun z v ↦ by
      simp only [σ, Option.some.injEq, mem_cantorOracle_iff]; exact eq_comm
    rw [mem_auxSet_iff, ← hc xs ω, Code.mem_eval_iff_exists_evaln hσ]
    simp only [Set.mem_iUnion, Sy, Set.mem_ofPred]
    refine ⟨fun ⟨k, d, hd, hy⟩ ↦ ?_, fun ⟨t, ⟨hmin, hout⟩, hω⟩ ↦ ?_⟩
    · have hex : ∃ k, (Code.evaln σ k c n).isSome = true := ⟨k, by simp [n, hd]⟩
      let k₀ := Nat.find hex; let t := Computability.prefixWord ω k₀
      have ht_iff := (Computability.prefixWord_eq_iff (X := ω) (n := k₀) (σ := t)).mp rfl
      have hω : ω ∈ PiNat.wordCylinder t := PiNat.mem_wordCylinder_iff.mpr ht_iff.2
      obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
      have hhalt : haltAt c n t = some d₀ := by
        rw [haltAt_eq_evaln_of_mem_wordCylinder c n hω, ht_iff.1]; exact hd₀
      have hmin : isMinHalt c n t = true := by
        simp only [isMinHalt, hhalt, Option.isSome_some, Bool.true_and, decide_eq_true_eq]
        intro j hj; have hlen_j : (t.take j).length = j := List.length_take_of_le hj.le
        have hlt_k₀ : j < k₀ := ht_iff.1 ▸ hj
        have hω_j : ω ∈ PiNat.wordCylinder (t.take j) :=
          PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
            have hi_t : i < t.length := by omega
            rw [List.getElem_take]; exact ht_iff.2 i hi_t
        rw [haltAt_eq_evaln_of_mem_wordCylinder c n hω_j, hlen_j]
        have hnot := Nat.find_min hex hlt_k₀; cases hval : Code.evaln σ j c n <;> simp_all
      exact ⟨t, ⟨hmin, by simp [outOfHalt, hhalt, Code.evaln_unique hd₀ hd, hy]⟩, hω⟩
    · simp only [isMinHalt, Bool.and_eq_true] at hmin
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hmin.1
      exact ⟨t.length, d, by rwa [← haltAt_eq_evaln_of_mem_wordCylinder c n hω],
        by simpa [outOfHalt, hd] using hout⟩
  have hinj : Function.Injective (fun t : Sy ↦ Encodable.encode t.1) :=
    fun _ _ heq ↦ Subtype.ext (Encodable.encode_injective heq)
  rw [haux, MeasureTheory.measureReal_def,
    Computability.fairCoinMeasure_biUnion_of_isPrefixFree hpfSy,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.pow_ne_top (by simp)), ← hinj.tsum_eq]
  · exact tsum_congr fun t ↦ by
      have ht1 : isMinHalt c n t.1 = true := t.2.1
      have ht2 : outOfHalt c n t.1 = y := t.2.2
      simp [treeActive, treeBitLen, treeOut, vecInit_vecSnoc, last_vecSnoc,
        Encodable.decode₂_eq_some.mpr rfl, n, ht1, ht2]
  · intro z hz; simp only [Function.mem_support, ne_eq, treeActive, treeOut,
      vecInit_vecSnoc, last_vecSnoc] at hz
    cases hdec : Encodable.decode₂ (List Bool) z with
    | none => simp [hdec] at hz
    | some t =>
      rw [hdec] at hz
      dsimp only at hz
      have ht : isMinHalt c n t = true ∧ outOfHalt c n t = y := by
        by_contra hnot
        apply hz
        simp [n, hnot]
      exact ⟨⟨t, ht⟩, Encodable.decode₂_eq_some.mp hdec⟩

/-- **Proposition 2** (``, `Arit.tex`, lines 544–549): a random function `f` belongs to
$\mathcal{PR}$ (`InPR f`) if and only if `f = toRandomFunction g` for some oracle recursive function
`g` (`InOR g`). -/
theorem inPR_iff_exists_inOR_eq_toRandomFunction {m : ℕ} (f : RandomFunction m) :
    InPR f ↔ ∃ g : OraclePartFun m, InOR g ∧ f = toRandomFunction g :=
  ⟨exists_inOR_of_inPR, fun ⟨g, hg, hfg⟩ ↦ by
    obtain ⟨f', hf', heq⟩ := exists_inPR_of_inOR hg; exact (heq.trans hfg.symm) ▸ hf'⟩

end SingleOracleCompilationAndProp2

end Papers.arxiv_2104_12124
