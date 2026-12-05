module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Leustean, Bogdan Macovei, "DELP:
   Dynamic Epistemic Logic for Security Protocols", arXiv:2109.05599,
   https://arxiv.org/abs/2109.05599. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05599.ProtocolCalculus

import Mathlib.Data.Set.Insert

/-!
# BAN Logic Translation and Rule Verification (Section 4.3)

This module formalizes Section 4.3 (`main.tex:708-759`) of `arXiv:2109.05599`: the translation
of BAN logic formulas into DELP and the Lean verification of the Message Meaning rule for shared
keys (**Lemma 2**, `main.tex:722-740`, `MMSK_is_correct`) and the Jurisdiction rule (**Lemma 3**,
`main.tex:743-758`, `JR_is_correct`), together with non-vacuity consistency witnesses.

## Main definitions

- `Papers.arxiv_2109_05599.banBelieves`: BAN belief `i |≡ m` translated as `K_i @m`.
- `Papers.arxiv_2109_05599.banSees`: BAN seeing `i ◁ m` translated as `[recv_i]@m`.
- `Papers.arxiv_2109_05599.banOnceSaid`: BAN once-said `i |~ m` translated as `[send_i]@m`.
- `Papers.arxiv_2109_05599.banControls`: BAN jurisdiction `i ⇒ m` translated as `K_i @m → @m`.
- `Papers.arxiv_2109_05599.banShareKey`: BAN shared key `i ↔^k j` translated as `@key_k(i, j)`.
- `Papers.arxiv_2109_05599.banNonce`: BAN nonce `#(m)` translated as `@nonce(m)`.

## Main results

- `Papers.arxiv_2109_05599.mmsk_is_correct`: **Lemma 2** (`main.tex:722-740`), soundness of
  the Message Meaning rule for shared keys in `ProtoProof`.
- `Papers.arxiv_2109_05599.jr_is_correct`: **Lemma 3** (`main.tex:743-758`), soundness of the
  Jurisdiction rule in `ProtoProof`.
- `Papers.arxiv_2109_05599.mmsk_consistent_witness` and `jr_consistent_witness`: concrete
  consistent contexts witnessing joint satisfiability of the hypotheses of Lemmas 2 and 3.
-/

public section

namespace Papers.arxiv_2109_05599

/-- BAN translation item 1 (`main.tex:712`): `i |≡ m` ("agent `i` believes `m`") as `K_i @m`. -/
abbrev banBelieves {σ : ℕ} (i m : ProtoMessage σ) : ProtoForm σ :=
  .know i (.mesg m)

/-- BAN translation item 2 (`main.tex:713`): `i ◁ m` ("agent `i` sees `m`") as `[recv_i]@m`. -/
abbrev banSees {σ : ℕ} (i m : ProtoMessage σ) : ProtoForm σ :=
  .prog (.recv i) (.mesg m)

/-- BAN translation item 3 (`main.tex:714`): `i |~ m` ("agent `i` once said `m`") as
`[send_i]@m`. -/
abbrev banOnceSaid {σ : ℕ} (i m : ProtoMessage σ) : ProtoForm σ :=
  .prog (.send i) (.mesg m)

/-- BAN translation item 4 (`main.tex:715`): `i ⇒ m` ("agent `i` controls `m`") as
`K_i @m → @m`. -/
abbrev banControls {σ : ℕ} (i m : ProtoMessage σ) : ProtoForm σ :=
  .impl (.know i (.mesg m)) (.mesg m)

/-- BAN translation item 5 (`main.tex:716`): `i ↔^k j` ("`i` and `j` share key `k`") as
`@key_k(i, j)`. -/
abbrev banShareKey {σ : ℕ} (i k j : ProtoMessage σ) : ProtoForm σ :=
  .mesg (k.keys i j)

/-- BAN translation item 6 (`main.tex:717`): `#(m)` ("`m` is a nonce") as `@nonce(m)`. -/
abbrev banNonce {σ : ℕ} (m : ProtoMessage σ) : ProtoForm σ :=
  .mesg (.nonc m)

/-- **Lemma 2 (`main.tex:722-740`, `MMSK_is_correct`)**: The Message Meaning rule for shared keys
is a derivable rule in the DELP proof system (`ProtoProof`). -/
theorem mmsk_is_correct (σ : ℕ) {m k i j : ProtoMessage σ} {Γ : ProtoCtx σ}
    (h : ProtoProof σ Γ
      (.and (.know i (.mesg (k.keys i j))) (.prog (.recv i) (.mesg (m.encr k))))) :
    ProtoProof σ Γ (.know i (.prog (.send j) (.mesg m))) :=
  .kgen (.mp .honestyright (.mp .ktruth (.mp .kand
    (.andIntro (.andLeft h) (.mp .knowreceive (.andRight h))))))

/-- BAN-translated form of **Lemma 2** (`mmsk_is_correct`), written in terms of `banShareKey`,
`banSees`, and `banOnceSaid`. -/
theorem mmsk_ban_translation (σ : ℕ) {m k i j : ProtoMessage σ} {Γ : ProtoCtx σ}
    (h : ProtoProof σ Γ (.and (.know i (banShareKey i k j)) (banSees i (m.encr k)))) :
    ProtoProof σ Γ (.know i (banOnceSaid j m)) :=
  mmsk_is_correct σ h

/-- **Lemma 3 (`main.tex:743-758`, `JR_is_correct`)**: The Jurisdiction rule is a derivable rule
in the DELP proof system (`ProtoProof`). -/
theorem jr_is_correct (σ : ℕ) {m i j : ProtoMessage σ} {Γ : ProtoCtx σ}
    (h : ProtoProof σ Γ
      (.and (.know i (.impl (.know j (.mesg m)) (.mesg m))) (.know i (.know j (.mesg m))))) :
    ProtoProof σ Γ (.know i (.mesg m)) :=
  .mp (.mp .kdist (.andLeft h)) (.andRight h)

/-- BAN-translated form of **Lemma 3** (`jr_is_correct`), written in terms of `banControls` and
`banBelieves`. -/
theorem jr_ban_translation (σ : ℕ) {m i j : ProtoMessage σ} {Γ : ProtoCtx σ}
    (h : ProtoProof σ Γ (.and (.know i (banControls j m)) (.know i (banBelieves j m)))) :
    ProtoProof σ Γ (banBelieves i m) :=
  jr_is_correct σ h

/-- Non-vacuity witness for **Lemma 2**: there exists a concrete consistent context on `σ = 4`
with distinct agents, key, and message in which the Message Meaning premise holds, the conclusion
is derivable, and falsum `botm` is not derivable. -/
theorem mmsk_consistent_witness :
    ProtoProof 4
      {.and (.know (.null 0) (.mesg ((ProtoMessage.null 2).keys (.null 0) (.null 1))))
        (.prog (.recv (.null 0)) (.mesg ((ProtoMessage.null 3).encr (.null 2))))}
      (.know (.null 0) (.prog (.send (.null 1)) (.mesg (.null 3)))) ∧
    ¬ ProtoProof 4
      {.and (.know (.null 0) (.mesg ((ProtoMessage.null 2).keys (.null 0) (.null 1))))
        (.prog (.recv (.null 0)) (.mesg ((ProtoMessage.null 3).encr (.null 2))))}
      .botm := by
  let prem : ProtoForm 4 :=
    .and (.know (.null 0) (.mesg ((ProtoMessage.null 2).keys (.null 0) (.null 1))))
      (.prog (.recv (.null 0)) (.mesg ((ProtoMessage.null 3).encr (.null 2))))
  refine ⟨mmsk_is_correct 4 (.ax (Set.mem_singleton prem)), ?_⟩
  intro hbot
  let E : ProtoEval 4 :=
    { atomVal := fun _ ↦ False
      msgVal := Set.univ
      honesty_closed := fun _ _ _ _ _ _ ↦ trivial }
  have hΓ : ∀ ψ ∈ ({prem} : ProtoCtx 4), E.eval ψ := by
    intro ψ hψ
    rw [Set.mem_singleton_iff.mp hψ]
    simp only [prem, ProtoEval.eval_and, ProtoEval.eval_know, ProtoEval.eval_prog,
      ProtoEval.eval_mesg]
    exact ⟨trivial, trivial⟩
  exact (ProtoEval.eval_botm E).mp (protoProof_sound_eval E hΓ hbot)

/-- Non-vacuity witness for **Lemma 3**: there exists a concrete consistent context on `σ = 3`
with distinct agents and message in which the Jurisdiction premise holds, the conclusion is
derivable, and falsum `botm` is not derivable. -/
theorem jr_consistent_witness :
    ProtoProof 3
      {.and (.know (.null 0) (.impl (.know (.null 1) (.mesg (.null 2))) (.mesg (.null 2))))
        (.know (.null 0) (.know (.null 1) (.mesg (.null 2))))}
      (.know (.null 0) (.mesg (.null 2))) ∧
    ¬ ProtoProof 3
      {.and (.know (.null 0) (.impl (.know (.null 1) (.mesg (.null 2))) (.mesg (.null 2))))
        (.know (.null 0) (.know (.null 1) (.mesg (.null 2))))}
      .botm := by
  let prem : ProtoForm 3 :=
    .and (.know (.null 0) (.impl (.know (.null 1) (.mesg (.null 2))) (.mesg (.null 2))))
      (.know (.null 0) (.know (.null 1) (.mesg (.null 2))))
  refine ⟨jr_is_correct 3 (.ax (Set.mem_singleton prem)), ?_⟩
  intro hbot
  let E : ProtoEval 3 :=
    { atomVal := fun _ ↦ False
      msgVal := Set.univ
      honesty_closed := fun _ _ _ _ _ _ ↦ trivial }
  have hΓ : ∀ ψ ∈ ({prem} : ProtoCtx 3), E.eval ψ := by
    intro ψ hψ
    rw [Set.mem_singleton_iff.mp hψ]
    simp only [prem, ProtoEval.eval_and, ProtoEval.eval_impl, ProtoEval.eval_know,
      ProtoEval.eval_mesg]
    exact ⟨fun _ ↦ trivial, trivial⟩
  exact (ProtoEval.eval_botm E).mp (protoProof_sound_eval E hΓ hbot)

end Papers.arxiv_2109_05599
