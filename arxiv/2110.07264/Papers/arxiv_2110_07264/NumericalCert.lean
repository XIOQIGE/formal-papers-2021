module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.CertDefs
public import Papers.arxiv_2110_07264.MergeVerify
public import Papers.arxiv_2110_07264.CertVerify00
public import Papers.arxiv_2110_07264.CertVerify01
public import Papers.arxiv_2110_07264.CertVerify02
public import Papers.arxiv_2110_07264.CertVerify03
public import Papers.arxiv_2110_07264.CertVerify04
public import Papers.arxiv_2110_07264.CertVerify05
public import Papers.arxiv_2110_07264.CertVerify06
public import Papers.arxiv_2110_07264.CertVerify07
public import Papers.arxiv_2110_07264.CertVerify08
public import Papers.arxiv_2110_07264.CertVerify09
public import Papers.arxiv_2110_07264.CertVerify10
public import Papers.arxiv_2110_07264.CertVerify11

/-!
# Sub-invariance certificate verification for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Total incoming weight at target state `u` from the merged certificate tree. -/
def incomingWeight9Val (u : Nat) : Nat :=
  NatTree.get 14 u mergedIncomingVal

/-- Check sub-invariance $\sum_{s \to u} B_{u,s} V_s \le V_u$ on `[lo, lo + len)`
for $u \ne \ostar$. -/
def subinvariantSliceOk (lo len : Nat) : Bool :=
  let W_SCALE : Nat := 268435456
  allRangeAux 16 lo len fun u ↦
    if u == 3280 then true
    else decide (incomingWeight9Val u ≤ W_SCALE * vCertFn u)

theorem incomingWeight9Val_def (u : Nat) :
    incomingWeight9Val u = NatTree.get 14 u mergedIncomingVal := rfl

theorem subinvariantSliceOk_def (lo len : Nat) :
    subinvariantSliceOk lo len =
      allRangeAux 16 lo len fun u ↦
        if u == 3280 then true
        else decide (incomingWeight9Val u ≤ 268435456 * vCertFn u) := rfl

theorem subinvariant0_decide : subinvariantSliceOk 0 2461 = true := by decide
theorem subinvariant1_decide : subinvariantSliceOk 2461 2461 = true := by decide
theorem subinvariant2_decide : subinvariantSliceOk 4922 2461 = true := by decide
theorem subinvariant3_decide : subinvariantSliceOk 7383 2458 = true := by decide

end Papers.arxiv_2110_07264
