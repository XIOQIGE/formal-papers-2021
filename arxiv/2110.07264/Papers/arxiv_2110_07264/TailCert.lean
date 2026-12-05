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

/-!
# Tail-series rational certificate bounds and logarithmic-depth binary trees

This module provides $O(\log N)$-depth binary tree data structures and kernel-verified rational
upper bounds for the 191 initial terms $9 \le k \le 199$ of the second factor in Theorem 6.2
at $m = 9$ and $\delta = 1483 / 2000$.
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Binary exponentiation `a ^ b` with logarithmic kernel reduction depth. -/
def natPowAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, a, b =>
    if b == 0 then 1
    else
      let half := natPowAux fuel a (b / 2)
      if b % 2 == 0 then half * half else a * half * half

/-- Binary exponentiation `a ^ b` for exponents `b < 2^20`. -/
def natPow (a b : Nat) : Nat :=
  natPowAux 20 a b

/-- Divide-and-conquer universal check over `[lo, lo + len)` with depth `≤ fuel`. -/
def allRangeAux : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, len, p =>
    if len == 0 then true else p lo
  | fuel + 1, lo, len, p =>
    if len == 0 then true
    else if len == 1 then p lo
    else
      let mid := len / 2
      allRangeAux fuel lo mid p && allRangeAux fuel (lo + mid) (len - mid) p

/-- Divide-and-conquer universal check over `0 ≤ i < n` for `n ≤ 2^16`. -/
def allRange (n : Nat) (p : Nat → Bool) : Bool :=
  allRangeAux 16 0 n p

/-- Divide-and-conquer sum over `[lo, lo + len)` with depth `≤ fuel`. -/
def sumRangeAux : Nat → Nat → Nat → (Nat → Nat) → Nat
  | 0, lo, len, f =>
    if len == 0 then 0 else f lo
  | fuel + 1, lo, len, f =>
    if len == 0 then 0
    else if len == 1 then f lo
    else
      let mid := len / 2
      sumRangeAux fuel lo mid f + sumRangeAux fuel (lo + mid) (len - mid) f

/-- Divide-and-conquer sum over `0 ≤ i < n` for `n ≤ 2^16`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  sumRangeAux 16 0 n f

/-- Sparse binary tree of `Nat` values for $O(\log N)$ kernel accumulator updates. -/
inductive NatTree where
  | empty : NatTree
  | leaf : Nat → NatTree
  | node : NatTree → NatTree → NatTree
  deriving DecidableEq

/-- All-zero sparse binary tree. -/
def NatTree.zeros (_d : Nat) : NatTree :=
  NatTree.empty

/-- Add `delta` to leaf `idx` (addressed by its `d`-bit binary expansion) in `d` steps. -/
def NatTree.addAt : Nat → Nat → Nat → NatTree → NatTree
  | 0, _, delta, NatTree.empty => NatTree.leaf delta
  | 0, _, delta, NatTree.leaf v => NatTree.leaf (v + delta)
  | 0, _, _, NatTree.node l r => NatTree.node l r
  | d + 1, idx, delta, NatTree.empty =>
    if idx % 2 == 0 then
      NatTree.node (NatTree.addAt d (idx / 2) delta NatTree.empty) NatTree.empty
    else
      NatTree.node NatTree.empty (NatTree.addAt d (idx / 2) delta NatTree.empty)
  | _d + 1, _idx, delta, NatTree.leaf v => NatTree.leaf (v + delta)
  | d + 1, idx, delta, NatTree.node l r =>
    if idx % 2 == 0 then
      NatTree.node (NatTree.addAt d (idx / 2) delta l) r
    else
      NatTree.node l (NatTree.addAt d (idx / 2) delta r)

/-- Read leaf `idx` from a depth-`d` binary tree in `d` steps. -/
def NatTree.get : Nat → Nat → NatTree → Nat
  | _, _, NatTree.empty => 0
  | 0, _, NatTree.leaf v => v
  | 0, _, NatTree.node _ _ => 0
  | _d + 1, _idx, NatTree.leaf v => v
  | d + 1, idx, NatTree.node l r =>
    if idx % 2 == 0 then NatTree.get d (idx / 2) l else NatTree.get d (idx / 2) r

/-- Pointwise sum of two depth-`d` binary trees in `d` parallel levels. -/
def NatTree.merge : Nat → NatTree → NatTree → NatTree
  | _, NatTree.empty, t2 => t2
  | _, t1, NatTree.empty => t1
  | 0, NatTree.leaf a, NatTree.leaf b => NatTree.leaf (a + b)
  | 0, t1, _ => t1
  | d + 1, NatTree.node l1 r1, NatTree.node l2 r2 =>
    NatTree.node (NatTree.merge d l1 l2) (NatTree.merge d r1 r2)
  | _d + 1, t1, _ => t1

/-- Certificate definition `tailBaseTree`. -/
def tailBaseTree : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 220968187) (.leaf 196492345))
  (.node (.leaf 198022711) (.leaf 0))) (.node (.node (.leaf 200573490) (.leaf 196161470)) (.node
  (.leaf 197024634) (.leaf 0)))) (.node (.node (.node (.leaf 204283779) (.leaf 196309622)) (.node
  (.leaf 197434096) (.leaf 0))) (.node (.node (.leaf 198940973) (.leaf 196038925)) (.node (.leaf
  196723337) (.leaf 0))))) (.node (.node (.node (.node (.leaf 208735568) (.leaf 196395948)) (.node
  (.leaf 197699386) (.leaf 0))) (.node (.node (.leaf 199624346) (.leaf 196097431)) (.node (.leaf
  196863333) (.leaf 0)))) (.node (.node (.node (.leaf 201980854) (.leaf 196231869)) (.node (.leaf
  197212504) (.leaf 0))) (.node (.node (.leaf 198425454) (.leaf 195985267)) (.node (.leaf
  196600686) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 212992481) (.leaf
  196442780)) (.node (.leaf 197852665) (.leaf 0))) (.node (.node (.leaf 200056866) (.leaf
  196128711)) (.node (.leaf 196941028) (.leaf 0)))) (.node (.node (.node (.leaf 202974283) (.leaf
  196269756)) (.node (.leaf 197318542) (.leaf 0))) (.node (.node (.leaf 198666350) (.leaf
  196011529)) (.node (.leaf 196660051) (.leaf 0))))) (.node (.node (.node (.node (.leaf 206088675)
  (.leaf 196351627)) (.node (.leaf 197560509) (.leaf 0))) (.node (.node (.leaf 199256940) (.leaf
  196067532)) (.node (.leaf 196790945) (.leaf 0)))) (.node (.node (.node (.leaf 201201390) (.leaf
  196195817)) (.node (.leaf 197114854) (.leaf 0))) (.node (.node (.leaf 198212432) (.leaf
  195960071)) (.node (.leaf 196544888) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 216265687) (.leaf 196467207)) (.node (.leaf 197935425) (.leaf 0))) (.node (.node (.leaf
  200303203) (.leaf 196144899)) (.node (.leaf 196982051) (.leaf 0)))) (.node (.node (.node (.leaf
  203580791) (.leaf 196289432)) (.node (.leaf 197375051) (.leaf 0))) (.node (.node (.leaf
  198799018) (.leaf 196025081)) (.node (.leaf 196691180) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 207273902) (.leaf 196373486)) (.node (.leaf 197628277) (.leaf 0))) (.node (.node (.leaf
  199433459) (.leaf 196082314)) (.node (.leaf 196826510) (.leaf 0)))) (.node (.node (.node (.leaf
  201568943) (.leaf 196213622)) (.node (.leaf 197162694) (.leaf 0))) (.node (.node (.leaf
  198315770) (.leaf 195972540)) (.node (.leaf 196572362) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 210583111) (.leaf 196419037)) (.node (.leaf 197774089) (.leaf 0))) (.node
  (.node (.leaf 199831431) (.leaf 196112892)) (.node (.leaf 196901481) (.leaf 0)))) (.node (.node
  (.node (.leaf 202445671) (.leaf 196250574)) (.node (.leaf 197264408) (.leaf 0))) (.node (.node
  (.leaf 198542087) (.leaf 195998261)) (.node (.leaf 196629902) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 205108253) (.leaf 196330347)) (.node (.leaf 197495852) (.leaf 0))) (.node (.node
  (.leaf 199093226) (.leaf 196053072)) (.node (.leaf 196756573) (.leaf 0)))) (.node (.node (.node
  (.leaf 200871399) (.leaf 196178438)) (.node (.leaf 197068869) (.leaf 0))) (.node (.node (.leaf
  198114905) (.leaf 195947853)) (.node (.leaf 196518228) (.leaf 0)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 218385566) (.leaf 196479685)) (.node (.leaf 197978479) (.leaf
  0))) (.node (.node (.leaf 200435140) (.leaf 196153136)) (.node (.leaf 197003142) (.leaf 0))))
  (.node (.node (.node (.leaf 203918842) (.leaf 196299462)) (.node (.leaf 197404246) (.leaf 0)))
  (.node (.node (.leaf 198868775) (.leaf 196031966)) (.node (.leaf 196707127) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 207964470) (.leaf 196384640)) (.node (.leaf 197663398) (.leaf 0)))
  (.node (.node (.leaf 199526999) (.leaf 196089830)) (.node (.leaf 196844760) (.leaf 0)))) (.node
  (.node (.node (.leaf 201768866) (.leaf 196222689)) (.node (.leaf 197187345) (.leaf 0))) (.node
  (.node (.leaf 198369783) (.leaf 195978871)) (.node (.leaf 196586415) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 211702688) (.leaf 196430825)) (.node (.leaf 197812874) (.leaf
  0))) (.node (.node (.leaf 199941706) (.leaf 196120756)) (.node (.leaf 196921075) (.leaf 0))))
  (.node (.node (.node (.leaf 202701209) (.leaf 196260104)) (.node (.leaf 197291188) (.leaf 0)))
  (.node (.node (.leaf 198603219) (.leaf 196004860)) (.node (.leaf 196644857) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 205576330) (.leaf 196340916)) (.node (.leaf 197527805) (.leaf 0)))
  (.node (.node (.leaf 199173571) (.leaf 196060263)) (.node (.leaf 196773613) (.leaf 0)))) (.node
  (.node (.node (.leaf 201032069) (.leaf 196187075)) (.node (.leaf 197091637) (.leaf 0))) (.node
  (.node (.leaf 198162973) (.leaf 195953931)) (.node (.leaf 196531459) (.leaf 0))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 214494473) (.leaf 196454906)) (.node (.leaf 197893502)
  (.leaf 0))) (.node (.node (.leaf 200177244) (.leaf 196136758)) (.node (.leaf 196961349) (.leaf
  0)))) (.node (.node (.node (.leaf 203266763) (.leaf 196279531)) (.node (.leaf 197346490) (.leaf
  0))) (.node (.node (.leaf 198731581) (.leaf 196018269)) (.node (.leaf 196675490) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 206651877) (.leaf 196362483)) (.node (.leaf 197593990) (.leaf
  0))) (.node (.node (.leaf 199343507) (.leaf 196074882)) (.node (.leaf 196808574) (.leaf 0))))
  (.node (.node (.node (.leaf 201380082) (.leaf 196204665)) (.node (.leaf 197138535) (.leaf 0)))
  (.node (.node (.leaf 198263343) (.leaf 195966274)) (.node (.leaf 196558521) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 209602149) (.leaf 196407412)) (.node (.leaf 197736271)
  (.leaf 0))) (.node (.node (.leaf 199725738) (.leaf 196105117)) (.node (.leaf 196882237) (.leaf
  0)))) (.node (.node (.node (.leaf 202206032) (.leaf 196241163)) (.node (.leaf 197238186) (.leaf
  0))) (.node (.node (.leaf 198482861) (.leaf 195991730)) (.node (.leaf 196615180) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 204678944) (.leaf 196319917)) (.node (.leaf 197464624) (.leaf
  0))) (.node (.node (.leaf 199015744) (.leaf 196045961)) (.node (.leaf 196739817) (.leaf 0))))
  (.node (.node (.node (.leaf 200718734) (.leaf 196169904)) (.node (.leaf 197046539) (.leaf 0)))
  (.node (.node (.leaf 198068169) (.leaf 0)) (.node (.leaf 196505191) (.leaf 0))))))))

/-- Certificate definition `tailSubTree`. -/
def tailSubTree : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 921334081) (.leaf 910919889))
  (.node (.leaf 911604480) (.leaf 0))) (.node (.node (.leaf 912734993) (.leaf 910771244)) (.node
  (.leaf 911158547) (.leaf 0)))) (.node (.node (.node (.leaf 914356437) (.leaf 910837829)) (.node
  (.leaf 911341738) (.leaf 0))) (.node (.node (.leaf 912012964) (.leaf 910716133)) (.node (.leaf
  911023529) (.leaf 0))))) (.node (.node (.node (.node (.leaf 916267187) (.leaf 910876606)) (.node
  (.leaf 911460244) (.leaf 0))) (.node (.node (.leaf 912315855) (.leaf 910742448)) (.node (.leaf
  911086288) (.leaf 0)))) (.node (.node (.node (.leaf 913353193) (.leaf 910802889)) (.node (.leaf
  911242642) (.leaf 0))) (.node (.node (.leaf 911783849) (.leaf 910691992)) (.node (.leaf
  910968513) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 918060176) (.leaf
  910897637)) (.node (.leaf 911528649) (.leaf 0))) (.node (.node (.leaf 912507076) (.leaf
  910756514)) (.node (.leaf 911121100) (.leaf 0)))) (.node (.node (.node (.leaf 913787230) (.leaf
  910819916)) (.node (.leaf 911290074) (.leaf 0))) (.node (.node (.leaf 911890978) (.leaf
  910703808)) (.node (.leaf 910995145) (.leaf 0))))) (.node (.node (.node (.node (.leaf 915135605)
  (.leaf 910856700)) (.node (.leaf 911398225) (.leaf 0))) (.node (.node (.leaf 912153126) (.leaf
  910729001)) (.node (.leaf 911053842) (.leaf 0)))) (.node (.node (.node (.leaf 913011287) (.leaf
  910786684)) (.node (.leaf 911198940) (.leaf 0))) (.node (.node (.leaf 911689017) (.leaf
  910680654)) (.node (.leaf 910943474) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 919416955) (.leaf 910908604)) (.node (.leaf 911565563) (.leaf 0))) (.node (.node (.leaf
  912615818) (.leaf 910763793)) (.node (.leaf 911139476) (.leaf 0)))) (.node (.node (.node (.leaf
  914051276) (.leaf 910828757)) (.node (.leaf 911315343) (.leaf 0))) (.node (.node (.leaf
  911949927) (.leaf 910709905)) (.node (.leaf 911009108) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 915643919) (.leaf 910866518)) (.node (.leaf 911428493) (.leaf 0))) (.node (.node (.leaf
  912231342) (.leaf 910735649)) (.node (.leaf 911069784) (.leaf 0)))) (.node (.node (.node (.leaf
  913172660) (.leaf 910794688)) (.node (.leaf 911220353) (.leaf 0))) (.node (.node (.leaf
  911735032) (.leaf 910686265)) (.node (.leaf 910955803) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 917049381) (.leaf 910886975)) (.node (.leaf 911493588) (.leaf 0))) (.node
  (.node (.leaf 912407456) (.leaf 910749401)) (.node (.leaf 911103382) (.leaf 0)))) (.node (.node
  (.node (.leaf 913556515) (.leaf 910811296)) (.node (.leaf 911265862) (.leaf 0))) (.node (.node
  (.leaf 911835731) (.leaf 910697838)) (.node (.leaf 910981620) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 914713128) (.leaf 910847140)) (.node (.leaf 911369337) (.leaf 0))) (.node (.node
  (.leaf 912080528) (.leaf 910722497)) (.node (.leaf 911038432) (.leaf 0)))) (.node (.node (.node
  (.leaf 912866178) (.leaf 910778872)) (.node (.leaf 911178354) (.leaf 0))) (.node (.node (.leaf
  911645569) (.leaf 910675155)) (.node (.leaf 910931508) (.leaf 0)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 920285806) (.leaf 910914206)) (.node (.leaf 911584761) (.leaf
  0))) (.node (.node (.leaf 912674009) (.leaf 910767496)) (.node (.leaf 911148922) (.leaf 0))))
  (.node (.node (.node (.leaf 914198139) (.leaf 910833264)) (.node (.leaf 911328395) (.leaf 0)))
  (.node (.node (.leaf 911980909) (.leaf 910713002)) (.node (.leaf 911016259) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 915938877) (.leaf 910871528)) (.node (.leaf 911444177) (.leaf 0)))
  (.node (.node (.leaf 912272765) (.leaf 910739029)) (.node (.leaf 911077964) (.leaf 0)))) (.node
  (.node (.node (.leaf 913260324) (.leaf 910798763)) (.node (.leaf 911231384) (.leaf 0))) (.node
  (.node (.leaf 911759074) (.leaf 910689114)) (.node (.leaf 910962109) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 917520366) (.leaf 910892269)) (.node (.leaf 911510896) (.leaf
  0))) (.node (.node (.leaf 912456199) (.leaf 910752937)) (.node (.leaf 911112161) (.leaf 0))))
  (.node (.node (.node (.leaf 913668113) (.leaf 910815579)) (.node (.leaf 911277841) (.leaf 0)))
  (.node (.node (.leaf 911862914) (.leaf 910700807)) (.node (.leaf 910988329) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 914915056) (.leaf 910851888)) (.node (.leaf 911383615) (.leaf 0)))
  (.node (.node (.leaf 912116163) (.leaf 910725731)) (.node (.leaf 911046072) (.leaf 0)))) (.node
  (.node (.node (.leaf 912936858) (.leaf 910782755)) (.node (.leaf 911188547) (.leaf 0))) (.node
  (.node (.leaf 911666986) (.leaf 910677891)) (.node (.leaf 910937446) (.leaf 0))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 918685089) (.leaf 910903081)) (.node (.leaf 911546865)
  (.leaf 0))) (.node (.node (.leaf 912560230) (.leaf 910760132)) (.node (.leaf 911130203) (.leaf
  0)))) (.node (.node (.node (.leaf 913914651) (.leaf 910824309)) (.node (.leaf 911302572) (.leaf
  0))) (.node (.node (.leaf 911919967) (.leaf 910706840)) (.node (.leaf 911002070) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 915377477) (.leaf 910861576)) (.node (.leaf 911413181) (.leaf
  0))) (.node (.node (.leaf 912191492) (.leaf 910732306)) (.node (.leaf 911061745) (.leaf 0))))
  (.node (.node (.node (.leaf 913089774) (.leaf 910790662)) (.node (.leaf 911209540) (.leaf 0)))
  (.node (.node (.leaf 911711689) (.leaf 910683445)) (.node (.leaf 910949592) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 916634847) (.leaf 910881755)) (.node (.leaf 911476709)
  (.leaf 0))) (.node (.node (.leaf 912360714) (.leaf 910745904)) (.node (.leaf 911094759) (.leaf
  0)))) (.node (.node (.node (.leaf 913451744) (.leaf 910807066)) (.node (.leaf 911254132) (.leaf
  0))) (.node (.node (.leaf 911809389) (.leaf 910694900)) (.node (.leaf 910975016) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 914527559) (.leaf 910842454)) (.node (.leaf 911355382) (.leaf
  0))) (.node (.node (.leaf 912046150) (.leaf 910719297)) (.node (.leaf 911030919) (.leaf 0))))
  (.node (.node (.node (.leaf 912798973) (.leaf 910775035)) (.node (.leaf 911168356) (.leaf 0)))
  (.node (.node (.leaf 911624742) (.leaf 0)) (.node (.leaf 910925656) (.leaf 0))))))))

/-- Certificate definition `tailProdTree`. -/
def tailProdTree : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 1073741824) (.leaf 2077805))
  (.node (.leaf 9496732) (.leaf 0))) (.node (.node (.leaf 37378103) (.leaf 1247328)) (.node (.leaf
  3958019) (.leaf 0)))) (.node (.node (.node (.leaf 117598316) (.leaf 1588778)) (.node (.leaf
  5898358) (.leaf 0))) (.node (.node (.leaf 17149109) (.leaf 1000701)) (.node (.leaf 2808108)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 279434442) (.leaf 1810288)) (.node (.leaf
  7398791) (.leaf 0))) (.node (.node (.leaf 24553009) (.leaf 1114482)) (.node (.leaf 3313991)
  (.leaf 0)))) (.node (.node (.node (.leaf 62059813) (.leaf 1403564)) (.node (.leaf 4792925)
  (.leaf 0))) (.node (.node (.leaf 12537987) (.leaf 902599)) (.node (.leaf 2404423) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 500192624) (.leaf 1937570)) (.node (.leaf 8355925)
  (.leaf 0))) (.node (.node (.leaf 30024310) (.leaf 1178277)) (.node (.leaf 3615927) (.leaf 0))))
  (.node (.node (.node (.leaf 83680873) (.leaf 1492138)) (.node (.leaf 5305384) (.leaf 0))) (.node
  (.node (.leaf 14590638) (.leaf 949872)) (.node (.leaf 2595264) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 174547806) (.leaf 1694455)) (.node (.leaf 6588919) (.leaf 0))) (.node
  (.node (.leaf 20386222) (.leaf 1055439)) (.node (.leaf 3046337) (.leaf 0)))) (.node (.node
  (.node (.leaf 47539864) (.leaf 1322207)) (.node (.leaf 4347424) (.leaf 0))) (.node (.node (.leaf
  10869280) (.leaf 858569)) (.node (.leaf 2232740) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 711553529) (.leaf 2005966)) (.node (.leaf 8900685) (.leaf 0))) (.node
  (.node (.leaf 33418553) (.leaf 1212112)) (.node (.leaf 3781540) (.leaf 0)))) (.node (.node
  (.node (.leaf 98619725) (.leaf 1539392)) (.node (.leaf 5590834) (.leaf 0))) (.node (.node (.leaf
  15797293) (.leaf 974821)) (.node (.leaf 2698738) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 218385566) (.leaf 1751025)) (.node (.leaf 6977362) (.leaf 0))) (.node (.node (.leaf
  22333593) (.leaf 1084396)) (.node (.leaf 3176204) (.leaf 0)))) (.node (.node (.node (.leaf
  54121424) (.leaf 1362032)) (.node (.leaf 4562539) (.leaf 0))) (.node (.node (.leaf 11661778)
  (.leaf 880197)) (.node (.leaf 2316347) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  367497476) (.leaf 1872409)) (.node (.leaf 7856905) (.leaf 0))) (.node (.node (.leaf 27095497)
  (.leaf 1145756)) (.node (.leaf 3460333) (.leaf 0)))) (.node (.node (.node (.leaf 71738158)
  (.leaf 1446899)) (.node (.leaf 5040009) (.leaf 0))) (.node (.node (.leaf 13509662) (.leaf
  925812)) (.node (.leaf 2497283) (.leaf 0))))) (.node (.node (.node (.node (.leaf 142142456)
  (.leaf 1640421)) (.node (.leaf 6230207) (.leaf 0))) (.node (.node (.leaf 18669397) (.leaf
  1027558)) (.node (.leaf 2923814) (.leaf 0)))) (.node (.node (.node (.leaf 42030390) (.leaf
  1284001)) (.node (.leaf 4146301) (.leaf 0))) (.node (.node (.leaf 10150463) (.leaf 837681))
  (.node (.leaf 2153314) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  866615884) (.leaf 2041441)) (.node (.leaf 9191919) (.leaf 0))) (.node (.node (.leaf 35320441)
  (.leaf 1229543)) (.node (.leaf 3868365) (.leaf 0)))) (.node (.node (.node (.leaf 107522617)
  (.leaf 1563811)) (.node (.leaf 5741702) (.leaf 0))) (.node (.node (.leaf 16453699) (.leaf
  987642)) (.node (.leaf 2752660) (.leaf 0))))) (.node (.node (.node (.node (.leaf 246270944)
  (.leaf 1780310)) (.node (.leaf 7183733) (.leaf 0))) (.node (.node (.leaf 23406357) (.leaf
  1099295)) (.node (.leaf 3244069) (.leaf 0)))) (.node (.node (.node (.leaf 57899791) (.leaf
  1382579)) (.node (.leaf 4675737) (.leaf 0))) (.node (.node (.leaf 12088728) (.leaf 891299))
  (.node (.leaf 2359807) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 426680246)
  (.leaf 1904598)) (.node (.leaf 8101015) (.leaf 0))) (.node (.node (.leaf 28507090) (.leaf
  1161857)) (.node (.leaf 3536927) (.leaf 0)))) (.node (.node (.node (.leaf 77386581) (.leaf
  1469274)) (.node (.leaf 5170304) (.leaf 0))) (.node (.node (.leaf 14035529) (.leaf 937733))
  (.node (.leaf 2545611) (.leaf 0))))) (.node (.node (.node (.node (.leaf 157177279) (.leaf
  1667130)) (.node (.leaf 6406034) (.leaf 0))) (.node (.node (.leaf 19501273) (.leaf 1041367))
  (.node (.leaf 2984192) (.leaf 0)))) (.node (.node (.node (.leaf 44665922) (.leaf 1302907))
  (.node (.leaf 4245189) (.leaf 0))) (.node (.node (.leaf 10501229) (.leaf 848034)) (.node (.leaf
  2192521) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 592838913) (.leaf
  1971351)) (.node (.leaf 8622259) (.leaf 0))) (.node (.node (.leaf 31657566) (.leaf 1195026))
  (.node (.leaf 3697430) (.leaf 0)))) (.node (.node (.node (.leaf 90719449) (.leaf 1515506))
  (.node (.leaf 5445480) (.leaf 0))) (.node (.node (.leaf 15177119) (.leaf 962233)) (.node (.leaf
  2646290) (.leaf 0))))) (.node (.node (.node (.node (.leaf 194743509) (.leaf 1722413)) (.node
  (.leaf 6779230) (.leaf 0))) (.node (.node (.leaf 21328693) (.leaf 1069780)) (.node (.leaf
  3110318) (.leaf 0)))) (.node (.node (.node (.leaf 50680753) (.leaf 1341912)) (.node (.leaf
  4453156) (.leaf 0))) (.node (.node (.leaf 11255728) (.leaf 869289)) (.node (.leaf 2274003)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 319237480) (.leaf 1840980)) (.node
  (.leaf 7623011) (.leaf 0))) (.node (.node (.leaf 25780239) (.leaf 1129967)) (.node (.leaf
  3386051) (.leaf 0)))) (.node (.node (.node (.leaf 66652660) (.leaf 1425000)) (.node (.leaf
  4914284) (.leaf 0))) (.node (.node (.leaf 13011080) (.leaf 914102)) (.node (.leaf 2450235)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 129053771) (.leaf 1614309)) (.node (.leaf
  6061091) (.leaf 0))) (.node (.node (.leaf 17886564) (.leaf 1014005)) (.node (.leaf 2865140)
  (.leaf 0)))) (.node (.node (.node (.leaf 39608378) (.leaf 1265478)) (.node (.leaf 4050622)
  (.leaf 0))) (.node (.node (.leaf 9815950) (.leaf 0)) (.node (.leaf 2115086) (.leaf 0))))))))

/-- Certificate definition `tailBaseFn`. -/
def tailBaseFn (idx : Nat) : Nat := NatTree.get 8 idx tailBaseTree
/-- Certificate definition `tailSubFn`. -/
def tailSubFn (idx : Nat) : Nat := NatTree.get 8 idx tailSubTree
/-- Certificate definition `tailProdFn`. -/
def tailProdFn (idx : Nat) : Nat := NatTree.get 8 idx tailProdTree

/-- Check rational upper bounds for the 191 initial tail terms $9 \le k \le 199$. -/
def tailBoundsOk : Bool :=
  let S30 : Nat := 1073741824
  let S30_1000 := natPow S30 1000
  let S30_10000 := natPow S30 10000
  let p11 := natPow 11 2463
  allRange 191 fun idx ↦
    let k := 9 + idx
    let bVal := tailBaseFn idx
    let sVal := tailSubFn idx
    let pVal := tailProdFn idx
    decide (natPow (k + 1) 2463 * S30_1000 ≤ natPow bVal 1000 * natPow (2 * k + 1) 2463) &&
      decide (natPow (k + 1) 2385 * S30_10000 ≤ natPow sVal 10000 * natPow (2 * k + 1) 2385) &&
      decide (p11 * S30_1000 ≤ natPow pVal 1000 * natPow (k + 2) 2463)

/-- Sum of the 191 rational upper-bound terms (scaled by $10^5 \cdot 2^{60}$). -/
def tailHeadSum : Nat :=
  sumRange 191 fun idx ↦
    tailProdFn idx * (100000 * tailBaseFn idx + 21398 * tailSubFn idx)

theorem tailBounds_decide : tailBoundsOk = true := by decide

theorem tailHeadSum_le : tailHeadSum ≤ 399770000000000000000000 := by decide

theorem natPowAux_def :
    (∀ a b, natPowAux 0 a b = 1) ∧
      (∀ fuel a b, natPowAux (fuel + 1) a b =
        if b == 0 then 1
        else
          let half := natPowAux fuel a (b / 2)
          if b % 2 == 0 then half * half else a * half * half) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem allRangeAux_def :
    (∀ lo len p, allRangeAux 0 lo len p = if len == 0 then true else p lo) ∧
      (∀ fuel lo len p, allRangeAux (fuel + 1) lo len p =
        if len == 0 then true
        else if len == 1 then p lo
        else
          let mid := len / 2
          allRangeAux fuel lo mid p && allRangeAux fuel (lo + mid) (len - mid) p) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem allRange_def (n : Nat) (p : Nat → Bool) :
    allRange n p = allRangeAux 16 0 n p := rfl

theorem sumRangeAux_def :
    (∀ lo len f, sumRangeAux 0 lo len f = if len == 0 then 0 else f lo) ∧
      (∀ fuel lo len f, sumRangeAux (fuel + 1) lo len f =
        if len == 0 then 0
        else if len == 1 then f lo
        else
          let mid := len / 2
          sumRangeAux fuel lo mid f + sumRangeAux fuel (lo + mid) (len - mid) f) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem sumRange_def (n : Nat) (f : Nat → Nat) :
    sumRange n f = sumRangeAux 16 0 n f := rfl

theorem NatTree.zeros_def (d : Nat) : NatTree.zeros d = NatTree.empty := rfl

theorem NatTree.addAt_def :
    (∀ idx delta, NatTree.addAt 0 idx delta NatTree.empty = NatTree.leaf delta) ∧
      (∀ idx delta v, NatTree.addAt 0 idx delta (NatTree.leaf v) = NatTree.leaf (v + delta)) ∧
      (∀ d idx delta, NatTree.addAt (d + 1) idx delta NatTree.empty =
        if idx % 2 == 0 then
          NatTree.node (NatTree.addAt d (idx / 2) delta NatTree.empty) NatTree.empty
        else
          NatTree.node NatTree.empty (NatTree.addAt d (idx / 2) delta NatTree.empty)) ∧
      (∀ d idx delta l r, NatTree.addAt (d + 1) idx delta (NatTree.node l r) =
        if idx % 2 == 0 then
          NatTree.node (NatTree.addAt d (idx / 2) delta l) r
        else
          NatTree.node l (NatTree.addAt d (idx / 2) delta r)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

theorem NatTree.get_def :
    (∀ d idx, NatTree.get d idx NatTree.empty = 0) ∧
      (∀ d idx v, NatTree.get d idx (NatTree.leaf v) = v) ∧
      (∀ d idx l r, NatTree.get (d + 1) idx (NatTree.node l r) =
        if idx % 2 == 0 then NatTree.get d (idx / 2) l else NatTree.get d (idx / 2) r) :=
  ⟨fun d _ ↦ by cases d <;> rfl, fun d _ _ ↦ by cases d <;> rfl, fun _ _ _ _ ↦ rfl⟩

theorem NatTree.merge_def :
    (∀ d t2, NatTree.merge d NatTree.empty t2 = t2) ∧
      (∀ d t1, NatTree.merge d t1 NatTree.empty = t1) ∧
      (∀ a b, NatTree.merge 0 (NatTree.leaf a) (NatTree.leaf b) = NatTree.leaf (a + b)) ∧
      (∀ d l1 r1 l2 r2, NatTree.merge (d + 1) (NatTree.node l1 r1) (NatTree.node l2 r2) =
        NatTree.node (NatTree.merge d l1 l2) (NatTree.merge d r1 r2)) :=
  ⟨fun d _ ↦ by cases d <;> rfl, fun d t1 ↦ by cases d <;> cases t1 <;> rfl,
    fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

theorem tailHeadSum_def :
    tailHeadSum =
      sumRange 191 fun idx ↦
        tailProdFn idx * (100000 * tailBaseFn idx + 21398 * tailSubFn idx) := rfl

end Papers.arxiv_2110_07264
