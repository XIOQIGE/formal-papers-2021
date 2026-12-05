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

public import Papers.arxiv_2110_07264.TailCert

/-!
# Precomputed sparse incoming-weight trees (block 0) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree0Val`. -/
def subTree0Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 103016190068072) (.empty))) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 193102671114510) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  256296544519202) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 383016913335017) (.empty)))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 166460091778500) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 362442627997637) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 127451962925262) (.empty))) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 141451648721921) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 97098801756554) (.empty))) (.empty))) (.empty))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 81497340826986) (.empty))))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  41880429531166) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 175994301310545) (.empty)))) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  27355901844508) (.empty))) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 500327095295818) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 366662814805499) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 69806171219648) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 416310370541585) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 473261515751740) (.empty))) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 342709569083512) (.empty))) (.empty))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  754246770186182) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 174608503380312) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  44085849043388) (.empty))) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 1152698545244541)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 174841882621809) (.empty)))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 66293975782673) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 1030636886820127) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 344761817766308) (.empty))) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 72330775189668) (.empty))) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 99929752414686) (.empty))))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  50833302463398) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 197227715482694) (.empty)))) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  36139647668499) (.empty))) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 106649039085993) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 153386790049671) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 56588858743062) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 231092392650831) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 33390219895700) (.empty))) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 735533298772226) (.empty))) (.empty))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  548132560273303) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 971935738823238) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  42345813934283) (.empty))) (.empty))) (.empty))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 143826507723741) (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 629821970482028) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 118291679311482)
  (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 78670890189032) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 1898551462458316) (.empty))))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 77784349797036) (.empty))) (.empty))) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 546549122202991)
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 286151418486873) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 173878528251093) (.empty)))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 40250384577804)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 314461368181896) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 70594508840795) (.empty)))
  (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 184224643614919) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  249222015004474) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 608285399623663) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 888319659074245)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 41156406990164) (.empty))) (.empty))) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 653238033285666) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 170009455448221) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  232183290649244) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 149695805668733) (.empty))) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 965646338783962) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 263301359499054)
  (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 241183988077851) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 443441720211334)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 109300968854950) (.empty))) (.empty))) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 123522242759692) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 326253719110584) (.empty)))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 62290770394083)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 159265146655812) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 380075132581634) (.empty)))
  (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 411870310081948) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 383598264832228) (.empty)))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 149612326775804) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 109220387011231) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  1211442119243803) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 26278144048784) (.empty))) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  232212760545096) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 398587459370112) (.empty)))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 119316468673048) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 182626065383443)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 49647849631661) (.empty))) (.empty))) (.empty))) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 99997385774883) (.empty))) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 769422793346028) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 111339202660292) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 257126117585166) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  17723752440976768) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 70456330473380) (.empty))) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 211322854363690) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 137124251912666) (.empty))) (.empty))) (.empty))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 66950318010082) (.empty))))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  57105425278166) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 193731707519886) (.empty)))) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  71253723714946) (.empty))) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 600228704684846) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 1494960528399427) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 180018498465730) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 995166667838818) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 135726358478565) (.empty))) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 168592257886965) (.empty))) (.empty))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  290915441233028) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 349233234178231) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  87850304080644) (.empty))) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 10461675150611218)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 407422841646542) (.empty)))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 135406194206689) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 1253338597242836) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 167563764722895) (.empty))) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 65715767409076) (.empty))) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 107775304809998)
  (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 67310058550040) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 324986085507141) (.empty))))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 72592149295071) (.empty))) (.empty))) (.empty))) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 119753363248728)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 215547661000285) (.empty)))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 73892011429288) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 468920027772138) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 60951502068654) (.empty))) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 950491085216132) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 176229218701395)
  (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 142329330240400) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 286801752137610)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 62024846363749) (.empty))) (.empty))) (.empty))) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 591054050973161) (.empty))) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 269803603565130) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  90424264675811) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 96534376066715) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 1607525243265273)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 91430589207635) (.empty))) (.empty))) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 81904930789313) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 91295200465337) (.empty)))) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 93318877232261) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 681501421742404) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 47428302434222) (.empty)))
  (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 97073634287004) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  105439117380070) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 114166584317352) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 432326008221761)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 44531793143934) (.empty))) (.empty))) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 6848747308317356) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 267564983713834) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  899984952796582) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 87644018063937) (.empty))) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 252356942427546) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 124896632964519)
  (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 141679846437408) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 831730440266985)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 182072311293309) (.empty))) (.empty))) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 413288225722261) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 595090779560559) (.empty)))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 203288148855436)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 300724743641174) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 111825516137906) (.empty)))
  (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 196354141395746) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 148001969002683) (.empty)))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 64422397689443) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 108915118177844) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  275085818273021) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 37571960667253) (.empty))) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  157284967032490) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 486445011181808) (.empty)))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 108178478268039) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 225356428558822)
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 159485116714200) (.empty))) (.empty))) (.empty))) (.empty))))))))

/-- Certificate definition `subTree1Val`. -/
def subTree1Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 44909849401461) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 96435261315730) (.empty)))) (.empty))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 44993560038893)
  (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 29073268413266) (.empty))) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 63285497040213) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 131446193270635) (.empty)))) (.empty)) (.empty)))))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 105495873740377) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 190441417965132) (.empty)))) (.empty))
  (.node (.node (.node (.node (.leaf 171943623464557) (.empty)) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 85741571965509) (.empty)))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 23907626408268) (.empty)))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 23695975656648) (.empty))) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 62727648276270) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  57209763839839) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 151672403720260) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 101029004328077) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 34738446902495)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 143774792706568) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.leaf 38905267120092) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 40497013906011) (.empty)))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 61791377852631) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 113993279131894) (.empty)))) (.empty))
  (.node (.node (.node (.node (.leaf 98347840446105) (.empty)) (.empty)) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 119001313595244) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  62613877082000) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 17564193637820) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  162256288533010) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 313465269915612) (.empty)))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 57157300065017) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  109483562333355) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 25994330451352) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 192676968153016)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 832766880831858) (.empty)) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 202359306903443) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  38946767447358) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 515681848050914) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  152304716430106) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 82935187654329) (.empty)))) (.empty))
  (.node (.node (.node (.node (.leaf 41877535252294) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  90490544706970) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 72140731751694) (.empty)))) (.empty)) (.empty)))))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  115868530960279) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 129231223837473) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 27434574733339) (.empty)) (.empty)) (.empty))
  (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 64034306572374) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  30854724202666) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 25187891197718) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  51508119381349) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 56313509889111) (.empty)))) (.empty))
  (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 20819253209952) (.empty))) (.empty))) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  1301414250191212) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 54368535537600)
  (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 70264211119081) (.empty)))) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 31086544741683) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 29514647071980) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  109499743147867) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 93422121797011) (.empty)))) (.empty))
  (.node (.node (.node (.node (.leaf 83441542418495) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  36060448826946) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 96872405681116) (.empty)))) (.empty)) (.empty)))))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  35772947419554) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 153785736501140) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 25185834880582) (.empty)) (.empty)) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 61089856167239) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  24846540169920) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 16085072793200) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  50959698280020) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 58393952508174) (.empty)))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 45438910683078) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  78615910373193) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 51021595865269) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 267008598704219)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 46852632081469) (.empty)) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 59827238893044) (.empty)))) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 33890656823135) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 122969985382095)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 33248901932702) (.empty)) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 44170721841002) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 84318690932827) (.empty))))
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 36281992552717) (.empty))) (.empty))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  156322073240672) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 39042731958848)
  (.empty)) (.empty)) (.empty)) (.empty))))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 129431950187671) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 51695873117624)
  (.empty)))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 61438455166833) (.empty))) (.empty))) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  24599391321211) (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 122694118494100) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 73579812614879) (.empty))))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 39480068310537) (.empty))) (.empty))) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  1016269218289877) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 118274271687320)
  (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 47605586532936) (.empty)))) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 55659229486798) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 46257212143099) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  171236342620070) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 280696771215610) (.empty)))) (.empty))
  (.node (.node (.node (.node (.leaf 62174549406759) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  50818483707114) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 201789719480043) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 331160480239137) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  53086736884051) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 190973496795030) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 73136010011181)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 55036294305058) (.empty)) (.empty))
  (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 42857904052898) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  64710233941250) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 19555244566270) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  110498659977893) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 99434250617966) (.empty)))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 61646348663814) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  82775009211475) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 91675404810785) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 183897894170669)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 123252771411808) (.empty)) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 510149710291625) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  131953929042585) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 107985666284380) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  623712771632732) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 178937069631374) (.empty)))) (.empty))
  (.node (.node (.node (.node (.leaf 41209751155583) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  59355938781726) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 156982066302704) (.empty)))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 68120217104434) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 65027541911306) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 76084473354302) (.empty)) (.empty)) (.empty))
  (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 97232690944763) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  41246842305996) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 48892335138040) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  95483970440544) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 92359061498619) (.empty)))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 194955002230208) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  449148248531568) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 25864597782435) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 273556555091446)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 175671692481003) (.empty)) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 59623828979874) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  42075753152029) (.empty))) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 77605780219880) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  117173347323667) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 179504913744155) (.empty)))) (.empty))
  (.node (.node (.node (.node (.leaf 149625136969543) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  93819952546908) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 147279594754434) (.empty)))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 76886612767966) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 231980103853325)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 30510772809211) (.empty)) (.empty))
  (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 39299892252202) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  34851852203406) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 202893248731240) (.empty))) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  35074758477050) (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 75803715434713) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 82051340543315) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 311433667272702) (.empty)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 81021824354150) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 104123648219843) (.empty)))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 122608664479795) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 38704861642205) (.empty))) (.empty))) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  84737200116546) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 72883925648072)
  (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 72529559076958)
  (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 249279697840079) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.leaf 62495464382641) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  84211288843752) (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 87859211461600) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 266363890750357)
  (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 87303100268041) (.empty))) (.empty))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  481077386600067) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 38183411797823)
  (.empty)) (.empty)) (.empty)) (.empty)))))))))))

/-- Certificate definition `subTree2Val`. -/
def subTree2Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 93301269168061) (.empty)))) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 35678649980330)
  (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 49824419978411) (.empty)))) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 55195807945061)
  (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 36079495019657) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 153513433548840) (.empty)))) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 23813511170654) (.empty)))
  (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 142851061445850) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf
  234025650277486) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 82138853181723) (.empty))))
  (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 34949950178461) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  39757415313812) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 46976793901035) (.empty))) (.empty))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  182596856550277) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 59583570015939) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 117652386888756) (.empty))))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  23209476643394) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 76919768091229) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 54359271674438) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 43850676351694)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 194718285315414) (.empty))) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 137766788773258)
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 29572899359984) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 85186756902974) (.empty))))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 61933587361684) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 67563491290428) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 61599369689388)
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 15369634799684) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 959526763456916) (.empty)))
  (.empty))) (.node (.node (.node (.node (.leaf 149133450613996) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 54499836362601) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 23403018901055)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 45200859963917) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 95151333376387)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 1564734820872596) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 61649170905457) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 286612344900600)
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  104440223349252) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 29032947811209) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 47174158560952) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 62647181390133) (.empty)))) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 40189966391925) (.empty)))
  (.empty))) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 145868638237488) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 448911668962747) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 71104079211364) (.empty))) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 56827134358667) (.empty)))) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 66684131527140) (.empty)) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 29222552680570) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 78929467789185) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 20376966919741) (.empty))) (.empty))) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  127533187642374) (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 114940742205364)
  (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 39294509178945) (.empty)))) (.empty))) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 61343802123360) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 382692516346938) (.empty))) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 29822459194616) (.empty)))
  (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 60917643587615) (.empty))) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 56470613203313) (.empty))))
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 64243178970909) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 2374311354542144) (.empty)))) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 26813976970337) (.empty)))
  (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.leaf 69546601440194) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 93310690441687) (.empty))))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  111856268648376) (.empty))) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 40782978535288) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 43273044559627) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 43234647476634) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 95703278195605) (.empty)))) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 171457386971378)
  (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 44435232516421) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 358330131426152) (.empty)))) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 526559212412593) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 40850338295880)
  (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 99945874977687) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 68148422561720)
  (.empty)))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 31028610316111) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 118278814846208) (.empty)))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  19345904197880) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 72905108733734) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 203045339852250) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  45750522325571) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 229331079654139)
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 96145722381666) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 110471882137335) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 105332206047663) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 42498776912293) (.empty))) (.empty)))
  (.empty)))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 100360862956841)
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 23590910511487) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 58149690563155) (.empty))))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 32264405449137) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 19085489758412) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 289656959308386)
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 76641943805996) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 104513640820806) (.empty)))
  (.empty))) (.node (.node (.node (.node (.leaf 76704356269606) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 63530070636221) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 21105384271933)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 16563164163900) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 31756616804052)
  (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 48481177032738) (.empty)))) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  40010052430627) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 417373938695003) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 12514200847844) (.empty))) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  95496636409988) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 25249637060820)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 40050173760871) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 24979329572423)
  (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 74404832685356) (.empty)))) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 48093545916195)
  (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 25644519919258) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 113322942721614) (.empty)))) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 85125886708467) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 25972314113122)
  (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 188819099536177) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 226464883217402)
  (.empty)))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 17714433940348) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  34844344505275) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 42740536139890) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 273544977495794) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  27666019049642) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 176457747335238)
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 23059632049387) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.leaf 73407074949291) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 40034564192429) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 24107454449236) (.empty))) (.empty))) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 35052874824027) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  856006882284129) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 46330855751227) (.empty))) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 170326126566556)
  (.empty)))) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 37595878999965) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 52477222914487)
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  72815683897769) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 11680567755376) (.empty))) (.empty))) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 166924975452554)
  (.empty))) (.empty))) (.node (.node (.node (.node (.leaf 67976469542401) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 29525259596618) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  39525280618793) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 61256551502149) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 17130401151328) (.empty))) (.empty)))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 115227184423684) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 36531979039929) (.empty)))) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 59576622609465) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 310869461348345) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 16598973661290) (.empty))) (.empty)))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf
  39955100295615) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 38787920169106) (.empty)))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  31014184848997) (.empty))) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 18961227791724) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 26787248985151) (.empty))) (.empty))) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 265367543515570)
  (.empty)))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 24814776475830) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 262199743719246) (.empty)))) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 13978417806878)
  (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.leaf 51272559558234) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 32864015666791)
  (.empty)))) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 116623279105495) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 107269564394756) (.empty)))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12620945483614) (.empty))) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 47635734095072) (.empty))) (.empty))) (.node
  (.node (.node (.node (.leaf 171525567826059) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  29836816433729) (.empty)))) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 103090705612147)
  (.empty)))) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.leaf 36825370381554) (.empty)) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  69329561183294) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 20608077306224) (.empty))) (.empty))) (.empty)))) (.empty)))))))

/-- Certificate definition `subTree3Val`. -/
def subTree3Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 36408385373468) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 52980528672530) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 37158263977891) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 49421896466462) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 40637531827878) (.empty)))) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  13119548618709) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 18326184490590) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 164326756011851)
  (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 40935336044182) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 43815934756842) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  58964842797933) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 52976965147694) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 32148922426302) (.empty))) (.empty))) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 25798241759911) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 118961401442715) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 52148749935907)
  (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 17556631489839) (.empty))) (.empty))) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  57162927058729) (.empty)))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 84246740690072) (.empty)))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 35547368434879)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 35589035881222) (.empty)))) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  25112668103220) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 188324542727720) (.empty)))) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  15982926325336) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 33357963795318) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  17969960930087) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 30538735119835) (.empty)))) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 21269910976032) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 32245212918122) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  63554597970069) (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 40012314725033) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 83645970836777) (.empty)))) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 23239682038076) (.empty))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 29967308572048) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 92130835405135) (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 27868448827212) (.empty)))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 92867863331536) (.empty)))) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  23551155805130) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 22018304033028) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 64552097457400) (.empty))))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 25526400799200) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 19480052944464) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 29737261558402) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 13527582578240) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 59707095444330) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 72457858328524) (.empty)))) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  14448041232084) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 71759548996597) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 29479882533932) (.empty))))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 189140574891091) (.empty))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 33052766272999) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  52944255937328) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 32682550156346) (.empty)))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 34977252650876) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 57621924952386) (.empty)))) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  41745179817808) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 86446738333959) (.empty)))) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 25900266642505) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 103769741315786) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  44374703810175) (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 30594184551516) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 70661209346389) (.empty)))) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 76132712816244) (.empty))) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 36740689310025) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 84105613143245) (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 21429885023914)
  (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 51504034523208) (.empty)))) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  24779046517858) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 43250067241672) (.empty)))) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  59745207581276) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 45309727977814) (.empty)))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 51276133027815)
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  20234021855922) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 32537649262818) (.empty))))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 36847228745334) (.empty))) (.empty))) (.empty))) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 274580779588526) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 63060472208841) (.empty))))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  24505504095836) (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 20912406561392) (.empty)))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 26695281199364)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 153915391264615) (.empty)))) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  19196026914483) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 44017859929821) (.empty))) (.empty))) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 65753382180757) (.empty))) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 17832696662138) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 22847764036213) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 39926703826913) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 39904180995370) (.empty)))) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  16095849846688) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 39510832341698) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 46418194185322) (.empty))))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 37939112074830) (.empty))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 193845145841708) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  36147225962540) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 25031567099229) (.empty)))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 78647290219865)
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  102779327319511) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 116420882471792) (.empty))))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 31874983316737) (.empty))) (.empty))) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 34747339936629)
  (.empty)))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 20205576402330) (.empty))) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 71545051201218) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 69235608778895) (.empty)))) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 16231622884846)
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  313688092486296) (.empty)))) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  31027725288854) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 20591676130706) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 175034420351273)
  (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 67869940865671) (.empty))) (.empty))) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  23547843888347) (.empty)))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 20598959887582) (.empty)))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 145278187865863) (.empty)))) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 22675276939924)
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  46986940272180) (.empty)))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 37317077724345) (.empty)))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 57322126292055)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 48101223174446) (.empty)))) (.empty))) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 15314313615513) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 35824232330545) (.empty)))) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 11123880597629) (.empty))) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 27489911072100) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  298969079553485) (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 14821049612590) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 136060226860835) (.empty))) (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  19943171514014) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 15788235795335) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  10414488814176) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 184511881367425) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 25780927997216) (.empty))))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 40785033274137) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 52094010335347) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 36173927603736) (.empty)))) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf 21971382990420)
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  28228684324396) (.empty)))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 28931274016940) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 168684052462634) (.empty)))) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  15822475304407) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 431060578077034) (.empty)))) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 14552115002791) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 42968954763659) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  96970664750591) (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 96596670931264) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 53522548115204) (.empty)))) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 52445993203692) (.empty))) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 28570737655046) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 115614697322227) (.empty)))) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  11375056033810) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 83846922775345) (.empty)))) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 72644013376970) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 107570295977601) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  80326007435033) (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 45664058307739) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 58092203102450) (.empty)))) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 28361696258601) (.empty))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 22518886914010) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 56066552135404) (.empty)))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 25100690056619) (.empty)))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  54764018114352) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 94251609514088) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 143396351978289) (.empty))) (.empty))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12541432803666) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 89421003708320) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 48670239008938) (.empty))))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 32401065980042) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 29127805735502) (.empty)))
  (.empty))) (.empty)) (.empty)))))))))

/-- Certificate definition `subTree4Val`. -/
def subTree4Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 50918428421916) (.empty)))) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 141298774125570) (.empty)))) (.empty))) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  123356345416911) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 40713046787941) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.node (.node (.leaf 66444808320258) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 115198503043786) (.empty)))) (.empty))) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 41804079659290) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 17054514554098) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.node (.leaf 83073288809777) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 46701424807244) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 71442966706608) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 29284856259936) (.empty))) (.empty))))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 56442815721948)
  (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 299281664276079) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 49828992053853) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 27199546920126) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 48194651559982) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 77304565594425)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 33790057784992) (.empty))) (.empty))) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 36358748081438) (.empty)))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 30259807245697)
  (.empty))) (.empty)))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 132843195793040) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 57667356064472) (.empty)))) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 95791051986253)
  (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 2222028974057933) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 20371906934914) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 59262040616875) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 34626156740214) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 57117001673305)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 57660054884162) (.empty))) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 76109839284538) (.empty)))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 36737417405945) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 33177600503937) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 79875555742905) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 79604471421954) (.empty)))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 20674155501756)
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 42456112416307) (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  196596946217394) (.empty)))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 47619408044874) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  130276970552536) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 49559961734683) (.empty))))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  94803577230662) (.empty))) (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 74725968692489) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 33820363493953) (.empty))) (.empty)))) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 84451159976579) (.empty)))) (.empty))) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 656647784903905) (.empty))) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 208225080785843) (.empty)))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 121026061487902)
  (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 1478812614379463)
  (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 33591278042368) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 51076817420628) (.empty)))) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  22497628633142) (.empty))) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  127088974343390) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 82429566890953) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.node (.node (.leaf 42785820295447) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  40855187857336) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 82743740851885) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 46668215886033) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 75092763550392) (.empty)))
  (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 153484760069205) (.empty)))) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  57118861080545) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  31418974391486) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 132988887043057) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 33512798761790) (.empty))) (.empty))) (.empty)) (.empty))))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 210622267943746) (.empty)))) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 19777924920877) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 95221621525178) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 46737398043056) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 143926108532676) (.empty)))) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 99066153291700)
  (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 274663680447341) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 26050515903520) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 131060978381031) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.leaf 78031424515451) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  103330101792968) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 29390896818128) (.empty)))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 70919341317817) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  902143216204180) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  200937839719950) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 30803928426919) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 217239607318605) (.empty))))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 24955481525568) (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  123385239852015) (.empty)))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 53074920341531) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  876218409413513) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 41362355046020) (.empty))))
  (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 174397548607050)
  (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 92706604500292) (.empty))) (.empty)))) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  395971448521644) (.empty)))) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 247682804131564)
  (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 90235552712692) (.empty))) (.empty)))) (.node (.empty) (.node (.node
  (.node (.node (.leaf 243771957571932) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 71315969670298) (.empty)))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 18819661533848) (.empty))) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 64940566900020) (.empty)))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 34623883336825) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 158944636756756) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 22755989721489) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 40681601872585) (.empty)))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 146707249882259)
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 32432153685405) (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  99331352865638) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 34643200916411) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.node (.node (.leaf 31370288552046) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  47328791723106) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 19514622828940) (.empty)))
  (.empty))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 56610903046821) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 60761732942752) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node
  (.leaf 267242499902278) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 35523615226463) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 90332608211177)
  (.empty)))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 72023921926664) (.empty))) (.empty))) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 364286740074338) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 23810111517066) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.node (.leaf 102267855985952) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 107868937778218) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 18944798116405) (.empty)))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 155744185360645) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  113710837020192) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  60573889692148) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 49297066714211) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 60350414189855) (.empty))))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 23255374055296) (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  236327735898620) (.empty)))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 40330540121450) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  153695171571948) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 79117235536621) (.empty))))
  (.empty))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 43218596378904) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 25496117958638) (.empty))) (.empty)))) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 49447888889930)
  (.empty)))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 114847001526068) (.empty))) (.empty))) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 1403843596137353) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 37506037416556) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.node (.leaf 183041209956308) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 31574760959912) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 35876865859882) (.empty)))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 214748333693729) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  64040293339760) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf
  38717767141408) (.empty)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 26205464311153) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.leaf 46894803883576) (.empty))))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 80220599649480) (.empty))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  88730031589590) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 160671522142406) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.node (.node (.leaf 95960592914318) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  96477319629359) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 54400971700416) (.empty))))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  25524174765526) (.empty))) (.empty))) (.empty)) (.empty))))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  74235950037290) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 19717867264887) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.node (.node (.leaf 56795059914968) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  27061771966337) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 47053214848083) (.empty)))) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 34925031837262) (.empty))) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 223518870016536) (.empty)))) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 95547770316166) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.leaf 55421505053065) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.leaf 244397628378331) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 44265048712217) (.empty)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 16462245886890) (.empty))) (.empty))) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 164635518389806) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 147256512356768) (.empty))) (.empty))))
  (.node (.empty) (.node (.node (.node (.node (.leaf 149854721436404) (.empty)) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 25700112672773) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 361298039219589) (.empty)))) (.empty))) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 63696683430399) (.empty)))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.leaf 144989341057030) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 92471432648818) (.empty)))) (.empty))) (.empty)) (.empty))))))))

end Papers.arxiv_2110_07264
