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
# Precomputed sparse incoming-weight trees (block 5) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree25Val`. -/
def subTree25Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 134345674593876) (.empty))))))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 39695214250027) (.empty))))))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12545555569254) (.empty))) (.node (.empty) (.node (.leaf 38765342776851) (.empty))))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 16871751452370) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 73550806796658) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 334731066239736) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 53847179970044) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 241917521759832) (.empty))) (.empty)))) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 19116549614668) (.empty))) (.node (.empty) (.node (.leaf 72122660295545)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 506740995214758)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 43810892255926)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 19048363635428)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 18251027535539) (.empty))) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 375587450790198) (.empty))) (.node (.empty) (.node (.leaf 57988527713636)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 25994476987556)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 24956858031636) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 13873069832989) (.empty))) (.node (.empty) (.node (.leaf 121308603948543)
  (.empty)))))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 102638509874828) (.empty)))))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  97186067950725) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 26506540383007) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 33512113136409) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 41401452378595) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 53583078179058) (.empty)))
  (.node (.empty) (.node (.leaf 101921719656947) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 36511030042148) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  107294729373327) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 84016355759042) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 43498540439106) (.empty))) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 26704829858510)
  (.empty))) (.node (.empty) (.node (.leaf 35896368382828) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 72945913198394) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 50215699967466) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 59962498768774) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 78664359553217) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 61201715611112) (.empty))) (.empty)))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 249826057891413) (.empty))))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 56457747486195) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 70912527828794) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 24385981648043) (.empty))) (.node (.empty) (.node
  (.leaf 44438397448501) (.empty)))))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  441687777833187) (.empty))))))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 16708743698869) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 28159918164009)
  (.empty))))))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 60640625398702) (.empty))) (.node (.empty) (.node
  (.leaf 30318973193733) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  30976247079932) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 66231727479600) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  29265890174900) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 79803587531508) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  19452333981920) (.empty))) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 23840836325276) (.empty)))
  (.node (.empty) (.node (.leaf 110615139412860) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 116533292892022) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 640147703363048) (.empty))))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 17981737939659) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  358465343882762) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 15787061012551) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  74248771461846) (.empty))))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 44701898241990) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 20110717088458) (.empty))) (.node (.empty) (.node (.leaf 39052347405866) (.empty))))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 78151703435660) (.empty))))))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 93067714316946) (.empty))))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 27663454003715) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  32719475140394) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 86697470831554) (.empty))) (.node
  (.empty) (.node (.leaf 58814891179106) (.empty))))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 32496053985100) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  487172752852700) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 21571278198082) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 13122784371963) (.empty))) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22674984585533)
  (.empty))) (.node (.empty) (.node (.leaf 43423966925705) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 81341885866798) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  109153688882004) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 21363943320084) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 26766930989205) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 47831955988477) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 21292221064900) (.empty))) (.empty)))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 46864565199800) (.empty))))))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 12187713167660) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 91946326389136) (.empty)))))) (.empty))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 612757591784342) (.empty))))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 75401135147702)
  (.empty))))))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 29339326054431) (.empty))) (.node (.empty) (.node
  (.leaf 23379459535797) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  58932561268457) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 31041998060369) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  77902738335804) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 25751288433441) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  46016252911611) (.empty))) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 15240379133355) (.empty)))
  (.node (.empty) (.node (.leaf 38377260709070) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 84465004631985) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 107205413360176) (.empty))))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 23356239966150) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  20956584944698) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 37305301311706)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 46786468247659)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 77434976676014) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 37023488728461) (.empty))) (.node (.empty) (.node (.leaf 83688532496214)
  (.empty)))))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 53845324490792) (.empty)))))))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 59918544018393) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 29910919704531) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 30378410870462) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 38314217699714) (.empty)))
  (.node (.empty) (.node (.leaf 32694875548206) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 109689170068698) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  78537386677555) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 44486562071910) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  29922877162190) (.empty))) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 16166685237074) (.empty)))
  (.node (.empty) (.node (.leaf 24763359958659) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 34464716049500) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 102700654096154) (.empty))))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 41232227746039) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  34692858894844) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 39816693392445) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  141257206960008) (.empty))))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 190127769358787) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 76813390630715) (.empty))) (.node (.empty) (.node (.leaf 136443797933583)
  (.empty)))))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 83232426367871)
  (.empty))))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 33332661220616) (.empty))))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 105406487818240) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 139801470655527) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  25424377824655) (.empty))) (.node (.empty) (.node (.leaf 53182653368576) (.empty))))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 22007465972359) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 47909636769585) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 54749520907733) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 29882295438325) (.empty))) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 80203056878056)
  (.empty))) (.node (.empty) (.node (.leaf 66246403459464) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 52120505180290) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 147088810942490) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.leaf 40904944249206) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 57122059764315) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 32586121773000) (.empty))) (.empty)))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 54141166217801) (.empty))))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.leaf 41385479757636) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 21838415141186) (.empty))) (.node (.empty) (.node (.leaf 60464152166204)
  (.empty)))))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 34501018043843) (.empty))) (.node (.empty)
  (.node (.leaf 34999051007305) (.empty))))))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 66333297195297)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 50954975499509)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 56589396665996) (.empty))) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 62239288373904) (.empty))) (.node (.empty) (.node (.leaf 28189632767209)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 20710897235472)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 28577805579631) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 17071594110495) (.empty))) (.node (.empty) (.node (.leaf 20818949750238)
  (.empty)))))) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 43192098754235) (.empty))) (.node (.empty) (.node
  (.leaf 136313913033422) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  39598672092228) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.leaf 35428799179021) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  63564656636997) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22481761168890) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  56518608811808) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 41717861520300)
  (.empty))))))) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 98972482440031) (.empty))))))
  (.empty)))))))))

/-- Certificate definition `subTree26Val`. -/
def subTree26Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 60122351318674) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 45509201890908) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 204286417357348) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 112126584656480) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 54822167144910) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 80123177578206) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  211972988802196) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 84951223791179) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 79258552351211)
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  106084304063999) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 398250103073901)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 263694629220288)
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf 201317875828563) (.empty)))
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 34608800713085) (.empty))))))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 19179980502749) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 127722962677134)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 44733523202958)
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf 1980370097764711) (.empty)))
  (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 23247745663239) (.empty)) (.empty)) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 81559969381434) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  2539839685814930) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf
  33265737784746) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 300791290092400) (.empty)))))))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 48130614684600) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 44012497149186) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 89317909925077) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 100139153400436) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 67748921861115) (.empty))))))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  47555264941224) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 287716478087121)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 214237222028218)
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf 63163061002510) (.empty)))
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 81280659180673) (.empty))))))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 38860909338618) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 221748973737350)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 85024764673931)
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf 161078871674772) (.empty)))
  (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 53324399302372) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 64226750460294) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 145788042382604) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 76023016342948) (.empty))) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 99438261894248) (.empty))))))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 39248131794553) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 1284100226239712) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  63424080738067) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  79988472228196) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 146709463069564) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  262074186634466) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 35341059892607)
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  230353575985440) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 52563828788895) (.empty)) (.empty))
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 3310766507947784) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 204529981212232) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.leaf 57224012532584) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  42013171418110) (.empty))))))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 23415090690733) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 280432885819514) (.empty))))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.leaf 59427835276929) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.leaf 270553689844505) (.empty))) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 132242002783152)
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  111855130378550) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 84277008787509)
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  150985182615802) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 111519996574346)
  (.empty))))))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 83715297075113) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 108268107203932)
  (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 142893411483876) (.empty))))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 198452808917740) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 28480306631630) (.empty)) (.empty)) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 159815074117618) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 351967758386207) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf
  44119731679464) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 101516480197501) (.empty)))))))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 42946737083337) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  338072281342635) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  76818034031510) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf
  156653066712178) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 134097924273514)
  (.empty))))))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 1558330444543833) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 52998839085502) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 43226465961637) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 59815863542914) (.empty))) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 100716081765133) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.leaf 304898793533886) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 122722976793437) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  197125734996208) (.empty))) (.empty)))) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 25987192646023) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 168459340138965) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  103158604887660) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  49353455533232) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 115274254798391) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 52537412453945)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 53757108326048) (.empty)))))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 52372323676656)
  (.empty))) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 140819490478180) (.empty)) (.empty)) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 453483601392778) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  94636122971042) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf
  116473835325925) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 44664251217080)
  (.empty))))))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 21723380441206) (.empty))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 253703939890726) (.empty))))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.leaf 39351509762432) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.leaf 231869579916369) (.empty))) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 44517504606720) (.empty))
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 178498460804433) (.empty))))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 57212750980918) (.empty))) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 77440746267710) (.empty))))))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 24627611273233) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 85957481000202) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  388722944940072) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  54886179695040) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  96307567957914) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 313474497636028)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 169592299660124)
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf 169684236283647) (.empty)))
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 66933574974065) (.empty))))))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 29206905723437) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 122090204773076)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 47384124831586)
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf 67571136100132) (.empty)))
  (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 188202820756281) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.leaf 27173337239665) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 71846802143311) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 32463274866902) (.empty))) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 51117295403369) (.empty))))))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 20167849798283) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 154394559673799) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  55588254629474) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  43242369238308) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  39960545038599) (.empty))))))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 35512514953611) (.empty)) (.empty)) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 2419732763252818) (.empty))))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 89545913163451) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf
  35367110674370) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 141587019892744) (.empty)))))))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 78769167711373) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  116179381059418) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  229066137130202) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf
  128005365106962) (.empty))) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 104951584975559) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 33079808867709)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 226924143666026) (.empty)))))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 41395672863269)
  (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 58100066301810) (.empty))))))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 36855452565568) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  70386696282220) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf
  76773760020325) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  26321020233618) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 200824226540518)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 305006534981364)
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf 29354366823387) (.empty)))
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 333112014449086) (.empty))))))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 115076075022323) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 262528552906322)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 155922588235273)
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.leaf 71734972515339) (.empty)))
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 67756640187397) (.empty))))))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  202490211585884) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.leaf 34999055409575) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  79298010483582) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 36961881941934) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 61754446936418)
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.leaf 69729768974953)
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 96263284853094) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.leaf 39167501122145) (.empty)))
  (.empty)))) (.empty)))))))))

/-- Certificate definition `subTree27Val`. -/
def subTree27Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 27593045437474) (.empty)) (.empty)) (.empty))))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  35548741147085) (.empty)))))))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 22494309349947) (.empty))) (.empty)) (.empty))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 58697360309615) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 48789173636393) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 26445374621748)
  (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 25171232243988) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 21101562507302) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  37262767319457) (.empty))))))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 29152193074930) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 88468417342870) (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 54161681187476) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 30880835686531)
  (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 23409901478312) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 37301173418329) (.empty)))))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 24094064537151) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 17832099676910) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  27787489254703) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 45534236465334) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 50205517919669)
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  37649770951759) (.empty)) (.empty)) (.empty)))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  24802574353983) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 43747473487105) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  24331859718858) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 19838054828683) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 27855702755264) (.empty))) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 19503901399990) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 16862172710494)
  (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 31242665936362) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 49962935449223) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  25436633616596) (.empty))))))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 23614260182266) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 28507898105324) (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 59859708332998) (.empty)) (.empty))
  (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  26236933544448) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 58948996463455) (.empty))))))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 20341655645928)
  (.empty))) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 32849551655861) (.empty)) (.empty))
  (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  20284594899020) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 56162533815232) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 24118742412793) (.empty)) (.empty)) (.empty))))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 34831990122641) (.empty)) (.empty)) (.empty))))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  20114689506537) (.empty)))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 48251628234894) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 28635627015985)
  (.empty))) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 15659225883035) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  38333282122660) (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 16564344560326) (.empty)) (.empty)) (.empty))))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 16464739583070)
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 71227107045296) (.empty))))))) (.empty))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 15697310525898) (.empty))
  (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 42638785522467) (.empty)))))))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 60185278268366) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 166254391623987)
  (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 15665652638776) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 42284589340694) (.empty)))))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 13907609434958) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 47469849264106) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  41243932393306) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 25550768892823) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 71178143736769)
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  51661244245978) (.empty)) (.empty)) (.empty)))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  16916970792378) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 25532136324741) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  30569190969694) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 42112512615129) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 34935520678484) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  47014855680442) (.empty))))))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 12996232036734) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 90539747234599)
  (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 18626895526231) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 50652191285949) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  39197195113639) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 203959670231114) (.empty)) (.empty)) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  18885241791785) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 21936610413532) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  19670938971850) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 13886069640247) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 175246563367429)
  (.empty))))))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 28407516858705) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 40970442281773) (.empty)))
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 36056353555334) (.empty)))))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 34747182317355) (.empty))
  (.empty)) (.empty)))) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 15049351886696) (.empty))
  (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 15577236158548) (.empty)))))))) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 38873859182164) (.empty))) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 14043381666011) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 87795637687769)
  (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 11079784325857) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 11762902915686) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  41263069470561) (.empty))))))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 10947488584010) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 210758030249442) (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 38379703299931) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 38978914822317)
  (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 12066597481538) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 69409131344414) (.empty)))))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 21464776901647) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 25132669785977) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  136618146788593) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 91052406786669) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 26273034490428)
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  33701500575627) (.empty)) (.empty)) (.empty)))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  12832596631889) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 23586156054498) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  27609075412048) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 14394888662970) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 14545141578608) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  167838048696477) (.empty))))))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 8557261324423) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 26742249243840)
  (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 28317291240537) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 136529543334539) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 19266019076734) (.empty))))))) (.empty))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 13356356642292) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 43243299896466) (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 17623963031679) (.empty)) (.empty))
  (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  9840993151561) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 250151632226826) (.empty))))))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 95387710817880)
  (.empty))) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 56936328782271) (.empty)) (.empty))
  (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  37778773898900) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 23669015701003) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 15822466903558) (.empty)) (.empty)) (.empty))))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 116817865092791) (.empty)) (.empty)) (.empty))))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  16445663971694) (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 45437283823636) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 12993670015231) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  48301353228631) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 11049618500975)
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 21353101813266) (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 11724591598367) (.empty)) (.empty))
  (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  14741215496181) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 22553305256527) (.empty))))))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  10360476540344) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 63649508696880) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  162097965461779) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 23784137567598) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 93040342203587)
  (.empty))))))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 10537203609869) (.empty))) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 74352005042084) (.empty))))))))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 17216364159241) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 23032051743926) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 302699518932386)
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  17583932061214) (.empty)) (.empty)) (.empty)))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  26062459720780) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 28411752444900) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  108519123047499) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 27457852369371) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 115444062181200) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 83774733722628) (.empty))))))) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 9044041485533) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  29811111815683) (.empty)))))))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 14320632174490) (.empty)) (.empty)) (.empty))))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 32121488987808)
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 77056814519564) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 47835545530258) (.empty)) (.empty)) (.empty)))) (.empty)))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  16946745173367) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 50693539446147) (.empty)))))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  14047975356966) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 9295413309467) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 52144765429358)
  (.empty))))))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 12323702995050) (.empty))) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 52021516053196) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 47681401366446) (.empty)) (.empty)) (.empty))))
  (.empty)))))))))

/-- Certificate definition `subTree28Val`. -/
def subTree28Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 26958844517842) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 74564088015035) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 41472231034475) (.empty))))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 41124989291526) (.empty))))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 22753685738200)
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 60570960484565) (.empty))) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  16143192732841) (.empty))) (.empty)) (.node (.node (.node (.leaf 19694008890037) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 73818410144564) (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 13991790517604) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 34696429467527)
  (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 11394797204907) (.empty))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  9637895152740) (.empty))) (.empty)) (.node (.node (.node (.leaf 17409229647740) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 86821684888783) (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 44191054281773) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 57976124285754)
  (.empty)))))))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 14254321364301) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 11707508142538) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  17410097544848) (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 35832956919037) (.empty))) (.empty)) (.empty))) (.empty))))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 43092753645624) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 34630436230595) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 20402589007828)
  (.empty))))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 275212182446348) (.empty)))))))) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  32250761154231) (.empty))) (.empty)) (.node (.node (.node (.leaf 9123889202518) (.empty))
  (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 11436658897968) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 16393090378498) (.empty))))))))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  17254873282749) (.empty))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  7499886346908) (.empty))) (.empty)) (.node (.node (.node (.leaf 39662176201986) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 633962686878131) (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 21104637333187) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 40633932442684)
  (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 9336062010762) (.empty))) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  31124312299948) (.empty)))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 36467818407510) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 28133726787382) (.empty))) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 20505693120353) (.empty)))))))) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 13795863506871) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 16205025830223) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  35964741267521) (.empty))))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 65892326021379) (.empty)))))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 32125611533312) (.empty)))
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 25921222582223) (.empty))) (.empty)) (.node
  (.node (.node (.leaf 16002613681554) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 4366220528912) (.empty))))))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  81034971274825) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 23777734050496) (.empty)))))))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 38387458115484) (.empty))) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 18357325658163) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 26807210389676) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 32043862765784) (.empty))))))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 22043256618166)
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 29091470076180) (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 18001341893353) (.empty))) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 212125960786686) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 9121070315280) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 41443337015163) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 2990677842164) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 23557745841500) (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 58504924489183) (.empty))) (.empty)) (.empty))) (.empty)))))))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 249024345849048) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 34211984562048) (.empty))) (.empty)) (.node
  (.node (.node (.leaf 11159140407526) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 16692359097890) (.empty))))))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  72128747028711) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 46797210572159) (.empty)))))))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 2455315570748) (.empty))) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 21784934700978) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 22319096043045) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 21995573246860) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  32967934676700) (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 17960752011465) (.empty))) (.empty)) (.empty))) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 13132924487443) (.empty))) (.empty)) (.node (.node (.node (.leaf 31688552756127)
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 30691518568157) (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 47318758852086) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 28414321560737)
  (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 65815931703622) (.empty))) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 27268817563379) (.empty)))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 11730750091686) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 13216995722457) (.empty))) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 38151417025456) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 61189300686169)
  (.empty)))))))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 20293621992324) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  23673847273496) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 27726537466532) (.empty))))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  89328939343176) (.empty)))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 15063893883475) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 10107124326629) (.empty))) (.empty)) (.node (.node (.node (.leaf 27514559816602)
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 31045792684284) (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 28438861459812) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 109145347898729)
  (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 20022058283386) (.empty))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  9705642407581) (.empty))) (.empty)) (.node (.node (.node (.leaf 39446169795626) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 64128183046748) (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 59744506974553) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 20020667887568)
  (.empty)))))))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 7197009387215) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 13882823446744) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  10796678910760) (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 52932390810323) (.empty))) (.empty)) (.empty))) (.empty))))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 58010547933298) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 10563928113079) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 19792320085147)
  (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 439465200921786) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 58416495533946) (.empty)))))))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 17434374480718) (.empty)))
  (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 11090091297228) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 8000129073035) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 13546621167835) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 25597664261358) (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 31370618948244) (.empty))) (.empty)) (.empty))) (.empty))))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 6015970947692) (.empty))) (.empty)) (.node (.node (.node (.leaf
  186315233983009) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 93893797223190) (.empty))))))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 50755572896012) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  50835347226249) (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 15473395888976) (.empty))) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 62789970123072) (.empty)))))))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 34649778357608) (.empty))) (.empty)) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 15730897572911) (.empty)))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 17263633993809) (.empty))))))))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 40742787508217) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 19373282265989) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 68872923269933) (.empty))))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 382565384445996) (.empty))))))))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 151760000999204) (.empty))) (.empty)) (.node (.node (.node (.leaf
  7325899113408) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 18982404427255) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  12950741615483) (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 41678634163672) (.empty))) (.empty)) (.empty))) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 6573811740823) (.empty))) (.empty)) (.node (.node (.node (.leaf 13591230579121)
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 104506014652137) (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 38269845026186) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 18219960691987)
  (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 11066299178215) (.empty))) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 21276100822305) (.empty)))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 49367014708888) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 8609509459801) (.empty))) (.empty))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 21242428865834) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 13443072370721) (.empty)))))))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 356542205668758)
  (.empty))) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 11443407378862)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 8810821342534) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 32134091854181)
  (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 64753602079642) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 39437771872660) (.empty)))))))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 32056759660776) (.empty))) (.empty)) (.node (.node (.node (.leaf 11786323205582)
  (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 11801244557986)
  (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 48470310223956) (.empty))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  22584072506324) (.empty))) (.empty)) (.node (.node (.node (.leaf 12353812056514) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 55588207483606) (.empty))))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 24684836285398) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 15518324544780)
  (.empty)))))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 23073892720744) (.empty))) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 58103199038062) (.empty)))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 17181447230955) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 19223453439055) (.empty))) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 17836194875133) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 118355820352444)
  (.empty)))))))) (.empty)))))))

/-- Certificate definition `subTree29Val`. -/
def subTree29Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 14120147362216)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  5949789526200) (.empty))) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 7171666103376) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 15629157945908) (.empty)))))))))) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 43165856098732) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 8134373689254)
  (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 50281803167312) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 9769255756366) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  41219181367657) (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 20152742350523)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 38409884609415) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 10635981658536) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  10213393455207) (.empty))) (.empty)) (.node (.node (.node (.leaf 39876082122822) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 25627283210453) (.empty)))))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 33114173828530)
  (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 9070432550117) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 33019451527077) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 12424559797568) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 44601435681241) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 35281913154046) (.empty)))))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 13025891927031)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 10902315466782) (.empty))) (.empty)) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  13469298861534) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 10257409768875) (.empty))) (.empty)) (.node (.node (.node (.leaf
  14160293953796) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 13697992503209) (.empty)))))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 18121978205888) (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 19773563241232) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 16149114259592) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 24217114144405) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 185135132666480) (.empty))))))))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 20213029062650) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 23196062473638) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 19434111814107)
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 33741888997090) (.empty)))))))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 13153954980529) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  18896722892334) (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 11469396099454) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 11728524968376) (.empty))) (.empty)) (.node
  (.node (.node (.leaf 12476734016850) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  25561420236751) (.empty))))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 70195782020382)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 7728532856022) (.empty))) (.empty)) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  46576286398445) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 13683336641728) (.empty))) (.empty)) (.node (.node (.node (.leaf
  8224225138106) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 28696460703387) (.empty)))))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 11085124538604) (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 32329505485880) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 8592102530709) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 34206852933526) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 15764822257665) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 35752762861625)
  (.empty))))))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 18914864730617) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 6991876396651) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 20711413836162) (.empty)))))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 58891968136266)
  (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 21862835321376) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 5332462307409) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 7594096738544) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 22599717560998)
  (.empty)))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 28677061801253)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 25698312784314) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 6237474066551) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 6430396785428) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 19299445143822) (.empty)))))))))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 29055512623595) (.empty))))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 16155707138742) (.empty))) (.empty)) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 5803142547723) (.empty)))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 57764963032479) (.empty))))))))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  29405605710376) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 13138363080187) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 37876191873577)
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 10314139368488) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 23277016629730) (.empty)))))))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  9327656501233) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 20839375556056) (.empty))))))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 39540024217182) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  6831478333742) (.empty))) (.empty)) (.node (.node (.node (.leaf 16611720897921) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 38918007913859) (.empty)))))))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 23766828281318)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 12335139617263)
  (.empty))) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 52716493537619) (.empty))) (.empty)) (.node
  (.node (.node (.leaf 14117364765026) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 10311044454320) (.empty)))))))))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  198891548989557) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 15641342743317) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 16724602224984)
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 22850637152570) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 27568480810832) (.empty))))))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 11331360349601)
  (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 8592838686084) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 32116936198311) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 12795939526584) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 12080287674514)
  (.empty)))))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 93186965406805) (.empty))))))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 7940101060065)
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 8976426837252) (.empty))) (.empty)) (.node (.node (.node (.leaf 19927185950848)
  (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 48755922281898)
  (.empty)))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 16101288317784)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  46927696664787) (.empty))) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 13446135534440) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  8271742114338) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 10537091718280) (.empty)))))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 56839092369965) (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 27352852477893) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 8785244133436) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 125434237138187) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 356779327950492) (.empty))))))))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  43437719003646) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 22926866512764) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 14832318901729)
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 28040585812838) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 14399564912003) (.empty)))))))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  17478556332182) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 12182955746728) (.empty))))))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 13371432304439) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  20819779993784) (.empty))) (.empty)) (.node (.node (.node (.leaf 22688626543561) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 77505646312116) (.empty))))))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  20359541136500)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 14521241950643) (.empty)))
  (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 15737338763302) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 18727382556795) (.empty))) (.empty))
  (.node (.node (.node (.leaf 25010407718117) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 21883803710740) (.empty))))))))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 18234078932914) (.empty))))))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 12676880270078) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  23375141845619) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 50503698515862) (.empty)) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 27437491680029)
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 40404333328104) (.empty))))))))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 105107752475436) (.empty)))
  (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 32113514950163) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 10582866408238) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 36724109168957)
  (.empty)))))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 56583209062328) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 15980064279783) (.empty)))))))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 11430866060939)
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 6849994626548) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  52528473288921) (.empty)))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 68437329757574)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 9317978737818) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 16427766092403) (.empty))) (.empty))
  (.node (.node (.node (.leaf 10840577342121) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 82889322121591) (.empty))))))))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 24278749892396) (.empty))))))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 7330558206329) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  10611754419645) (.empty))) (.empty)) (.node (.node (.node (.leaf 39007487927126) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 13188691208940) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 77202618019060)
  (.empty))))))))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 14331595869340) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 19019720866635) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 232426171224054) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 18740841210537) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 15183966064892)
  (.empty)))))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 14887583494585) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 9474154581661) (.empty)))))))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  11740098131026) (.empty))) (.empty)) (.node (.node (.node (.leaf 63757577891264) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 20332200133824) (.empty))))))))))))))

end Papers.arxiv_2110_07264
