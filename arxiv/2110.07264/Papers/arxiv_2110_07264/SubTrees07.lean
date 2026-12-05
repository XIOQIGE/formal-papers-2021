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
# Precomputed sparse incoming-weight trees (block 7) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree35Val`. -/
def subTree35Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 64914976518577) (.empty))) (.empty)) (.empty)))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 50775478234790))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 44204715403266)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 76289799246994) (.empty))
  (.empty)) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 93414573393202) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 37809283835610) (.empty))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 44314236130832)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.leaf
  82253449045593) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 32086778327122)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  105282866782694)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 55591626309439)
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 27011459358649) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 19034714338449) (.empty))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 23454714978638)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 29770133857440)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  29038949711946) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 21399767828564) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  31918849465471) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 48883297198040) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 1083678940376390)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 24596989315736) (.empty)))
  (.empty)) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 90695683285725) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 91783303861477) (.empty)))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 27051975499946)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 39349807800698))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 790984493532392) (.empty)) (.empty)) (.empty)))) (.empty))) (.empty))) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 69850184029736)
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 43376911274895) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 18441686621334) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.leaf 28514680579216) (.empty))) (.empty)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  145639109496945)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  35552712553998) (.empty))) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 32206998299990) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  15602102706763) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 50893839141233) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.leaf 62081669898069) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 33499686388704)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 68880637325606)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 41951138374445) (.empty))
  (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 56593080071165)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 107252427667607) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.leaf 79697038931571)
  (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 81917900658058)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  683244684286049) (.empty))) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  68335540660090) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 82575520329330)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  44202254219072)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 129862257701220) (.empty)) (.empty)) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  111955723429497) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 29296269011942) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 84877776997807) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 48239066994811) (.empty))) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 81136453370706)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.leaf 111831751357906) (.empty))) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 18608895375145)
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 20268751317097) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 143745000840799) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.leaf 30323881005317) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 47997556518512))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 42860755499262)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 77075621453084) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.empty) (.leaf 39134033563364)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 28435360253636) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.leaf 21491847446344) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 140136457614034)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 24363483285992) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 24095723208066) (.empty))) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 68728280827811) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 133935278950285)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 78521856278499))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 34162579732007) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 122313823894694)
  (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 23972382235138) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.leaf 16447229460433) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 142145834920267)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 54821467143828) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 72506320134674) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  34556680790670) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 99273058095600) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 26957343929873)) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.leaf 59993587063390)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 131753330059582) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 121984941312829)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 79724448437893) (.empty)) (.empty))
  (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 46969670902948)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  111506650523361) (.empty))) (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  28603261764382) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 144971079769418)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  25377227950750)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 58876794949906) (.empty)) (.empty)) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  649300277277424) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 15799593766283) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 23561174645118) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 27689196632597) (.empty))) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 46043395327102)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  18182554931737) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 74318089316387) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 15965812879804) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  27671959435205)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 25378310546154)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 22243863540972) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 18436137635968) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.leaf 24852236727289)
  (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 985339656491452)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 32169436772701) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 48188692131969) (.empty))) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 36305902736509) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 47614485968587)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 25407680190625))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 95687811042227) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 26748158005486) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  15875197120342) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 13915222426698) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 108298041999713)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 72694568263152) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 27254566192073) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  21818916653651) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 29887183664188) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 61582192744677)) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.leaf 32056114149655)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 26801902757470) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 178162213444691)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 36762244653104) (.empty)) (.empty))
  (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 108366868852868)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  88380373971198) (.empty))) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  31376205744492) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 41921001724023)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  21835209887132)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 103364231423117) (.empty)) (.empty)) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  33720258043176) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 18505716967326) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 32194217081092) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 63947312773899) (.empty))) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 50195860439158)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.leaf 22647536095552) (.empty))) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 15749031483406)
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 13451212105444) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 31499897941258) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.leaf 85147017020096) (.empty))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 116754786066049)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 194677556497593)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 40652944588314) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.empty) (.leaf 36350894625821)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 56799848151534) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.leaf 28273036766084) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 169731652999524)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 28274562096470) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 15630133517063) (.empty))) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 19800116361453) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 36139511484286)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 47282988921888))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 17959454077083) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  87959402887612) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 16033867257212) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 176770380241368)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 31337690388824) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 20047747217851) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  18604770591690) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 572513585316136) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 51102661798578)) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.leaf 115083162256654)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  33066606887545)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 33573029282153) (.empty)) (.empty)) (.empty)))) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  105913602847839)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 50188383694773) (.empty))) (.empty))
  (.empty))) (.empty)))))))))

/-- Certificate definition `subTree36Val`. -/
def subTree36Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 12627258995990) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 55663014208595)) (.node (.leaf
  17032988819643) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 19086501344172) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  11181044396997) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 55980770446415)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 61455609461355) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 12605240888982) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  41011800669115)) (.node (.leaf 55332778767490) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 14301179164311) (.empty))
  (.empty)) (.empty))))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 28961238500482) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 9231577513296) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 18576609521752)) (.node (.leaf 42139836696781) (.empty))) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 51446484288714)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 46656190382446)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 39269335130264)) (.node (.leaf 25901184475704)
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 10474526161725) (.empty)) (.empty)) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  32026902493245)) (.node (.leaf 27238419299115) (.empty))) (.empty)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  12163785930437) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 9367524890365) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 34027594015156))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 117876480599110)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 23878404980061) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 23023492179946) (.empty))) (.empty))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  22340239898255)) (.node (.leaf 115147721587562) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 11830055214268) (.empty))
  (.empty)) (.empty))))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 128373315404500) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 10410088445636)
  (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 24597240530186)) (.node (.leaf 21492109091637) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  26242748657599) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 30560994718980) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  32565657204120)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 99041404411402)) (.node
  (.leaf 10876702725707) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 10587105860153) (.empty)) (.empty))
  (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 16721006906547) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 35810482172427)) (.node
  (.leaf 121983120516628) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 14946419514742) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  8597573353776) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 51421923628302)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 45959271293745)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 21437937598557) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 13056622194843) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.leaf 27925087425826)) (.node (.leaf
  16324903823077) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 35152024076331) (.empty)) (.empty)) (.empty))))))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  14912968303478) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 70400214940076) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 43273944977699))
  (.node (.leaf 43906342701260) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 38444694237805) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 20185079124248)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  18083230480580)) (.node (.leaf 11948344031341) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 22138105211235) (.empty))
  (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 51023140971688)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  13355719007019) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 19545739226943) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 31461779986704))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 28111040655096)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 48634994751788) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 33730621252953) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  27319317502050)) (.node (.leaf 13368113529713) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 80134754146672) (.empty))
  (.empty)) (.empty))))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 18177881904254) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 30852368439413) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 92347276805546)) (.node (.leaf 19269990892567) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  14841563194388) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 136368339344170) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 14823558035891)
  (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 38273444875100)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  19835257165045)) (.node (.leaf 13345763988934) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 9719414118112) (.empty))
  (.empty)) (.empty)))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 19835412923692) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  106892032236183)) (.node (.leaf 59784823579953) (.empty))) (.empty)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  22834682845430) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 18914529570518) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 256369502302671))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 71497924100540)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 47129295263972) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 20575556164275) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  62482125892991)) (.node (.leaf 30691460530571) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 34203683895299) (.empty))
  (.empty)) (.empty))))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 18655428913193) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 16829274446412) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 15528445704338)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 176661383975570) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 17352737325992)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  22193009828222)) (.node (.leaf 33602318198382) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 13719442856075) (.empty))
  (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 70088564500238)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  19583124603994) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 26156321716915) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 49990263164557))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 36075284641679)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 70830759992184) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 31092838351836) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  51541196017594)) (.node (.leaf 24466917220546) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 24586134386674) (.empty))
  (.empty)) (.empty))))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 41342992081127) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 17398270075574) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 29113332140472)) (.node (.leaf 30785082494248) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  39374920247893) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 47222942825095) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 55790885830746)
  (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 57518394472171)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  33767963108885)) (.node (.leaf 23575777194426) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 16259574848674) (.empty))
  (.empty)) (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 62791503146666) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 73383427852416))
  (.node (.leaf 42208785753858) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 26384962069469) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  14409051917572) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 20899755217848)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 206172412763383)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 34249918926536) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 34556775747063) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.leaf 43243325835224)) (.node (.leaf
  37165168809575) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 19821966489661) (.empty)) (.empty)) (.empty))))))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  27312509442040) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 21585065476143) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 23835681587563))
  (.node (.leaf 63856167559404) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 35295116818656) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 15385192427052)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  28281414749406)) (.node (.leaf 17510147524246) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 29551624478372) (.empty))
  (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 70304620414403)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  37532650907482) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 12099346448510) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 14273723373872))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 29047943762884)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 154959084317821) (.empty))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 92801031939534)) (.node
  (.leaf 16697581837976) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 19109177474894) (.empty)) (.empty)) (.empty)))))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  34106437941154) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 30222862339766) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 193981481099902))
  (.node (.leaf 42283309578414) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 23317141536734) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  67085867719766) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 17595511200092) (.empty))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 21684836726066))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.leaf 28995838083066)) (.node (.leaf
  20393239260430) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 21385360624678) (.empty)) (.empty)) (.empty))))))))))))

/-- Certificate definition `subTree37Val`. -/
def subTree37Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 106383523505193) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 179728905587598) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 33007581337546)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.leaf 120621753527304) (.empty)) (.empty))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  157644721232803) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 34858139299180)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 52092705546178)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.leaf 9404026897167) (.empty)) (.empty)) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 8322801588369)
  (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 721944979022124) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 83916500060133))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 11319123066322) (.empty)) (.empty)) (.empty))))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  45091011956868)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  21317866688821) (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 23505511783750) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 11124844220500) (.empty))) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 29547759619964)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.leaf 826916130244403) (.empty)) (.empty)) (.empty)))))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 9981740219924) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 25996870859984) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.leaf 29963067868702)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.leaf 12687194529176) (.empty)) (.empty))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  18715652929217) (.empty))) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 73910125082851)
  (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 35925489932893) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 96624534227723)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.leaf 36148581334734) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 36279638372670) (.empty))) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 30208686216828)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 18766646499499)
  (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 57040854193338)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.leaf 26455271117429) (.empty)) (.empty)) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 45211419002408)
  (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 52460341336967)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 21230546626317) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 25514382313367)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 51084532233405) (.empty))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 23146822258045) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 44733827616675))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 84549882342339)
  (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 31659626048143) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 70493145049253))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 41437605253376)
  (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 31600738222701) (.empty))) (.empty)) (.empty)) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 77882577677254) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 15042199494549)
  (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 30277693691156)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.leaf 32021217484571) (.empty)) (.empty)) (.empty)))))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 13707314682940) (.empty)))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 51423346899378)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.leaf 1139444203799289)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 35444282533240) (.empty))) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 259047072630400)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  17310166931191) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 29378680054992)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.leaf 96915622653773) (.empty)) (.empty)) (.empty))))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  18544199621986) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 21208534384166)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 141940066078411) (.empty))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 9221111283904) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 37627055885254)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 11299801880406) (.empty))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 24212155472022) (.empty))) (.empty)) (.empty)) (.empty)))))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  124683899243222) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 10460840968351) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 50989960382472)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.leaf 27615013741176) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 9921649966948) (.empty))) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 37657100448208)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 15289628506780)
  (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 166400370547462)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.leaf 21194999460030) (.empty)) (.empty)) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 85658818149762)
  (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 59264947658702)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 118438289325255)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.leaf 40235589138443) (.empty)) (.empty)) (.empty)))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  24712140016838)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  88464227962912) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 13224605609377) (.empty))) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  13020601849866)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  15618877669480) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 27985676665286) (.empty))) (.empty)) (.empty))
  (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 36124395716315) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 36554571331544) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.leaf 19485723808305)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.leaf 63573285444123) (.empty)) (.empty))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  34896285078323) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 21521913974161)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 156038862628384)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.leaf 36904650191306) (.empty)) (.empty)) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 22488616799215)
  (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 527245312077738)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 31299995001555) (.empty)) (.empty)) (.empty))))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 89351060731696))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 37302206360139)
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 50590722675901) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 32688840654488) (.empty))) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 16080532210674)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.leaf 112131220719993) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 12087220900327) (.empty))) (.empty))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  350621564210299) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 35533392950029)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.leaf 14926796994213) (.empty)) (.empty)) (.empty))))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  15963570600087) (.empty))) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 56419567400144)
  (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 23214721037615) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 142530427038367)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.leaf 100747727897873) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 21157336646051) (.empty))) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 18073219812749)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 16006307353159)
  (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 121861897016951)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.leaf 20797566844528) (.empty)) (.empty)) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 23936997443570)
  (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 39258628995538)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 67861514808471) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 52297138473260)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 21526509282409) (.empty))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 76326000126793) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 16143016247915))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 37409354433264)
  (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 21410454437268) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 51311767091669))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 27407652142698)
  (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 18336205344709) (.empty))) (.empty)) (.empty)) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 32779085690156) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 24320827314778)
  (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 25781926689225)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.leaf 20931703950860) (.empty)) (.empty)) (.empty)))))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 23997416895172) (.empty)))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 53303363325236)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  60077738317240) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 195535546482569)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 87222230989032) (.empty))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 18975593906966) (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  57162346260761)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 18123751599384) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 29947735228425)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.leaf 27124275892414) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 18246020858411) (.empty))) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 34192536347592)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.leaf 64583791007871) (.empty)) (.empty)) (.empty)))))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 20453829840087) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 133767414651350)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.leaf 24053889978262) (.empty)) (.empty)) (.empty)))))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 88165360280869) (.empty)))
  (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 97991109907636) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 39213994454692))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 13702487968937) (.empty)) (.empty)) (.empty))))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  38875423607755)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  18193065034323) (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 317426032728631) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 13112690005365) (.empty))) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 123896392056078)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 27620523042632)
  (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 56165688810389) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 56230616428889)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.leaf 37344473084258) (.empty)) (.empty))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  32799178915529) (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 22343580898374))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.leaf 90204608013419)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.leaf 25489457212665) (.empty)) (.empty))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  32622424152815) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 14898319579567)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 41136877373176) (.empty))
  (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 32139057776956) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 39838641695294)
  (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 55564818653429) (.empty))) (.empty)) (.empty)) (.empty))))))))))

/-- Certificate definition `subTree38Val`. -/
def subTree38Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 28667145736023) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 104638148660305)) (.node
  (.leaf 77784410566237) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 31402538458751) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  46533352519959)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  86870715384318) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 58430893566272)) (.node
  (.leaf 45638861610830) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.leaf 51166495313164) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 49764593350796) (.empty)) (.empty))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  39501754398375)) (.node (.leaf 44103367519431) (.empty))) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.leaf 27541504280013) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 59534091489075)) (.node (.leaf 15024073742683) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 26674514906898) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 165344420848379)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 421403544872169) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 30286025245363) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 91524000717404)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.leaf 16920405100344) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  24490945070040) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 379789110707236) (.empty))) (.empty)) (.empty)) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 18864716539674) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 42496693076057)) (.node (.leaf
  22475105106868) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 35590590653586) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  82837715469752)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  53533849248362) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 55221983315069)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 42164248468302) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 54750656821053) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 78351885349020))
  (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 45561092226993)) (.node
  (.leaf 37649445758540) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 59420037626491) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  70255770371799)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 20660611977526) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  108951298305591)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  25287741567527) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 32567821977778) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 47780667451025) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 61376386684021) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.leaf 35825980576628)) (.node (.leaf 19404528733071) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  403482009251332) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 52991663697640)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.leaf 59566239076880) (.empty)) (.empty)) (.empty))))))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 75489052279840)) (.node (.leaf 141423417818435) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.leaf 33727644858927) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 69938929726819)
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 169590083952698) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 52392684151872)) (.empty)) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 33126444246156) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 30750326511826)) (.node
  (.leaf 67646698335680) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 31523281581949) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  30336250507475)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 21560778315108) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  589182769054147)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  21379048594747) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 99213935404041) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 79499512792701) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 19655611294534) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  30863703690981)) (.node (.leaf 18976975958778) (.empty))) (.empty)) (.empty)) (.empty)))))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  108107234676355) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 31656127024719)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.leaf 88542551636662) (.empty)) (.empty)) (.empty))))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  36429460429808) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 120688832219898)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.leaf 75672564356610) (.empty)) (.empty)) (.empty))))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 28965521000684)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  70891887517318)) (.node (.leaf 29979215840781) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.leaf 158832285297025) (.empty)) (.empty)) (.empty))))))) (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 75813307906641) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 46880738961238)) (.node (.leaf 150556594338532) (.empty))) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 67457929317251) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 69210066011105)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.leaf 21809457202212) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  367515751703635) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 68698325000148)) (.node (.leaf 53407132849280) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  42596342626227) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 30208027730960)) (.node (.leaf 37518950361361) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 73350655187065) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 104445058146625)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 28353862987751) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 105009081549672)) (.node (.leaf 29073311313964) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 21994980712421) (.empty))
  (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 79369896331883)) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.leaf 30536693246781) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 47285915070082)) (.node (.leaf 26829023738044) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 35450444651130) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 48921902488145)) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 56430077909795) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 123218512272229)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 13847182882279) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 49373729530398) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 58377540729490) (.empty))) (.empty)) (.empty))
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 24406072360945) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 19503457537520))
  (.node (.leaf 65407784700422) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 69616035940284) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  44334070205628)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  39230851447760) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 113606484434030) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  39606470218444)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  21817096277403) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 93333388200424) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 220235687789229)) (.node (.leaf 15694819196227)
  (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 52823172135381) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 152025510432518)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 47856688550808) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 146170909169104)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf 15120980417859) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 89119227993131) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 22274636274969) (.empty))) (.empty)) (.empty))
  (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 43781668772762) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  23855310045408)) (.node (.leaf 13454643946530) (.empty))) (.empty)) (.empty)) (.empty)))))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 97422363147840)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 162042855031426)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.leaf 24940944233160) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  34980415045679)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  17633940739932) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 48636182594086) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  113469661126155)) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 103266903232182)
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 24637318712018)) (.node (.leaf 19445067729947) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  101473581599691) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 39128886712949)) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 26718309045496) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 605696137104664)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.leaf 73708744955752) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 63809332536208)
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 35063584604853) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.leaf 51334523344024) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 21326026958363)) (.node (.leaf 12311384796004) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 53840512197741) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 53207526566096)) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.leaf 65178001948999) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 33482686751039) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 82765442981612)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.leaf 30209040491591) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 32574903646664)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  30393059910011)) (.node (.leaf 19551950038191) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.leaf 32682678452806) (.empty)) (.empty)) (.empty))))))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  89005072164991)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 46802391443868) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  99456021509807)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.leaf
  42124119744626) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 66782328802483) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 234844198039682)) (.node
  (.leaf 25350886130821) (.empty))) (.empty)) (.empty)) (.empty)))) (.empty)))))))

/-- Certificate definition `subTree39Val`. -/
def subTree39Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 73246648712548)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 114469279827793) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  82208829253422) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 103444968197575)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf 106965271075704)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 75046011449465) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 422583166187100)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 57988826648416) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.leaf 53045837869584) (.empty)))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 342317458460148) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 369193332594328)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 82885511116306)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  551987307073808) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 34657207541350) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 431873109482714)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.leaf 247727846789461) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  99467776821020)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 524651634177584) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 31566269755774) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 264720958070635) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 49909247954761)) (.empty)) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 161639136109136)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 301432327762571) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  31721018683902) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 196676774539394)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf 75247792199736)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 104972871640787) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 87813697632386)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 298859818487160) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.leaf 108817046585367) (.empty)))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 103304553807905) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 167012127729531)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 118708974614241) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.leaf
  275656940802288) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 95872696206364) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 81219280047776)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.leaf 284805686344959) (.empty))) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  28809371381559) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 115218840671244) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  81058507470848) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 40155128844933)) (.empty)) (.empty)) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 116690615182546)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 370878333137196) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  126976310577058) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 377104048305980)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf 115952806265472)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 66387643870009) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 119500263486396)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 88188455211128) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.leaf 63746905728520) (.empty)))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 140930078680214) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 55103401855572)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 774139510330141) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  27939917710060) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 795231007587952)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf 120489263564792)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 149610813858639)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf 316671759424248)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 34271617447228) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  477931375671288) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 59906885237832) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  85803694614654)) (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 115352080365447))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 336621615913147) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 37727528277316) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 199822560108805)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.leaf 55604553103058) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 433626243751247)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 79212039231112)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf 740011312001777) (.empty)))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 25478221895404) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  129147084584176) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 166982936171575)) (.empty)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 83189578707786)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 69427588827366) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.leaf 81098401322620)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 131153344061836) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 523892794650398)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.leaf 348795862724109) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 116122801575917)
  (.empty))) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 73093806723411) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 124400782080290)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 72609923034369)) (.empty)) (.empty)) (.empty)) (.empty)))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 49482076479023)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 236978804536436) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 40383627820809)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 183422709836748)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf 62959907265458) (.empty)))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 31723842284097) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  484906196600582)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 38653029740601) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.leaf 26923101057640) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 240159979568970) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 87025109310355) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 41829496992947)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 515113736564079)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 21909832497512) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  760783333764380)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 67199429653199) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  352418246723843)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 260481066875396) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 104975919686525) (.empty)))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 101441619303074) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 45562999359675))
  (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 57067510337392)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 134478753215062)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 22883814886969) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  408693394608839)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 50289879843276) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 74809955529571) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 147961317446222)) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  46231265847594) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 56369631718820) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  388238137951662)) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 97675954252992)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 35537139163435) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.leaf 53732978412206) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  58046740527388) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 124674616409481))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf
  129801078878884) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 54385518262803) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 51513410819411) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 325169204723130) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  31399078651812)) (.empty)) (.empty)) (.empty)) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  670906197786058)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 137990263120399) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 59888797580561) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 499517171242821)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.leaf 301966760752848) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  46761014798855) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 185406480271944)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 58533937119678) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.leaf 32548723269811) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  62581234778830) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  50311440635372)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 50627592124944) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 1130907754927853)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.leaf 52419447607038) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  90133134410878)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 126445009367872) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 20823475322676) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 82391829960155) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 54029627698183) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  32787250824521)) (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 178463413203532))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 275797513015407) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 115467246884293) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 530389800924368)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.leaf 94118535399530) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 170503460859701)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.leaf 489149180241205) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 19967651857769) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 72132710292689) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 54318716661639)) (.empty)) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 124232822548564)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf 29419710088594) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.leaf
  35414621321976) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 80735753729959) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  259893225967000) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 199953162822669))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.leaf
  221875680971804) (.empty))) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 36800985946583) (.empty))) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 34867465949853) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 67471831047582) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  104294469009663)) (.empty)) (.empty)) (.empty)) (.empty))))))))))

end Papers.arxiv_2110_07264
