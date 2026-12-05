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
# Precomputed sparse incoming-weight trees (block 9) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree45Val`. -/
def subTree45Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 39321431732191) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  95907389377633)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 136669588375396) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 52241862957225)
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 42007734905314)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 200705828738970) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 176102291262320)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  32924985867372) (.empty))) (.node (.node (.leaf 160641431362344) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 2102282157043512)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 108153627734272) (.empty))) (.node (.node (.leaf 45651621920384)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 25645789061275) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 281417978452699)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 80345368680280)
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 61445099384735)) (.empty)) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 34384178517928) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 60400258811412)) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 61077569105178) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 22296054998769) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  269545213760042)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 658592914463760) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 70275656417279)
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 45215709074058)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 114712393145149) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 42421681393446) (.empty)) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  302195836359472)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 33967895462156) (.empty))) (.node (.node
  (.leaf 179620938905894) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 261800186421612) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 52561452705342)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 31526590003773) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 128339634219734)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 339706270468678)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 38085721435199) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 95130769363206)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 125171213501176)
  (.empty))) (.node (.node (.leaf 48416898905894) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 29952434839846) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 50685139076254)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 963605268941603)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 81537008960052) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 52937148985237)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 31069574131072)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 145436337122818)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 100195661194511) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 41623708483323) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 273833071005628))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  84885961867233) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 137041714542884) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 89112539236898)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 63804773826540)
  (.empty))) (.node (.node (.leaf 264534872084333) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  347319256946871)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 64608382292728) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  34653439089807) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 167242367087011)) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 70408287569142) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 110734122942475) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 59194871989415)) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 61802509204956) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 45401732447652)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 66512603407796) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 35740406347788) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 46286985565615) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 398902760711792)) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 47218982944936) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 124109705383035))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  97775748432927) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 46712817293989) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 84128886892574)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 53564441158157)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 151763680558571) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  101185211853621) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 71172267930908)) (.empty)) (.empty))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 46100818867382) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 142069373225981)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 178910243157409)
  (.empty))) (.node (.node (.leaf 88895630667470) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 41653267573296) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 93867437637618)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 143325023144906)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 343636003446950)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 59944117710867) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 31425904447087) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 130277781527636) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  77144533553748)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 93652466329198) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 25069443654992) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 73262612497492)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 63442720492036) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 90565163079936)) (.empty)) (.empty)) (.empty)))) (.empty)))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 22972966486914)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 508000598389418)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 29514668404486) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 15560345528183) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  107745955277413)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 52808217406372) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 107022470427017)) (.empty)) (.empty)) (.empty)))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 22508349753140)
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 97267222231592)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  33964303559041) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 23025566309609) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 35918758095720) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  124721662640075)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 29347597102177) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 68955527593160)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 175059647692904) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 27616379608854) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 352275754056078)) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 27265397064512) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 58373714131952) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 44789871553654) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 27042625716072)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 58561281024415)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  25697220661074) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 154597577458828)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 742961148553140)
  (.empty))) (.node (.node (.leaf 73382282043744) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 22491267601262) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 147854681942217)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 204254188374214)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 192183839084384)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 38331235040669) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 55240291022702) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 16819896089267) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 393230982835551)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 138984512875522)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.leaf 72989486750382) (.empty)) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  84991342059574)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 54666537450570) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 36559119910317)
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 104444943717169)) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  51835780746924) (.empty))) (.node (.node (.leaf 1089332835147849) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 307650950202328)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 35802884424876) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  20453198808692) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 226461934201125)) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 76294469303596) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 32332341389107) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 141343722735838)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 39005915651957) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  48306772932706) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 84364052334551)) (.empty)) (.empty))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 119219101144037) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 22170701518480) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 16793954650480) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 1874024251968218)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 30398910428610) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 162818547787727)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 49083541735550) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 20910892626480) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 105843780010026)) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 40274562513514) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 63655970330845)) (.empty)) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 21081233234913)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 687346108669176)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 32106205201639) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 173943495919816) (.empty)) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  55420787908536)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 137794252169540) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  96844600499078)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 43951912327589) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 18835167698650) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))))))))

/-- Certificate definition `subTree46Val`. -/
def subTree46Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 77346307705544) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 159408958824492)) (.empty))
  (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  230659435900721) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 106636241862434) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  247619280019441)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 168640103464455) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.leaf 202964825154180) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 293299737164025) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 294509671368613)) (.empty)) (.empty))
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 28479511716768) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 19393689182448) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.leaf 565201815398221) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 148433270188629))
  (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 128353130796878) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 135660030175365)) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  75072528021490) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 838472139882828) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  19337085972106108)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 105426499417744) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 298620065715655)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 88511130481385) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 151272599096893) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 125935455891264)) (.empty))
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 155720732643116) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 438086961930511)) (.empty)) (.empty)) (.empty)))))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 88872083858552)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 828762336786759) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 601529946533193)
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 1553536458279860)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 557139709023263))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  58032025495090) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 402885641049118)
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 1237642147098874) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 602987379654260)) (.empty)) (.empty)) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 83198620325731)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 213526227714135) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  1215832911241728)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 123941776380617) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 384553650769283)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 114840327249252) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 95800786648996) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 240342419405651)) (.empty))
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 117573349503592) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 404688050739111)) (.empty)) (.empty)) (.empty)))))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 50936828547645)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.leaf 455386584338875) (.empty))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 273735514481825)
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 225177820307251)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 163930295142387) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 86663466565450) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  107691104114360) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 447470118123415)) (.empty)) (.empty)) (.empty)))))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 18103249012567)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 272434533667097) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 35012087939798)) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  77555228624001) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 119363548900429) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  511407901373547)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 57474600643693) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 303849150604200)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 459545172734979) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.leaf 83288084346532) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 203145975736182)) (.empty))
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 681271017474445) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 429436679847748)) (.empty)) (.empty)) (.empty)))))
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 41236487808378)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 156745674824758) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  545970149589615)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 13531821087233) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  110109835248681) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 213187660072065)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 183568368303000)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 193997956403541) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  681872582402447) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 551099544281286)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 220783189455730) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 123173817487372) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 131014709731812) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 201891137524798)) (.empty)) (.empty)) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 70526356265278)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 245053986981242)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 85693901805454) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 159615814302548) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 236565865083775)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 203326403691256) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  844883981452061)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 55451010285756) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.leaf 561905085486825) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 538413113429513) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 249920582999002)) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  52165263826462) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 89364836442829) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 196663273122732) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  215482480871480) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 136470473456806)) (.empty)) (.empty)) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  159660870171183) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 98905359224725)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 109411943169153) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 188450075628935) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 1908441426781409)) (.empty)) (.empty))
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 45581536892321) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 519462414624996)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 136081038829837)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 92486508897726) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 88032593153557)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 600407259408776) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  1143017579644495)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 33963139118149) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.leaf 7272200326930238) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 294854125997879) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 1256848495898722)) (.empty)) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  38146132084275) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 75405465580926) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 171991357293634)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 54061160840975) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 474375341247296) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 1032684701409359) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 355724267535595)) (.empty))
  (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  64414750230081) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 63845472652619) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 448028163062499) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 385943327183779)) (.empty))
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 64923425270505) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 1289950118802416))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  173181431776040) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf
  331896624401663) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 91956084991218)) (.empty)) (.empty)) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  230985546578009) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 296120957519374)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 46820973790406) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.leaf 734335453206214) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 649377554594832) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  404175656941176)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 47975590476201) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 54675284167728)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 44353051686977) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.leaf 197152744986194) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 10843109807110524) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 1578346131122020)) (.empty))
  (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  51087375417686) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 78789076395191) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 52671032727681) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  132110372773323) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 1003179375065245)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 47525148107405)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 150715691369629)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 452900128129206) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.leaf 130087177111080) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  111035490034309)) (.empty)) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 202423048410249) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  124877663686414)) (.empty)) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 32507116434528) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 321695354878352) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 2266942799435629)) (.empty)) (.empty)) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  154240537203745) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 145550132236746)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 107291922155515)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 389700967200861) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  838486938738545) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 1120537864055824)) (.empty)) (.empty)) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.leaf 69715574404606) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 291403698191812) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 61580732139848) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 214038400443588) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 223432049268020)) (.empty))
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 76480735512222) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 122450206686748))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  146537302640987) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))))))))

/-- Certificate definition `subTree47Val`. -/
def subTree47Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 26798666755300) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 1366565319506391))
  (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 33473022261890) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 130754555545532)) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 30035916259319) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.leaf 37787190517532) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 30605266335677) (.empty))) (.node
  (.node (.leaf 40609717584737) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 34772557701928)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  127415753498380)) (.empty)) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 37340557704365) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf
  112068718148086) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 65580461650886) (.empty))) (.node (.node (.leaf 57327204913877) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  53903475259769)) (.empty)) (.empty)) (.empty)))))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 88397899445304) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 47201449521714) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  43836908658914) (.empty))) (.node (.node (.leaf 85439567920279) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 48638810242563)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 242831131180206)) (.empty)) (.empty)) (.empty))))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 19244871815863) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 66147864625436) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 85341959998422)) (.empty)) (.empty))
  (.empty)))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 41883002144903) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.leaf 64308139172712) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 29343763396329) (.empty))) (.node
  (.node (.leaf 63976462497966) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 42351582892927)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  260812366605872)) (.empty)) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 50402230177185) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 53271290059608)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 49374330879513) (.empty))) (.node (.node (.leaf 39051821022850) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 38066296124283))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 111821738915338)) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 24086337797870) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 49895449930888) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 236993598458908)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 368682646363227)) (.empty)) (.empty)) (.empty))))) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 49712871927736) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 97602772680603) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 129799283892628))
  (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 139830433124784) (.empty)) (.empty))) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 17736792915416) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.leaf 42352087833882) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 105931290992338) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 76033061196343)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 187709326259499)) (.empty)) (.empty)) (.empty))))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  54862818200539) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 29689389868883) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 43871968942443) (.empty))) (.node (.node (.leaf
  72786205001188) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 107028430480845)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  140731480049398)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 52169568523375) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 38973688074074) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 37377477012622) (.empty))) (.node (.node (.leaf
  131887219978160) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 67697934679986)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 118719060616096) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 166522746644609)) (.empty)) (.empty)) (.empty))))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  31073787714633) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 102086825380256) (.empty))) (.node (.node (.leaf 49248290131100)
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 52002177499819)) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 93929260715968) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 23501942625306) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.leaf 69594803138744) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 54527312094031) (.empty))) (.node
  (.node (.leaf 57203232796215) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 37353146955576)) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 65805367025227)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 203602683530060)) (.empty)) (.empty)) (.empty))))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  33218094712600) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 22355033452720) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 80113941397323) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 224369598963102)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 206305762546517)) (.empty)) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  62405403610980) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 73955665677321) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 66484959839122)) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 112412346581304)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 257094808932591)) (.empty)) (.empty)) (.empty))))) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 27964590174262) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 470472092137131) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  658081643998748)) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 43237291148145) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 13689566415064) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.leaf 61914583035688) (.empty)) (.empty))) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 57433960535355) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  44922881476490)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 95025086752172)) (.empty)) (.empty))
  (.empty))))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 21064578592679) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.leaf 35580509287295) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 95072251095718) (.empty))) (.node
  (.node (.leaf 180105165624680) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 142852603783880)) (.empty)) (.empty)) (.empty)))))) (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 27284652826800)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 70432965611967) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  81705395969186) (.empty))) (.node (.node (.leaf 170055548279195) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 87731485368075)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 40294335100498) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 111111991170027)) (.empty)) (.empty))
  (.empty))))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 14735754303246) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 553119434062771) (.empty)))
  (.node (.node (.leaf 101134119821910) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 124606053604542)) (.empty)) (.empty)) (.empty))))))
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 26527183836593)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 23001211978756) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 324265186219962)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 121992241978386) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 71054226318702)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  110586534320919)) (.empty)) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 20308103055989) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 18935996580879)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 148398671539779) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 71322478560514)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  78871154157364)) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 20931902496192) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  104438325438609) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 80244652276393)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 236347146161562))
  (.empty)) (.empty)) (.empty))))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 16675865034390) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 135706800408105) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 141126900839381)) (.empty)) (.empty)) (.empty)))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  14948435881274) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 25767579053578) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.node (.leaf 190559263516382) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 126629204242992)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 902673315451793)) (.empty)) (.empty)) (.empty))))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  254055472163666) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 29248094179295) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 95348135399651) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 58684941168774)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 75677372989638)) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  18491566279326) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 76112042801854) (.empty))) (.node (.node (.leaf 700604581904543)
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 283629449792872)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 33349300669259) (.empty)) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  124041587593374)) (.empty)) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 55878332453109)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 133369393143224) (.empty))) (.node (.node (.leaf 105755618537706) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  95756065098862)) (.empty)) (.empty)) (.empty)))))) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 31876017877167) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 28008987745065) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.leaf 26648965064947) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 139526696415766) (.empty))) (.node (.node
  (.leaf 124650947505435) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 78597122794782)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 34466256469125) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 347359874677402)) (.empty)) (.empty)) (.empty))))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 48615427879433)
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf
  17287513470378) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 43188875641450) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 59569849010753)) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 195161175080666)) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 35018706595166)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 359904652750606) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 68557574387748)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 34610324034511) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 330266787712805)) (.empty)) (.empty)) (.empty))))) (.empty)))))))

/-- Certificate definition `subTree48Val`. -/
def subTree48Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 114600386966196)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  30451394747428) (.empty)) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 24690962332522) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 357740866630382)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  126322961488056) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 59476239355297) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 47289981998283) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 155893684593369)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 62728951155218)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 248049947981117))
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 42575917979531) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  18500233212705) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 29658725873399) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 17745977318646) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 191410413003882)) (.empty))
  (.empty)) (.empty))))))) (.node (.empty) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 24379232108965) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.leaf 23240987935227) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 15611473515737)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 51451194280263) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 83790871976632)) (.empty)) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 442823847744581)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 31503844156705)
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 126707520278630) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  16813838245100) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 50395568918240) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 90523662538460)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 254726442934478)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 44222023987263) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 40462441559709)
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 93534603921208) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 90918888914994)) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 110327268013832)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  76630027159796) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 32556203619882) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 54233221647499) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 160000634996950)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 25480345018372) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 41405135651950) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.leaf 21056151168940) (.empty)) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  151971035369738) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 53472031823464)) (.empty)) (.empty))
  (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 59529568388977)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  25187667092702) (.empty)) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 36403339920496) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 51679994605728)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1580892268207183)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 21637080735650) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.leaf 36792622040744) (.empty)) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  77235044329684) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 30572419472275) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 201261798983028)) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 103962872807741)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 45504390289284)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 36360835383880) (.empty)) (.empty))) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 712829309369181)
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  240036044740589)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 37127524680097) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 29117092222220) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 71424337204701) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  90312588226902) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 63554198820824)) (.empty)) (.empty)) (.empty)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 72916587622452)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 45686242607096) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 74805999498391) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 35537431875695) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 81643912823053) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 117727792788594)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 178430740040707)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 30026471597982) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 626561752664268)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 54754024341013) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 418814422214931)) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 223430903424383)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 25005347593211)
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf
  96881919812415) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 29429967709405) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.leaf 26492687438119) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  98236686859176)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 20350654728136) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 45428351694182) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  61851443600528)) (.empty)) (.empty)) (.empty))))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  71265962159229)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 56174047447598) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 82850843530866) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 46224989055183)) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 2069725741820569)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 33683095535992)
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf
  82126992770292) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 98327434232959) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.leaf 54809306632561) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  60432746954847)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 245316183347675)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 93196215276004) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  65442006934944) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 104458272081474) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 1171524300653380)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 172869648650895) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 46659432612879) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 53970091260795) (.empty)) (.empty))))) (.empty))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 120848728443610) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  111237410021024)) (.empty)) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 152405672486459)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 67938812811530) (.empty)) (.empty))) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 149330106130648) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 76290560345986) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 162860143898441)) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 135085782661829)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 103128817167036)
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf
  117738144712929) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 101829762017164) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 152947680788352)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 134811389507054)) (.empty)) (.empty)) (.empty)))))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  307231451612454)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 39096405673169) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 594688684332368)
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 65689319963515) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.leaf 31503945941129) (.empty)) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 232776930227823))
  (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 39727613887276) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  183238200368413) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 25924269350049) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 1019559885498705) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 97199878886317)) (.empty)) (.empty)) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  100882143643330)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 49314880614432) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 867183952254940) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 20696864538668) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf 221755860143079)
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 41916197346208)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 229408923771369)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 25640717283268) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.leaf 81043834482745) (.empty)) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  477493629263182) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.leaf 47883778929745) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 111326196754470)) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 183353258179200)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 127902072740550)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 95645858752569) (.empty))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.leaf 123827694168760) (.empty)) (.empty))) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 114953108523722)
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  80074873485720)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 55619905390245) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 63245474838845) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 177395383670218) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 109241106113748)) (.empty)) (.empty)) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  130877195253510)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 210576654517639) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 99644420582280) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 57029505612875) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 61682717689437) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 72864491122251)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 38971823550954)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 54384987096444) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 91507499934651)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 111106624867654) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 316445473568436)) (.empty)) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 308445770333706)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 44604694956132)
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.leaf
  121736501905924) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 65257489517274) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.leaf 41463379143142) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  50064456040948)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 45902235459525) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 101606187565074) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  189854407634144)) (.empty)) (.empty)) (.empty)))))))))))

/-- Certificate definition `subTree49Val`. -/
def subTree49Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 21719173512475)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 27949060361295)
  (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 57536851221259)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  31994513804083) (.empty)) (.empty))) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 20833174922802)
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 18267177329835) (.empty)) (.empty)))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  48568704374705)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 15964934096648) (.empty)) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 17956836275453)
  (.empty)) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 15925728877068) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  253844508652652)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 24642575206210) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.leaf 19554834796214) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 75865694601330)) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 15951588847075) (.empty)) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 155134140156016)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 14417591324916) (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 22142616488410) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 21684776349087) (.empty)) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 35058983669549)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 14063702608235) (.empty)) (.empty))))) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  24901385265777) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 35467997899168)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 37992976804892) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 54751899623156) (.empty)) (.empty)))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  164334810418008)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 16798023075830) (.empty)) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 30198514526092) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 19637569734202) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 24473961416953)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  30972968054579) (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 38535963504707) (.empty)) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 58684752625888)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 22520314641829) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 26705223413342) (.empty)) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 278080905789666)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 34502865216628) (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 35003277586511) (.empty)) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 69638538156590)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 22401039793198) (.empty)) (.empty)))))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  61546484086935) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 33340118074043)
  (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 33046148904356)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 14797227772804) (.empty))
  (.empty))))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 17149142522913) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  23552191796534)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 198425677983438) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 31787023358495) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 43153992581865)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 19816214190777) (.empty)) (.empty))) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  14712678101772) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 24334440805116)
  (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 28132822261216)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 83903729294537) (.empty))
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 21947963387068) (.empty)) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  80210176209176)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 35639645635123) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.leaf 14533540732261) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 98083537107065)) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  39688352507090) (.empty)) (.empty))))) (.empty))) (.empty))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 208702916039374)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  32752294685004) (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 19800268757871) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 38902917236916) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 424607431282050)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 36230513149664) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  42855121722952)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 44610198543876) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.leaf 17568116448441) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 85409063951197)) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 16406417087895) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.leaf 31424029015615) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 95963390818563)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 44267522288238) (.empty)) (.empty))) (.empty))) (.empty))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 35271159821907)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 27896457871089) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 12930562026522) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 60225828723102)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  19552915532959) (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 94200681954330) (.empty)) (.empty))) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 79109361561262)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 15407769086445) (.empty)) (.empty))))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  36390419371807) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 173087708076282)
  (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 76811482436771)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 17400669212998) (.empty))
  (.empty))))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 26746094123441) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 27939229983635)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 23198415192230) (.empty)) (.empty)))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  36730505586798)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 62678354427625) (.empty)) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 11317340448242) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 78894658581289) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 85851963985910)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  30668056705640) (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 21210767457388) (.empty)) (.empty))) (.empty)))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 54858560457531)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 15339093767568) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 8865142502605) (.empty)) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 46653405638280)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 112833485552513) (.empty)) (.empty))))) (.empty))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 77195884766402)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 12891664337084) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.leaf 14258659952773) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 93461902400260)) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 114692517810477) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  36500586888337)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 29798964959500) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.leaf 14924021580700) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 48431046303583)) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 33536676637197) (.empty)) (.empty))) (.empty))) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  10893652680304) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 34753026416600)
  (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 50677431697393)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  29621025665995) (.empty)) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 29691274634816))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 13027016724359) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  20605909171480) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 195418928091233)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 66263962481638)
  (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 69975959798936) (.empty)) (.empty))) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 43277686701449))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 12150818935093) (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 102015504073322) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 37973697708998) (.empty)) (.empty)))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  53040612676743)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 17413376352654) (.empty)) (.empty))))) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 13495894501406) (.empty)) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 65217621973689))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 43557403479335) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  89141521004472) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 73393354025028)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  19757646587780) (.empty)) (.empty))) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 23401895619805)
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 11406990355212) (.empty)) (.empty)))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  31859774245146)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 62206037775216) (.empty)) (.empty))))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 74157511931569)
  (.empty)) (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 37698163078710)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  39848872734963) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 9626163924880)
  (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 65301297766324)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 26439236493912) (.empty))
  (.empty))))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 136644906488625)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 103414641414801) (.empty))
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 16837934341125) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  25973483899946) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 81630673777855)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 29641268466537)
  (.empty)) (.empty))))) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 133451392683791)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 16284703981188) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 11404990578291)
  (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 39524179622521)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 35067122240605)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 10036570416921) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 13473169178273) (.empty)) (.empty)))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  64020043983942)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 125659783394785) (.empty))
  (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 90338116909150) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 9935796083133) (.empty)) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 45090936687450)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 18876427905418) (.empty)) (.empty))))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 34564419011091) (.empty)) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 221359010514628)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 24008799792806) (.empty))
  (.empty))))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 26404030203168) (.empty)) (.empty))) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 47980604079687)) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 54793349646035) (.empty)) (.empty))))) (.empty))) (.empty)))))))

end Papers.arxiv_2110_07264
