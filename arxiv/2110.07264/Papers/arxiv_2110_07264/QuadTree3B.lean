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

public import Papers.arxiv_2110_07264.QuadTree3A

/-!
# Precomputed 15-slice sum tree 3 (part B)
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadSub3_4`. -/
def quadSub3_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 71265962159229)) (.empty)) (.node (.node (.leaf 122085645820394) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1353814193728353)) (.empty)) (.node (.node
  (.leaf 36029639518157) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.leaf
  159615814302548) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 328594913576293))
  (.empty)) (.node (.node (.leaf 192718736500532) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 26746094123441) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  9516932685235) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  130277781527636) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 76203498518348))
  (.empty)) (.node (.node (.leaf 149433268803990) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 22716011422227) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  25896036455937) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 869252619860551)) (.empty)) (.node (.node (.leaf 44086248113098) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 236565865083775)) (.empty)) (.node (.node (.leaf
  120851344718579) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 27964590174262) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  27939229983635)) (.empty)) (.node (.node (.leaf 33343026171753) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 233577732490040)) (.empty)) (.node (.node (.leaf
  172347154491054) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  56174047447598) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 174444358142367))
  (.empty)) (.node (.node (.leaf 358072622682321) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.leaf 77144533553748)) (.empty)) (.node (.node (.leaf 18380376290332) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 93652466329198)
  (.empty))) (.node (.node (.leaf 470472092137131) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 183123386475167)) (.empty)) (.node (.node (.leaf 244508389792154) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 330886585000833) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 23198415192230) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 504523337374106)) (.empty)) (.node (.node (.leaf
  109851306222751) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  658081643998748)) (.empty)) (.node (.node (.leaf 163668694273513) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  36730505586798)) (.empty)) (.node (.node (.leaf 133486782033334) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 1562905844842193)) (.empty)) (.node (.node (.leaf
  470981805530635) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  25069443654992) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 421117646812787))
  (.empty)) (.node (.node (.leaf 2277305849137216) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 25121272124078) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  26231578061401) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 203326403691256) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  80069327327383)) (.empty)) (.node (.node (.leaf 133527365429793) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 11656746810816) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 10977088016659) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 142657381855941)) (.empty)) (.node (.node (.leaf 57980969543052) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 844883981452061)) (.empty)) (.node
  (.node (.leaf 48553443302334) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 82850843530866) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 104952898938976)) (.empty)) (.node (.node (.leaf 284626728413169) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 823759475544760)) (.empty))
  (.node (.node (.leaf 69376413642173) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 43237291148145) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  190889295826356)) (.empty)) (.node (.node (.leaf 37421049525752) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 73262612497492)) (.empty)) (.node (.node (.leaf
  266255665856005) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 55451010285756) (.empty))) (.node (.node (.leaf 63442720492036) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 84976104036070)) (.empty)) (.node (.node (.leaf
  190476551421546) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  62678354427625) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 65084276122732)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  172750259375308)) (.empty)) (.node (.node (.leaf 101473751663678) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 46224989055183)) (.empty)) (.node (.node (.leaf
  301781297502719) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 2069725741820569)) (.empty)) (.node (.node (.leaf
  25241310253292) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  364772247038160)) (.empty)) (.node (.node (.leaf 92037938161178) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.leaf 561905085486825) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 540097977644190)) (.empty)) (.node (.node (.leaf 120198685830556)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 59753797454065) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 21004565866058) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 538413113429513) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 44754379463514)) (.empty)) (.node (.node (.leaf 123126771715144)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 14010151452350) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 36848811629278) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 91242325105898)) (.empty)) (.node (.node
  (.leaf 64313380818604) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  249920582999002)) (.empty)) (.node (.node (.leaf 102306230453693) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 13689566415064)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 53800380977930)) (.empty)) (.node
  (.node (.leaf 61493943415457) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1442171353533420)) (.empty)) (.node (.node (.leaf 68880774453054) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 61914583035688) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 262904793547049)) (.empty)) (.node (.node (.leaf
  59963122604988) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  90565163079936)) (.empty)) (.node (.node (.leaf 145383534485285) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 52165263826462) (.empty)))
  (.node (.node (.leaf 57433960535355) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  53927746264837)) (.empty)) (.node (.node (.leaf 5750850935383771) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 11317340448242) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 78894658581289) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 105873854319330)) (.empty)) (.node (.node (.leaf 168254764920239) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 44922881476490)) (.empty)) (.node (.node
  (.leaf 207422836517226) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 33683095535992) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 85851963985910)) (.empty)) (.node (.node (.leaf 65576361741240) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 219087950485582)) (.empty))
  (.node (.node (.leaf 96317189840509) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 82126992770292) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  381759107836773)) (.empty)) (.node (.node (.leaf 157659831844289) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 22758057760205) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 22972966486914) (.empty))) (.node (.node
  (.leaf 89364836442829) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  115457254825589)) (.empty)) (.node (.node (.leaf 915322533861886) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 15814250410253) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 30668056705640) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 96123425393406)) (.empty)) (.node (.node (.leaf 57166674711688) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 95025086752172)) (.empty)) (.node (.node
  (.leaf 79734415367658) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 98327434232959) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 47929069740175)) (.empty)) (.node (.node (.leaf 493564109535242) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.leaf 926478326985113) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 25117790362068) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 54809306632561) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 1771055538542580)) (.empty)) (.node (.node (.leaf 88947558216274) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 508000598389418)) (.empty)) (.node (.node (.leaf
  726082061196320) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 196663273122732) (.empty))) (.node (.node (.leaf 29514668404486) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 85999724896152)) (.empty)) (.node (.node (.leaf
  220073257970210) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  21210767457388) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 57855573829756)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  306470184109244)) (.empty)) (.node (.node (.leaf 44555754842163) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 60432746954847)) (.empty)) (.node (.node (.leaf
  47351997569255) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 245316183347675)) (.empty)) (.node (.node
  (.leaf 61433309190855) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 575880358445517)) (.empty)) (.node (.node (.leaf 56266907615443) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 215482480871480) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 1182690030516991)) (.empty)) (.node (.node (.leaf 66513573049019)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 52735299250556) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 14999041248033) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 15560345528183) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 83905963580828)) (.empty)) (.node (.node (.leaf 125011270425981)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 55249929749738) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 49884054498373) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 303354615496329)) (.empty)) (.node (.node
  (.leaf 45427994343990) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  136470473456806)) (.empty)) (.node (.node (.leaf 195710925034240) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 21064578592679)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 54858560457531)) (.empty)) (.node
  (.node (.leaf 204214307813115) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 8035460627470932)) (.empty)) (.node (.node (.leaf 69256668916229) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 35580509287295) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 154097634258103)) (.empty)) (.node (.node (.leaf
  3260290306247790) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  107745955277413)) (.empty)) (.node (.node (.leaf 220146835145940) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 95072251095718) (.empty)))
  (.node (.node (.leaf 180105165624680) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  40228965367742)) (.empty)) (.node (.node (.leaf 532750560612306) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 15339093767568) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 8865142502605) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 60341743831497)) (.empty)) (.node (.node (.leaf 58490440422194) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 142852603783880)) (.empty)) (.node
  (.node (.leaf 59766153048108) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 93196215276004) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 46653405638280)) (.empty)) (.node (.node (.leaf 46991493805828) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 904233032614993)) (.empty))
  (.node (.node (.leaf 80157841004577) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 52808217406372) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  673683885188719)) (.empty)) (.node (.node (.leaf 106991370127449) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 39727888342768) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 78271116928331) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 159660870171183) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  75308743800243)) (.empty)) (.node (.node (.leaf 836880852864866) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 44407448848500) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 112833485552513) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 262959363197995)) (.empty)) (.node (.node (.leaf 54278146095273)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 98905359224725)) (.empty))
  (.node (.node (.leaf 37937829098230) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 27284652826800) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 54573983357413)) (.empty)) (.node (.node (.leaf 310204812635405)
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2594831338685793))
  (.empty)) (.node (.node (.leaf 46495926462000) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 65442006934944) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 120939484707682)) (.empty)) (.node (.node (.leaf 78948245934719) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 107022470427017)) (.empty)) (.node (.node (.leaf
  213216899089681) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 109411943169153) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  397892243726523)) (.empty)) (.node (.node (.leaf 198125230199627) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 104458272081474) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.leaf 17822730228527) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 145906741379197)) (.empty)) (.node (.node (.leaf 141478464157631)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 1171524300653380)) (.empty))
  (.node (.node (.leaf 120746356666529) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 77195884766402)) (.empty))
  (.node (.node (.leaf 31045708413639) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 399517440457561)) (.empty)) (.node (.node (.leaf 93066935631165) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 22508349753140) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 293594317447691)) (.empty)) (.node (.node (.leaf
  76650272167443) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  56551002685653) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 35889308141875)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  188450075628935) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 147407221682463))
  (.empty)) (.node (.node (.leaf 96273468876191) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 202112317843780) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  14569107560631) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 930466629080122)) (.empty)) (.node (.node (.leaf 87850713858925) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 1908441426781409)) (.empty)) (.node (.node (.leaf
  230119799018873) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 172869648650895) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 74221632332743)) (.empty)) (.node (.node (.leaf 549829320629673) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1144791760900198)) (.empty)) (.node (.node
  (.leaf 46485325925092) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  70432965611967) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 486379202813653))
  (.empty)) (.node (.node (.leaf 30391323517361) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.leaf 97267222231592)) (.empty)) (.node (.node (.leaf 65985460394375) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 81705395969186)
  (.empty))) (.node (.node (.leaf 170055548279195) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 81546804832850)) (.empty)) (.node (.node (.leaf 2213411982825516) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 12891664337084) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 14258659952773) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 144326065139251)) (.empty)) (.node (.node (.leaf
  93909511712127) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  87731485368075)) (.empty)) (.node (.node (.leaf 450132938020737) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  46659432612879) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 93461902400260))
  (.empty)) (.node (.node (.leaf 43401888447444) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 171970824839052)) (.empty)) (.node (.node (.leaf 362252421712281)
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 40294335100498)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 181362829193100)) (.empty)) (.node
  (.node (.leaf 115333737794049) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  22962796324266) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 33964303559041) (.empty))) (.node (.node (.leaf 45581536892321) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 50246736069498)) (.empty)) (.node (.node (.leaf
  432569068229862) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  72533162857740) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 53970091260795)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  230992991347458)) (.empty)) (.node (.node (.leaf 91999193934000) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 111111991170027)) (.empty)) (.node (.node (.leaf
  263513533117276) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 23025566309609) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  50809042272593)) (.empty)) (.node (.node (.leaf 102464943495442) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 118963060472016) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.leaf 42035444332818) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 120848728443610) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  431303154500859)) (.empty)) (.node (.node (.leaf 25080799359654) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 519462414624996)) (.empty)) (.node (.node (.leaf
  82883134272314) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 136081038829837) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  89233081724592)) (.empty)) (.node (.node (.leaf 871237773249157) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 17976219752010) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 126299249074364) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1672164817153044)) (.empty)) (.node (.node (.leaf 179850768259329)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 111237410021024)) (.empty))
  (.node (.node (.leaf 81385686946606) (.empty)) (.empty))) (.empty))))))))

/-- Certificate definition `quadSub3_5`. -/
def quadSub3_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 152405672486459)) (.empty)) (.node (.node (.leaf 495175173292402) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 2704516506949596)) (.empty)) (.node (.node
  (.leaf 69140540625942) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.leaf
  92486508897726) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 9552521103313222))
  (.empty)) (.node (.node (.leaf 106274593393782) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 114692517810477) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  14153182807129) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 35918758095720) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  40655690890887)) (.empty)) (.node (.node (.leaf 79077733367833) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 48282471241595) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 79614137064932) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 232038089368903)) (.empty)) (.node (.node (.leaf 24189582544664) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 88032593153557)) (.empty)) (.node (.node
  (.leaf 79061931987047) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 14735754303246) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 36500586888337)) (.empty)) (.node (.node (.leaf 64522861694974) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 406902262290207)) (.empty)) (.node (.node
  (.leaf 186312777836374) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 67938812811530) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  104224842897132)) (.empty)) (.node (.node (.leaf 519307534365978) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 124721662640075)) (.empty)) (.node (.node (.leaf
  39536916216310) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 553119434062771) (.empty))) (.node (.node (.leaf 101134119821910) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 73656014488943)) (.empty)) (.node (.node (.leaf
  745165987762061) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  29798964959500) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 14924021580700)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  99801990734787)) (.empty)) (.node (.node (.leaf 119943825224272) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 124606053604542)) (.empty)) (.node (.node (.leaf
  67039509059215) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 149330106130648) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 48431046303583)) (.empty)) (.node (.node (.leaf 66809385572086) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 566478210360013)) (.empty))
  (.node (.node (.leaf 76012255214786) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 29347597102177) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  172115006781148)) (.empty)) (.node (.node (.leaf 435410881493582) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 78535591739028) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 31662533678816) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 600407259408776) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  61813592056194)) (.empty)) (.node (.node (.leaf 194533076748667) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 21188339546940) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 12549716675145) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 371503992033547)) (.empty)) (.node (.node (.leaf 56309390870292) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 1143017579644495)) (.empty)) (.node
  (.node (.leaf 35975684366209) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 26527183836593) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 83583266553532)) (.empty)) (.node (.node (.leaf 202253542842330) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 4107750465355616)) (.empty))
  (.node (.node (.leaf 276458564585007) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 76290560345986) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  154227801421716)) (.empty)) (.node (.node (.leaf 174112042735090) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 68955527593160)) (.empty)) (.node (.node (.leaf
  831409387489501) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 33963139118149) (.empty))) (.node (.node (.leaf 175059647692904) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 166400562918000)) (.empty)) (.node (.node (.leaf
  150491254277648) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  33536676637197) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 44285404517226)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  324813002361593)) (.empty)) (.node (.node (.leaf 85836966470414) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 162860143898441)) (.empty)) (.node (.node (.leaf
  71050830448018) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 135085782661829)) (.empty)) (.node (.node (.leaf
  22937738129996) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  586828549025674)) (.empty)) (.node (.node (.leaf 211371711213800) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.leaf 7272200326930238) (.empty))) (.node (.node (.leaf
  27616379608854) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 224237750539376))
  (.empty)) (.node (.node (.leaf 129339229148624) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 80820525382021) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  138817480210837) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 294854125997879) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  99893026191181)) (.empty)) (.node (.node (.leaf 182106278770769) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 47094603088802) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 16937400941006) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 224270944269361)) (.empty)) (.node (.node (.leaf 34252416309390) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 1256848495898722)) (.empty)) (.node
  (.node (.leaf 127729066550473) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 23001211978756) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 138365503170952)) (.empty)) (.node (.node (.leaf 187022421787414) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2622162061756903)) (.empty))
  (.node (.node (.leaf 76633341475001) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 324265186219962) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  1335206334845929)) (.empty)) (.node (.node (.leaf 35913240878019) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 352275754056078)) (.empty)) (.node (.node (.leaf
  49517979382016) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 38146132084275) (.empty))) (.node (.node (.leaf 121992241978386) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 42756411853497)) (.empty)) (.node (.node (.leaf
  862350554713026) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  10893652680304) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 34753026416600)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  69140446347990)) (.empty)) (.node (.node (.leaf 71224690343891) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 71054226318702)) (.empty)) (.node (.node (.leaf
  94503337745451) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 103128817167036) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 50677431697393)) (.empty)) (.node (.node (.leaf 30807300856215) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 181223408774771)) (.empty))
  (.node (.node (.leaf 153349905556630) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 117738144712929) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  110880729128323)) (.empty)) (.node (.node (.leaf 138476519014962) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 14917522854710) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 27265397064512) (.empty))) (.node (.node
  (.leaf 75405465580926) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  120535528936632)) (.empty)) (.node (.node (.leaf 2447112567737781) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 23433805457898) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 101829762017164) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 96089198139154)) (.empty)) (.node (.node (.leaf 156966503685718)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 110586534320919)) (.empty))
  (.node (.node (.leaf 1163783336000172) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 58373714131952) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 67806908105311)) (.empty)) (.node (.node (.leaf 254428792921409)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 95813137389460) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 52756001891076) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 152947680788352) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.leaf 1142376035481300)) (.empty)) (.node (.node (.leaf 50085404703738)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 171991357293634)) (.empty))
  (.node (.node (.leaf 175056057527082) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 54061160840975) (.empty))) (.node (.node (.leaf
  44789871553654) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 71716073645881))
  (.empty)) (.node (.node (.leaf 507847950602748) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 29621025665995) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  27668047135044) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 506338172198186)) (.empty)) (.node (.node (.leaf 85822610261985) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 134811389507054)) (.empty)) (.node (.node (.leaf
  44717615433098) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 307231451612454)) (.empty)) (.node (.node
  (.leaf 40554517419126) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 239324047413327)) (.empty)) (.node (.node (.leaf 45168640754610) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 474375341247296) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 812946102147598)) (.empty)) (.node (.node (.leaf 96782633066450)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 20610921063501) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 10703517058496) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 27042625716072) (.empty))) (.node (.node
  (.leaf 1032684701409359) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  88710902723178)) (.empty)) (.node (.node (.leaf 426507219185449) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 30144663197940) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 321508357133165) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 153985796173040)) (.empty)) (.node (.node (.leaf 122783721449433)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 355724267535595)) (.empty))
  (.node (.node (.leaf 192438976681080) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 20308103055989) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 29691274634816)) (.empty)) (.node (.node (.leaf 119957511721278)
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2930793868293288))
  (.empty)) (.node (.node (.leaf 34417511871855) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 18935996580879) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 330086957462970)) (.empty)) (.node (.node (.leaf 108791494080405) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 58561281024415)) (.empty)) (.node (.node (.leaf
  62615046730266) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 148398671539779) (.empty))) (.node (.node (.leaf 64414750230081) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 77445895798896)) (.empty)) (.node (.node (.leaf
  3187904165964573) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  13027016724359) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 20605909171480)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  98646850141559)) (.empty)) (.node (.node (.leaf 139918737624559) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 71322478560514)) (.empty)) (.node (.node (.leaf
  69306907268685) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 39096405673169) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 195418928091233)) (.empty)) (.node (.node (.leaf 85886424408088) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1458439899046962)) (.empty)) (.node (.node
  (.leaf 75270402330565) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  594688684332368) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 2946477332276942))
  (.empty)) (.node (.node (.leaf 246284868447168) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 186951294211177) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  128614254790369) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 25697220661074) (.empty))) (.node (.node (.leaf 63845472652619) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.leaf 71280755076769)) (.empty)) (.node (.node (.leaf
  292848487645801) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  36169855441508) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 66263962481638)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  177550035130566)) (.empty)) (.node (.node (.leaf 73594172061931) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 78871154157364)) (.empty)) (.node (.node (.leaf
  56139644312692) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 65689319963515) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  50986003791901)) (.empty)) (.node (.node (.leaf 193012992343103) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 11694541926967492)) (.empty)) (.node (.node (.leaf
  14577963964490) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  31503945941129) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 141526864977868))
  (.empty)) (.node (.node (.leaf 45359342131253) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.leaf 154597577458828)) (.empty)) (.node (.node (.leaf 473065827893445) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  742961148553140) (.empty))) (.node (.node (.leaf 73382282043744) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 79667158439386)) (.empty)) (.node (.node (.leaf 235864225746098)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 69975959798936) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 17878329699886) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 181210611300070)) (.empty)) (.node (.node
  (.leaf 105452720300991) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  232776930227823)) (.empty)) (.node (.node (.leaf 58123163291351) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 43277686701449)) (.empty)) (.node (.node (.leaf 33429920339177) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1322920482963820)) (.empty)) (.node (.node
  (.leaf 202052668546860) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 22491267601262) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  326116088663161)) (.empty)) (.node (.node (.leaf 277609451233126) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 23720104933824) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 82554441076716) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 448028163062499) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  58885008288770)) (.empty)) (.node (.node (.leaf 91904224699391) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 37450975090796) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 12150818935093) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 373518409002354)) (.empty)) (.node (.node (.leaf 87948437100441) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 385943327183779)) (.empty)) (.node
  (.node (.leaf 56836608495180) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 39727613887276) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 41152989100942)) (.empty)) (.node (.node (.leaf 315195994860891) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 672792542085903)) (.empty))
  (.node (.node (.leaf 20072488563254) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 20931902496192) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  196045743684087)) (.empty)) (.node (.node (.leaf 37819024207328) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 147854681942217)) (.empty)) (.node (.node (.leaf
  152509217114167) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 104438325438609) (.empty))) (.node (.node (.leaf 204254188374214) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 170685858467904)) (.empty)) (.node (.node (.leaf
  2764057321814653) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  102015504073322) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 37973697708998)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  553001485533391)) (.empty)) (.node (.node (.leaf 79731893097145) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 80244652276393)) (.empty)) (.node (.node (.leaf
  3553139638258808) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 183238200368413) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 53040612676743)) (.empty)) (.node (.node (.leaf 54998017312909) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 190534131139245)) (.empty))
  (.node (.node (.leaf 1970885439245356) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 25924269350049) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  220038203495675)) (.empty)) (.node (.node (.leaf 266272365959226) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 192183839084384)) (.empty)) (.node (.node (.leaf
  25470821241908) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 38331235040669) (.empty))) (.node (.node (.leaf 64923425270505) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 91999346285597)) (.empty)) (.node (.node (.leaf
  156134333247240) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  47120802715612) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 17413376352654)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  132201900901389)) (.empty)) (.node (.node (.leaf 50423231365160) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 236347146161562)) (.empty)) (.node (.node (.leaf
  147414879385461) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 55240291022702) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  140663878420348)) (.empty)) (.node (.node (.leaf 171948937188645) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 41160256495149) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 18392842278764) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 1019559885498705) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  1979145241423431)) (.empty)) (.node (.node (.leaf 32837413162800) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 1289950118802416)) (.empty)) (.node (.node (.leaf
  122208401125539) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 173181431776040) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  157282041617313)) (.empty)) (.node (.node (.leaf 177610391800841) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 11218591815182) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 15420877525235) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 515854559643862)) (.empty)) (.node (.node (.leaf 69052831062853) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 97199878886317)) (.empty)) (.node (.node
  (.leaf 98496999986244) (.empty)) (.empty))) (.empty))))))))

/-- Certificate definition `quadSub3_6`. -/
def quadSub3_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 100882143643330)) (.empty)) (.node (.node (.leaf 100327642153510) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 382155395934763)) (.empty)) (.node (.node
  (.leaf 47906605427067) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.leaf
  331896624401663) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 575927156360917))
  (.empty)) (.node (.node (.leaf 86411248176459) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 13495894501406) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  32932022321032) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 16819896089267) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  47860171676595)) (.empty)) (.node (.node (.leaf 316697506796142) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 93193095271794) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 21770422251262) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 404641900491573)) (.empty)) (.node (.node (.leaf 30787162717710) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 91956084991218)) (.empty)) (.node (.node
  (.leaf 268633047368806) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 16675865034390) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 65217621973689)) (.empty)) (.node (.node (.leaf 39983432716051) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 237579540342617)) (.empty)) (.node (.node
  (.leaf 146078925578967) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 49314880614432) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  302968625028634)) (.empty)) (.node (.node (.leaf 269747718121872) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 393230982835551)) (.empty)) (.node (.node (.leaf
  21583070785788) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 138984512875522) (.empty))) (.node (.node (.leaf 135706800408105) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 32449694160353)) (.empty)) (.node (.node (.leaf
  3189096670071921) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  43557403479335) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 89141521004472)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  118558312926551)) (.empty)) (.node (.node (.leaf 2810232837330082) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 141126900839381)) (.empty)) (.node (.node (.leaf
  101803933005034) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 867183952254940) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 73393354025028)) (.empty)) (.node (.node (.leaf 36104601230893) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 904809016250610)) (.empty))
  (.node (.node (.leaf 100285657094520) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 72989486750382) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  341985875818990)) (.empty)) (.node (.node (.leaf 144068230068369) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 19936252143252) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 35728763972734) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 230985546578009) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  42063289411614)) (.empty)) (.node (.node (.leaf 186213780506396) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 17466360099882) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 10067483394241) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 261723912241519)) (.empty)) (.node (.node (.leaf 85190832213483) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 296120957519374)) (.empty)) (.node
  (.node (.leaf 82303849486114) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 20696864538668) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 430120081664016)) (.empty)) (.node (.node (.leaf 332855354654134) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2682164107246853)) (.empty))
  (.node (.node (.leaf 23570091474682) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 221755860143079) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  1535082429696623)) (.empty)) (.node (.node (.leaf 51661614173648) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 84991342059574)) (.empty)) (.node (.node (.leaf
  2006921140271686) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 46820973790406) (.empty))) (.node (.node (.leaf 54666537450570) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 55525138220506)) (.empty)) (.node (.node (.leaf
  146440824273739) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  19757646587780) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 42299813037366)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  168166225589153)) (.empty)) (.node (.node (.leaf 118331070453386) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 41916197346208)) (.empty)) (.node (.node (.leaf
  60982199274624) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 229408923771369)) (.empty)) (.node (.node (.leaf
  135875026339907) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  2786602326626838)) (.empty)) (.node (.node (.leaf 150300577344755) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.leaf 734335453206214) (.empty))) (.node (.node (.leaf
  36559119910317) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 325398027874720))
  (.empty)) (.node (.node (.leaf 393951055050018) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 350286538828447) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  26190666699738) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 649377554594832) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  55481383441250)) (.empty)) (.node (.node (.leaf 103084879737556) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 12239749425713) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 18665466149246) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 96474053976136)) (.empty)) (.node (.node (.leaf 36963073188538) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 404175656941176)) (.empty)) (.node
  (.node (.leaf 56155964429667) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 14948435881274) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 24537325001888)) (.empty)) (.node (.node (.leaf 113164577035120) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1920276190991902)) (.empty))
  (.node (.node (.leaf 58903556982350) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 25767579053578) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  308369328424934)) (.empty)) (.node (.node (.leaf 114149413782154) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 104444943717169)) (.empty)) (.node (.node (.leaf
  36582240894360) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 47975590476201) (.empty))) (.node (.node (.leaf 190559263516382) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 95472705165200)) (.empty)) (.node (.node (.leaf
  2865587765403638) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  23401895619805) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 11406990355212)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  296560429380273)) (.empty)) (.node (.node (.leaf 56996273135254) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 126629204242992)) (.empty)) (.node (.node (.leaf
  182178794339002) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 25640717283268) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 31859774245146)) (.empty)) (.node (.node (.leaf 49303781116964) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 166307764366913)) (.empty)) (.node (.node
  (.leaf 353462624932606) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 81043834482745) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  103384887108988)) (.empty)) (.node (.node (.leaf 167424354515097) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 15818996049824) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 51835780746924) (.empty))) (.node (.node
  (.leaf 1089332835147849) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  695001666094755)) (.empty)) (.node (.node (.leaf 269847243336805) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 20079684745726) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 62206037775216) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 115216729592277)) (.empty)) (.node (.node (.leaf 49377961891870) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 902673315451793)) (.empty)) (.node
  (.node (.leaf 121398680758243) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 477493629263182) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 33831790907546)) (.empty)) (.node (.node (.leaf 305681250637522) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 146620172267921) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 174868267962626) (.empty)) (.empty))))) (.node (.node
  (.node (.empty) (.node (.node (.leaf 47883778929745) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 389715203192710)) (.empty)) (.node (.node (.leaf 77791595213601) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 362326234370056)) (.empty)) (.node
  (.node (.leaf 96732287880709) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 44353051686977) (.empty))) (.node (.node (.leaf 35802884424876)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 135346742469040)) (.empty)) (.node
  (.node (.leaf 254623454907775) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  74157511931569) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 32520945077394)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  438374280791540)) (.empty)) (.node (.node (.leaf 48490935191780) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 111326196754470)) (.empty)) (.node (.node (.leaf
  85746166066862) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 183353258179200)) (.empty)) (.node (.node
  (.leaf 37765098074147) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 264112975348481)) (.empty)) (.node (.node (.leaf 102844055811099) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 197152744986194) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 638867248686718)) (.empty)) (.node (.node (.leaf 172002199583749)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 18738192625620) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 40954756041117) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 20453198808692) (.empty))) (.node (.node
  (.leaf 10843109807110524) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  1901747221931819)) (.empty)) (.node (.node (.leaf 143437898095542) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 155691936845937) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.leaf 74559619236842) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1134883212756372)) (.empty)) (.node (.node (.leaf 20870209712476)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 1578346131122020)) (.empty))
  (.node (.node (.leaf 279789281751012) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 254055472163666) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 37698163078710)) (.empty)) (.node (.node (.leaf 37933550885979) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1506100186972111)) (.empty))
  (.node (.node (.leaf 46599547860811) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 29248094179295) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  125759346392395)) (.empty)) (.node (.node (.leaf 180777451346281) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 226461934201125)) (.empty)) (.node (.node (.leaf
  81171033307958) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 95348135399651) (.empty))) (.node (.node (.leaf 51087375417686) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 52784577115083)) (.empty)) (.node (.node (.leaf
  879862395212538) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  39848872734963) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 9626163924880)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  226680043997640)) (.empty)) (.node (.node (.leaf 74402501089747) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 58684941168774)) (.empty)) (.node (.node (.leaf
  88137922944530) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 127902072740550) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 65301297766324)) (.empty)) (.node (.node (.leaf 55354273303254) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 408972754788289)) (.empty))
  (.node (.node (.leaf 138306704789946) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 76294469303596) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  212435201927602)) (.empty)) (.node (.node (.leaf 204996727591537) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 56585030815424) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 83173827976974) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 32332341389107) (.empty))) (.node (.node (.leaf 78789076395191) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 99279145946866)) (.empty)) (.node (.node (.leaf
  609015033722501) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  31006577204112) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 26439236493912)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  212380788260203)) (.empty)) (.node (.node (.leaf 38257647738059) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 75677372989638)) (.empty)) (.node (.node (.leaf
  101000077955211) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 95645858752569) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  79407564754680)) (.empty)) (.node (.node (.leaf 155880010519576) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 1888645943158320)) (.empty)) (.node (.node (.leaf
  13774122247541) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  123827694168760) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 113845186416061))
  (.empty)) (.node (.node (.leaf 28444322706621) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.leaf 141343722735838)) (.empty)) (.node (.node (.leaf 194652370922637) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 52671032727681)
  (.empty))) (.node (.node (.leaf 39005915651957) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 108211320103683)) (.empty)) (.node (.node (.leaf 2093231961262727) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 114953108523722) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 20902880212767) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 209433947992474)) (.empty)) (.node (.node (.leaf
  890659143021837) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  80074873485720)) (.empty)) (.node (.node (.leaf 186360433897859) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 136644906488625)) (.empty)) (.node (.node (.leaf 26325065137806) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 621465320757655)) (.empty)) (.node (.node
  (.leaf 61678298991033) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  48306772932706) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 327736679806276))
  (.empty)) (.node (.node (.leaf 69362964998436) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 85923307827618) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  42853607488020) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 132110372773323) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  49464191640342)) (.empty)) (.node (.node (.leaf 113676842285078) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 16157709448868) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 103414641414801) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 122626572569230)) (.empty)) (.node (.node (.leaf 441823532331641)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 1003179375065245)) (.empty))
  (.node (.node (.leaf 81777027064911) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 55619905390245) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 45395855060609)) (.empty)) (.node (.node (.leaf 650082070060660)
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1235472366562920))
  (.empty)) (.node (.node (.leaf 36890114504244) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 18491566279326) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 229495508116339)) (.empty)) (.node (.node (.leaf 60639863769698) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 84364052334551)) (.empty)) (.node (.node (.leaf
  195360151346411) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 76112042801854) (.empty))) (.node (.node (.leaf 700604581904543) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 129553290585793)) (.empty)) (.node (.node (.leaf
  685501145218664) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  16837934341125) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 25973483899946)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  176272093833299)) (.empty)) (.node (.node (.leaf 53076590030944) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 283629449792872)) (.empty)) (.node (.node (.leaf
  150578038454669) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 63245474838845) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 81630673777855)) (.empty)) (.node (.node (.leaf 186489438480533) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1274424715979017)) (.empty)) (.node (.node
  (.leaf 620893895129572) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 33349300669259) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  737257362936712)) (.empty)) (.node (.node (.leaf 167584858788870) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 300109853037150) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 119219101144037) (.empty))) (.node (.node
  (.leaf 47525148107405) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  55923003353923)) (.empty)) (.node (.node (.leaf 160538550029618) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 48978456768390) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 29641268466537) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 129181049006131)) (.empty)) (.node (.node (.leaf 59163552570347) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 124041587593374)) (.empty)) (.node
  (.node (.leaf 107804482908984) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 22170701518480) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 44857573028528)) (.empty)) (.node (.node (.leaf 536448442737877) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 36489533136856) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 72960990081333) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 177395383670218) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 1163251776164516)) (.empty)) (.node (.node (.leaf 60411805439287) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 150715691369629)) (.empty)) (.node
  (.node (.leaf 93608445772271) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 452900128129206) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 311705628808417)) (.empty)) (.node (.node (.leaf 188149609614237) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 14013443321162) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 18732187345168) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 1106080870369611)) (.empty)) (.node (.node (.leaf
  30314463359587) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  109241106113748)) (.empty)) (.node (.node (.leaf 64486902502969) (.empty)) (.empty)))
  (.empty))))))))

/-- Certificate definition `quadSub3_7`. -/
def quadSub3_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 130877195253510)) (.empty)) (.node (.node (.leaf 97418566176500) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 305295014815038)) (.empty)) (.node (.node
  (.leaf 188993891071850) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 130087177111080) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  1148451865129179)) (.empty)) (.node (.node (.leaf 89000686553254) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 16141733306607) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 176221103732937) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 16793954650480) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  199255386507742)) (.empty)) (.node (.node (.leaf 86907145964949) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 40755803132325) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 52288371900707) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 784154780384582)) (.empty)) (.node (.node (.leaf 28568024865366) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 111035490034309)) (.empty)) (.node
  (.node (.leaf 118183857730314) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 55878332453109) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 133451392683791)) (.empty)) (.node (.node (.leaf 32206412087364) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 595260903052748)) (.empty))
  (.node (.node (.leaf 62502219192810) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 210576654517639) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  135680940121370)) (.empty)) (.node (.node (.leaf 461806506937526) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 1874024251968218)) (.empty)) (.node (.node (.leaf
  49749247065740) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 133369393143224) (.empty))) (.node (.node (.leaf 105755618537706) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 47370266101262)) (.empty)) (.node (.node (.leaf
  2520760781041307) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  16284703981188) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 11404990578291)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  66330181643220)) (.empty)) (.node (.node (.leaf 348207379862886) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 95756065098862)) (.empty)) (.node (.node (.leaf
  115571726864813) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 99644420582280) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 39524179622521)) (.empty)) (.node (.node (.leaf 27477659478056) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 319671466040974)) (.empty)) (.node (.node
  (.leaf 66926826571038) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  30398910428610) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 138191872623168))
  (.empty)) (.node (.node (.leaf 86434292758332) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 45162608755092) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  105014920421078) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 202423048410249) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  92414519514456)) (.empty)) (.node (.node (.leaf 884728984514911) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 141034529176650) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.leaf 16085780654926) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1236824181662785)) (.empty)) (.node (.node (.leaf 70805969529842)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 124877663686414)) (.empty))
  (.node (.node (.leaf 215483690134884) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 31876017877167) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 99596811945541)) (.empty)) (.node (.node (.leaf 137064789534383)
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 4320990827223247))
  (.empty)) (.node (.node (.leaf 21191174895667) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 57029505612875) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 295493725956120)) (.empty)) (.node (.node (.leaf 40215962408476) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 162818547787727)) (.empty)) (.node (.node (.leaf
  486211629638288) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 32507116434528) (.empty))) (.node (.node (.leaf 49083541735550) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 82201452750589)) (.empty)) (.node (.node (.leaf
  397791124916802) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  61682717689437) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 65462665982857)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  105986502904048)) (.empty)) (.node (.node (.leaf 200961322320363) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 72864491122251)) (.empty)) (.node (.node (.leaf
  108702895380849) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 74038945791559)) (.empty)) (.node (.node (.leaf
  49716610210942) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  1514891536019771)) (.empty)) (.node (.node (.leaf 147385317889563) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 20910892626480) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.leaf 592976659544621)) (.empty)) (.node (.node (.leaf 112003252878776)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 54344879700983) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 49125926517472) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 321695354878352) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 114439249942406)) (.empty)) (.node (.node (.leaf 72016018952597)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 17174180179079) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 47785125902932) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 107244761711901)) (.empty)) (.node (.node
  (.leaf 55377123619161) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  2266942799435629)) (.empty)) (.node (.node (.leaf 69444232374450) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 28008987745065)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 26715466481594)) (.empty)) (.node
  (.node (.leaf 4068256773903868) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1817234178585509)) (.empty)) (.node (.node (.leaf 207042368038257) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 26648965064947) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 697266340827025)) (.empty)) (.node (.node (.leaf
  192229279456755) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  105843780010026)) (.empty)) (.node (.node (.leaf 73289165641720) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 139526696415766)
  (.empty))) (.node (.node (.leaf 124650947505435) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 76179227837748)) (.empty)) (.node (.node (.leaf 506627249031376) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 10036570416921) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 13473169178273) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 81368169083904)) (.empty)) (.node (.node (.leaf
  48858889706436) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  78597122794782)) (.empty)) (.node (.node (.leaf 73263775482601) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  54384987096444) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 64020043983942))
  (.empty)) (.node (.node (.leaf 85304404590264) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 372052390572887)) (.empty)) (.node (.node (.leaf 164303805023296)
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 34466256469125)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 155987143275900)) (.empty)) (.node
  (.node (.leaf 273253430828955) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  50567850994074) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 154240537203745) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  76833215519820)) (.empty)) (.node (.node (.leaf 221237068685668) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 19949471767061) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 91507499934651) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 73300526103590)) (.empty)) (.node (.node (.leaf 102636222676412) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 347359874677402)) (.empty)) (.node
  (.node (.leaf 179886717004326) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 40274562513514) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 36995315056714)) (.empty)) (.node (.node (.leaf 128980800967396) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 88898745523732) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 36804894127305) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 111106624867654) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 270629214377076)) (.empty)) (.node (.node (.leaf 43034806904606) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 145550132236746)) (.empty)) (.node
  (.node (.leaf 98625283756316) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 107291922155515) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 470027993340375)) (.empty)) (.node (.node (.leaf 698149783289043) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 125659783394785) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 39867892087750) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 3213492942630575)) (.empty)) (.node (.node (.leaf
  32088459214576) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  316445473568436)) (.empty)) (.node (.node (.leaf 63212694524509) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 308445770333706)) (.empty)) (.node (.node (.leaf 71295419577288) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 288568733405096)) (.empty))
  (.node (.node (.leaf 81613526647474) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.leaf 389700967200861) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  475386010786085)) (.empty)) (.node (.node (.leaf 113690132674503) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 40517815200040) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 12220430733830) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 838486938738545) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  245704381000408)) (.empty)) (.node (.node (.leaf 128825137924191) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 24176902129958) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 54417236640027) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 119584863502147)) (.empty)) (.node (.node (.leaf 22886299127240) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 1120537864055824)) (.empty)) (.node
  (.node (.leaf 116483354597282) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 48615427879433) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 35597143989216)) (.empty)) (.node (.node (.leaf 62695473987217) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 978230949270218)) (.empty))
  (.node (.node (.leaf 138006373924991) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 17287513470378) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  215684873697185)) (.empty)) (.node (.node (.leaf 58814331451247) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 63655970330845)) (.empty)) (.node (.node (.leaf
  72780311269363) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 43188875641450) (.empty))) (.node (.node (.leaf 69715574404606) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 185035871454505)) (.empty)) (.node (.node (.leaf
  6232303375383428) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  90338116909150) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 9935796083133)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  1432720235565856)) (.empty)) (.node (.node (.leaf 159277309636718) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 59569849010753)) (.empty)) (.node (.node (.leaf
  202761320736212) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 44604694956132) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 45090936687450)) (.empty)) (.node (.node (.leaf 97186386850904) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 293779059891999)) (.empty)) (.node (.node
  (.leaf 546017311579546) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 121736501905924) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  182765272373129)) (.empty)) (.node (.node (.leaf 446742254880794) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 27336629664459) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 804509838025221) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 21081233234913) (.empty))) (.node (.node (.leaf 291403698191812)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 151421881252598)) (.empty)) (.node
  (.node (.leaf 246743508329996) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  64246124577050) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 18876427905418)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  262596959911031)) (.empty)) (.node (.node (.leaf 40419515500095) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 195161175080666)) (.empty)) (.node (.node (.leaf
  51808099192163) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 65257489517274) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  63504942658356)) (.empty)) (.node (.node (.leaf 176086517984305) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 5143330361051588)) (.empty)) (.node (.node (.leaf
  20911403080080) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  41463379143142) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 175432304520678))
  (.empty)) (.node (.node (.leaf 60257817946059) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.leaf 687346108669176)) (.empty)) (.node (.node (.leaf 125703263224184) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 61580732139848)
  (.empty))) (.node (.node (.leaf 32106205201639) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 70028332350981)) (.empty)) (.node (.node (.leaf 769590569083556) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 34564419011091) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 14087240020399) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 413541596163045)) (.empty)) (.node (.node (.leaf
  68750884272970) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  50064456040948)) (.empty)) (.node (.node (.leaf 67258439206934) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 221359010514628)) (.empty)) (.node (.node (.leaf 47695741013088) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 2068917485608783)) (.empty)) (.node (.node
  (.leaf 93133290819189) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  173943495919816) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 882135726608493))
  (.empty)) (.node (.node (.leaf 127816731457976) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 28208397936653) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  19877266531621) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 214038400443588) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  42091544717973)) (.empty)) (.node (.node (.leaf 202178920016619) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 10814139651882) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 24008799792806) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 131896808857814)) (.empty)) (.node (.node (.leaf 107403058609565) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 223432049268020)) (.empty)) (.node
  (.node (.leaf 42475729007851) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 45902235459525) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 65295507091824)) (.empty)) (.node (.node (.leaf 413607330406728) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1356663418034813)) (.empty))
  (.node (.node (.leaf 17077063303298) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 35018706595166) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  664036283103110)) (.empty)) (.node (.node (.leaf 31436694745267) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 55420787908536)) (.empty)) (.node (.node (.leaf
  180722049135338) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 359904652750606) (.empty))) (.node (.node (.leaf 137794252169540) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 119499441034789)) (.empty)) (.node (.node (.leaf
  235516841418720) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  26404030203168) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 301190282653013)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  193528028703886)) (.empty)) (.node (.node (.leaf 124936145785724) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 68557574387748)) (.empty)) (.node (.node (.leaf
  135247440925054) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 34610324034511) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 47980604079687)) (.empty)) (.node (.node (.leaf 39843066052544) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 550254537332725)) (.empty)) (.node (.node
  (.leaf 256364807633051) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 101606187565074) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  189924795327711)) (.empty)) (.node (.node (.leaf 227143610402289) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 96844600499078)) (.empty)) (.node (.node (.leaf
  74686992706735) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 43951912327589) (.empty))) (.node (.node (.leaf 76480735512222) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 34398093600351)) (.empty)) (.node (.node (.leaf
  200156365591772) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  71849422064464) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 54793349646035)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  158467022431568)) (.empty)) (.node (.node (.leaf 251152515515070) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 330266787712805)) (.empty)) (.node (.node (.leaf
  133165262656589) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 18835167698650) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  86080019318120)) (.empty)) (.node (.node (.leaf 2751448823018903) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 30056550974954) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 23138723855757) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1588173772482043)) (.empty)) (.node (.node (.leaf 120670945388712) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 122450206686748)) (.empty)) (.node
  (.node (.leaf 625617807352100) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 146537302640987) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 159607496612729)) (.empty)) (.node (.node (.leaf 128205587021832) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 12221618769837) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 10265212712308) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 451683179962747)) (.empty)) (.node (.node (.leaf
  41462347970006) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  189854407634144)) (.empty)) (.node (.node (.leaf 66606605422976) (.empty)) (.empty)))
  (.empty))))))))

/-- Certificate definition `quadTree3Val`. -/
def quadTree3Val : NatTree :=
  .node
    (.node (.node quadSub3_0 quadSub3_1) (.node quadSub3_2 quadSub3_3))
    (.node (.node quadSub3_4 quadSub3_5) (.node quadSub3_6 quadSub3_7))

theorem quadTree3Val_def :
    quadTree3Val =
      .node
        (.node (.node quadSub3_0 quadSub3_1) (.node quadSub3_2 quadSub3_3))
        (.node (.node quadSub3_4 quadSub3_5) (.node quadSub3_6 quadSub3_7)) := rfl

end Papers.arxiv_2110_07264
