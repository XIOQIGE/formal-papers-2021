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
# Precomputed 15-slice sum tree 3 (part A)
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadSub3_0`. -/
def quadSub3_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 114600386966196)) (.empty)) (.node (.node (.leaf 44807762486943) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 964295141106040)) (.empty)) (.node (.node
  (.leaf 73736610599510) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.leaf
  77346307705544) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 420130367907465))
  (.empty)) (.node (.node (.leaf 74179676125689) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 33985089059687) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  12340257050070) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 39321431732191) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  62838369087392)) (.empty)) (.node (.node (.leaf 400352998718041) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 19490948187145) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 79012053302478) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 473784415719570)) (.empty)) (.node (.node (.leaf 197498231455790) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 159408958824492)) (.empty)) (.node
  (.node (.leaf 192459943039375) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 26798666755300) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 21719173512475)) (.empty)) (.node (.node (.leaf 65534134286125) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 573865994200699)) (.empty))
  (.node (.node (.leaf 136164344301812) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 30451394747428) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  89990853182190)) (.empty)) (.node (.node (.leaf 425651367657464) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 95907389377633)) (.empty)) (.node (.node (.leaf
  37277276452236) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 136669588375396) (.empty))) (.node (.node (.leaf 230659435900721) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 59214496219271)) (.empty)) (.node (.node (.leaf
  258605465948892) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  54896783128162) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 27949060361295)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  116921458481702)) (.empty)) (.node (.node (.leaf 195903111240924) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 1366565319506391)) (.empty)) (.node (.node (.leaf
  66588222043279) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 57536851221259)) (.empty)) (.node (.node (.leaf
  211856956034943) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  11229347527666085)) (.empty)) (.node (.node (.leaf 144397152372195) (.empty)) (.empty)))))
  (.node (.node (.node (.empty) (.node (.node (.leaf 52241862957225) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 1337330008086458)) (.empty)) (.node (.node (.leaf 342493565254636)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 85993507134697) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 17040904025952) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 106636241862434) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 29002995435024)) (.empty)) (.node (.node (.leaf 77867518401791)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 14003437967322) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 30561182724488) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 203810431295178)) (.empty)) (.node (.node
  (.leaf 39163007163685) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  247619280019441)) (.empty)) (.node (.node (.leaf 85679104613725) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 24690962332522)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 132104655916077)) (.empty)) (.node
  (.node (.leaf 532602921930181) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 721873254429917)) (.empty)) (.node (.node (.leaf 34595226903333) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 33473022261890) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 381162240397710)) (.empty)) (.node (.node (.leaf
  61583893257389) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  42007734905314)) (.empty)) (.node (.node (.leaf 142208044916474) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 168640103464455)
  (.empty))) (.node (.node (.leaf 200705828738970) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 181842979074034)) (.empty)) (.node (.node (.leaf 249112536480131) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 31994513804083) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 49537582113456) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 103039517242581)) (.empty)) (.node (.node (.leaf
  51815075519704) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  130754555545532)) (.empty)) (.node (.node (.leaf 236999633754117) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 357740866630382)) (.empty)) (.node (.node (.leaf 37988035668850) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 439127872476134)) (.empty)) (.node (.node
  (.leaf 128189186782359) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 202964825154180) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  248720051013075)) (.empty)) (.node (.node (.leaf 69709869415261) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 47777594496367) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 36936603807156) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 293299737164025) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  84946321558555)) (.empty)) (.node (.node (.leaf 75573830146849) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 42489172053406) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 43317608249782) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 208159475969940)) (.empty)) (.node (.node (.leaf 34259946815145) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 294509671368613)) (.empty)) (.node
  (.node (.leaf 161035920528519) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 30035916259319) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 116689027223661)) (.empty)) (.node (.node (.leaf 120745287538830) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 730554309863653)) (.empty))
  (.node (.node (.leaf 39204595572200) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 37787190517532) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  113505585068534)) (.empty)) (.node (.node (.leaf 116108192374786) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 176102291262320)) (.empty)) (.node (.node (.leaf
  41488839252891) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 30605266335677) (.empty))) (.node (.node (.leaf 40609717584737) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 60514942743411)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 20833174922802) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 18267177329835) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 299958355189060)) (.empty)) (.node (.node (.leaf 443787140884680) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 34772557701928)) (.empty)) (.node (.node
  (.leaf 576248675876774) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 126322961488056) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 48568704374705)) (.empty)) (.node (.node (.leaf 35718208853686) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 349497846780322)) (.empty))
  (.node (.node (.leaf 200440563548306) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 59476239355297) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  278318060033831)) (.empty)) (.node (.node (.leaf 122991936191200) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 24373090879264) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 32924985867372) (.empty))) (.node (.node
  (.leaf 189120943079112) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  102308029457962)) (.empty)) (.node (.node (.leaf 503945867305522) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 28044081426021) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 15964934096648) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 178087163601626)) (.empty)) (.node (.node (.leaf 25380646595079) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 127415753498380)) (.empty)) (.node
  (.node (.leaf 117238955521770) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 47289981998283) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 207888106536774)) (.empty)) (.node (.node (.leaf 138737637780178) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 23676778179302792)) (.empty))
  (.node (.node (.leaf 22474794509649) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 155893684593369) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  583372767313167)) (.empty)) (.node (.node (.leaf 32687236768092) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 2102282157043512)) (.empty)) (.node (.node (.leaf
  268219272645103) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 127547316916720) (.empty))) (.node (.node (.leaf 45651621920384) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 145210315264230)) (.empty)) (.node (.node (.leaf
  461873421073601) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  17956836275453) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 24996123117533)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  165465635969327)) (.empty)) (.node (.node (.leaf 100431557331802) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 62728951155218)) (.empty)) (.node (.node (.leaf
  29760794966672) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 248049947981117)) (.empty)) (.node (.node
  (.leaf 115444705371030) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 375083952079732)) (.empty)) (.node (.node (.leaf 63210157607095) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 565201815398221) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 894601908980689)) (.empty)) (.node (.node (.leaf 50771324701178)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 29569027313220) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 39357985383618) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 25645789061275) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 152197498909746)) (.empty)) (.node (.node (.leaf 244288267898471)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 25255742909173) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 23176686621841) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 383435949411929)) (.empty)) (.node (.node
  (.leaf 91499552772811) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  148433270188629)) (.empty)) (.node (.node (.leaf 295157063767164) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 37340557704365)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 253844508652652)) (.empty)) (.node
  (.node (.leaf 51784135892272) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 2729863966119460)) (.empty)) (.node (.node (.leaf 37200420481788) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 112068718148086) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 492043016277981)) (.empty)) (.node (.node (.leaf
  588929928539385) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  281417978452699)) (.empty)) (.node (.node (.leaf 165980760409494) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 65580461650886) (.empty)))
  (.node (.node (.leaf 57327204913877) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  87198158903767)) (.empty)) (.node (.node (.leaf 651869132909321) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 24642575206210) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 19554834796214) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 75758943988947)) (.empty)) (.node (.node (.leaf 108167228783029) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 53903475259769)) (.empty)) (.node (.node
  (.leaf 42532609418060) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 42575917979531) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 75865694601330)) (.empty)) (.node (.node (.leaf 21592706381446) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 305379787253610)) (.empty))
  (.node (.node (.leaf 128387575719347) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 80345368680280) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  262646597532143)) (.empty)) (.node (.node (.leaf 106782910962542) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 19994459078715) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 37566198509516) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 128353130796878) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  40107649413631)) (.empty)) (.node (.node (.leaf 3326466902219507) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 29618094727096) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 56840032737560) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 230626651291288)) (.empty)) (.node (.node (.leaf 236017187049418) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 135660030175365)) (.empty)) (.node
  (.node (.leaf 67566340556707) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 18500233212705) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 36365157750107)) (.empty)) (.node (.node (.leaf 212863824221010) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 10708747731511597)) (.empty))
  (.node (.node (.leaf 32350596396434) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 29658725873399) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  323330716336810)) (.empty)) (.node (.node (.leaf 44264250315550) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 61445099384735)) (.empty)) (.node (.node (.leaf
  626347193897154) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 75072528021490) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  120082382408571)) (.empty)) (.node (.node (.leaf 266276344363694) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 33697566165721) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 33985194668668) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 88803583153645)) (.empty)) (.node (.node (.leaf 135254937870254) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 191410413003882)) (.empty)) (.node
  (.node (.leaf 90375316613783) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 155134140156016)) (.empty)) (.node
  (.node (.leaf 99180779827008) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 422317841581667)) (.empty)) (.node (.node (.leaf 222414950783196) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 34384178517928) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 190837723807719)) (.empty)) (.node (.node (.leaf
  217204729093557) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  25183985995434) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 22295209483414)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  838472139882828) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 323276556050412))
  (.empty)) (.node (.node (.leaf 54532072569909) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 45231675218586) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  26768386502978) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 205716497252743)) (.empty)) (.node (.node (.leaf 105179767894526) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 19337085972106108)) (.empty)) (.node (.node (.leaf
  77601563676806) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 88397899445304) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  39220039812832)) (.empty)) (.node (.node (.leaf 738677785542089) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 799001162158697)) (.empty)) (.node (.node (.leaf
  155443319526817) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  47201449521714) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 484523027650942))
  (.empty)) (.node (.node (.leaf 48689650447566) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.leaf 60400258811412)) (.empty)) (.node (.node (.leaf 39327327639366) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 43836908658914)
  (.empty))) (.node (.node (.leaf 85439567920279) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 115879858316984)) (.empty)) (.node (.node (.leaf 601120615608043) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 22142616488410) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 21684776349087) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 259279736778721)) (.empty)) (.node (.node (.leaf
  34451866274132) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  48638810242563)) (.empty)) (.node (.node (.leaf 133681154473406) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  24379232108965) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 35058983669549))
  (.empty)) (.node (.node (.leaf 47694838219115) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 227655861222625)) (.empty)) (.node (.node (.leaf 468148974207039)
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 23240987935227)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 158550045175673)) (.empty)) (.node
  (.node (.leaf 181312363252578) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  35178855745937) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 105426499417744) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  110208375479976)) (.empty)) (.node (.node (.leaf 293722951121738) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 37973236284761) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 29675176123972) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 125619240371078)) (.empty)) (.node (.node (.leaf 75741045021377) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 242831131180206)) (.empty)) (.node
  (.node (.leaf 177772920541667) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 61077569105178) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 22852598201694)) (.empty)) (.node (.node (.leaf 126098986803942) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 42858646247382) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 18532931308879) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 51451194280263) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 237310748727969)) (.empty)) (.node (.node (.leaf 19690180686950) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 298620065715655)) (.empty)) (.node (.node (.leaf
  155258341766553) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 88511130481385) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  173447771734832)) (.empty)) (.node (.node (.leaf 2787296135446663) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 63616239019852) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 26464274602737) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 8311355961008228)) (.empty)) (.node (.node (.leaf 56817662388759) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 83790871976632)) (.empty)) (.node (.node
  (.leaf 272978036802646) (.empty)) (.empty))) (.empty))))))))

/-- Certificate definition `quadSub3_1`. -/
def quadSub3_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 442823847744581)) (.empty)) (.node (.node (.leaf 114063371330504) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 892769411826252)) (.empty)) (.node (.node
  (.leaf 93289017197993) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.leaf
  151272599096893) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 4388158500503976))
  (.empty)) (.node (.node (.leaf 55448345240463) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 24901385265777) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  22576125884596) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 22296054998769) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  47451064816557)) (.empty)) (.node (.node (.leaf 171124881002479) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 26751192639720) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 40982559529238) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 204624635063074)) (.empty)) (.node (.node (.leaf 48615154731999) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 125935455891264)) (.empty)) (.node
  (.node (.leaf 76817076133337) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 19244871815863) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 35467997899168)) (.empty)) (.node (.node (.leaf 130913944021483) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 613923061061881)) (.empty))
  (.node (.node (.leaf 70268414273219) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 31503844156705) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  179223174037571)) (.empty)) (.node (.node (.leaf 175657699266096) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 269545213760042)) (.empty)) (.node (.node (.leaf
  68575783426446) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 658592914463760) (.empty))) (.node (.node (.leaf 66147864625436) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 41641673080350)) (.empty)) (.node (.node (.leaf
  1267454799194053) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  37992976804892) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 54751899623156)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  98580011590391)) (.empty)) (.node (.node (.leaf 435307332660061) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 85341959998422)) (.empty)) (.node (.node (.leaf
  53244731086920) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 126707520278630) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 164334810418008)) (.empty)) (.node (.node (.leaf 36127030466748) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1194132704002411)) (.empty))
  (.node (.node (.leaf 141884486906414) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 70275656417279) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  602062918683095)) (.empty)) (.node (.node (.leaf 302528135626885) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 35560913828129) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 20003259682922) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 155720732643116) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  33153498910636)) (.empty)) (.node (.node (.leaf 124761140185700) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 18260990663709) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 22034070903577) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 310475544463061)) (.empty)) (.node (.node (.leaf 98127800096437) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 438086961930511)) (.empty)) (.node
  (.node (.leaf 47221553174367) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 16813838245100) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 95911797019329)) (.empty)) (.node (.node (.leaf 967201343111732) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 8812452368558397)) (.empty))
  (.node (.node (.leaf 64498851835287) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 50395568918240) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  299763638623009)) (.empty)) (.node (.node (.leaf 214470643128795) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 45215709074058)) (.empty)) (.node (.node (.leaf
  5902724799043253) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 88872083858552) (.empty))) (.node (.node (.leaf 114712393145149) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 50868659467844)) (.empty)) (.node (.node (.leaf
  206848168519391) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  16798023075830) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 19433789595248)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  102242853856809)) (.empty)) (.node (.node (.leaf 55905956573715) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 90523662538460)) (.empty)) (.node (.node (.leaf
  69978989440731) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 254726442934478)) (.empty)) (.node (.node (.leaf
  37394563067027) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  953554013312520)) (.empty)) (.node (.node (.leaf 921586576894157) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.leaf 828762336786759) (.empty))) (.node (.node (.leaf
  42421681393446) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 193661238522982))
  (.empty)) (.node (.node (.leaf 374129844785168) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 61060232593816) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  85929078927862) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 601529946533193) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  192749757589509)) (.empty)) (.node (.node (.leaf 63046841087144) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 25488612231816) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 26932522413505) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 257621829889533)) (.empty)) (.node (.node (.leaf 70860618513902) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 1553536458279860)) (.empty)) (.node
  (.node (.leaf 47907571427235) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 41883002144903) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 39212716896696)) (.empty)) (.node (.node (.leaf 196511774391673) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 940642778571974)) (.empty))
  (.node (.node (.leaf 35665889752841) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 64308139172712) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  269250424942556)) (.empty)) (.node (.node (.leaf 58886183675486) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 302195836359472)) (.empty)) (.node (.node (.leaf
  32138994034812) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 29343763396329) (.empty))) (.node (.node (.leaf 63976462497966) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 35679380960584)) (.empty)) (.node (.node (.leaf
  3322494134811213) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  30198514526092) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 19637569734202)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  139468807340151)) (.empty)) (.node (.node (.leaf 39568258009714) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 42351582892927)) (.empty)) (.node (.node (.leaf
  351506826630847) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 44222023987263) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 24473961416953)) (.empty)) (.node (.node (.leaf 23961185211470) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 282852131203263)) (.empty)) (.node (.node
  (.leaf 361307186040272) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 40462441559709) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  127272041264920)) (.empty)) (.node (.node (.leaf 80371716985586) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 19174187610510) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 33967895462156) (.empty))) (.node (.node
  (.leaf 179620938905894) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  662291613858157)) (.empty)) (.node (.node (.leaf 702520863941986) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 69757201238608) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 30972968054579) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 353814029987473)) (.empty)) (.node (.node (.leaf 43249491467632) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 260812366605872)) (.empty)) (.node
  (.node (.leaf 621029631651004) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 261800186421612) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 53754181122302)) (.empty)) (.node (.node (.leaf 188915361682084) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 73357269840029) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 35847922118613) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 93534603921208) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 580497854419116)) (.empty)) (.node (.node (.leaf 30850588359576) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 557139709023263)) (.empty)) (.node (.node (.leaf
  109989320061381) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 58032025495090) (.empty))) (.node (.node (.leaf 52561452705342) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 81708575029939)) (.empty)) (.node (.node (.leaf
  801752352518073) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  38535963504707) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 14180024881605)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  322516427007760)) (.empty)) (.node (.node (.leaf 138299457911804) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 90918888914994)) (.empty)) (.node (.node (.leaf
  71032770077544) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 110327268013832)) (.empty)) (.node (.node
  (.leaf 77440272439613) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 382445662794153)) (.empty)) (.node (.node (.leaf 38409918082637) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 402885641049118) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 361998419339112)) (.empty)) (.node (.node (.leaf 58985918797040)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 29789547029276) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 22356361628346) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 31526590003773) (.empty))) (.node (.node
  (.leaf 1237642147098874) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  302026827637569)) (.empty)) (.node (.node (.leaf 411311773611486) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 98846127466314) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 56035800516543) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 548460589511195)) (.empty)) (.node (.node (.leaf 33958974403964) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 602987379654260)) (.empty)) (.node
  (.node (.leaf 1208533862141316) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 50402230177185) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 58684752625888)) (.empty)) (.node (.node (.leaf 62075437854787) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1755954871982232)) (.empty))
  (.node (.node (.leaf 30325275138438) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 53271290059608) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  228213537763341)) (.empty)) (.node (.node (.leaf 190037685113909) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 128339634219734)) (.empty)) (.node (.node (.leaf
  37930270824038) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 49374330879513) (.empty))) (.node (.node (.leaf 39051821022850) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 109679529250496)) (.empty)) (.node (.node (.leaf
  3721958893438659) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  22520314641829) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 26705223413342)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  160319120746040)) (.empty)) (.node (.node (.leaf 270943187928917) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 38066296124283)) (.empty)) (.node (.node (.leaf
  48625304365751) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 76630027159796) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 278080905789666)) (.empty)) (.node (.node (.leaf 33874792467516) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 517588113824054)) (.empty)) (.node (.node
  (.leaf 85910064288502) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  339706270468678) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 658295055081212))
  (.empty)) (.node (.node (.leaf 157421334199318) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 38538369923141) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  63634035615168) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 38085721435199) (.empty))) (.node (.node (.leaf 83198620325731) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.leaf 45393832193361)) (.empty)) (.node (.node (.leaf
  956333248104011) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  15855144475459) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 34502865216628)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  90974182914534)) (.empty)) (.node (.node (.leaf 60632741659252) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 111821738915338)) (.empty)) (.node (.node (.leaf
  159114053313012) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 32556203619882) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  89709344305605)) (.empty)) (.node (.node (.leaf 92358062229395) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 3165184606674681)) (.empty)) (.node (.node (.leaf
  17714193947400) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  54233221647499) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 256967136967854))
  (.empty)) (.node (.node (.leaf 22081082856813) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.leaf 95130769363206)) (.empty)) (.node (.node (.leaf 446376199906786) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  125171213501176) (.empty))) (.node (.node (.leaf 48416898905894) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 161301317823805)) (.empty)) (.node (.node (.leaf 593075302834040)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 35003277586511) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 62085122712950) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 106371701319943)) (.empty)) (.node (.node
  (.leaf 549793844391630) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  160000634996950)) (.empty)) (.node (.node (.leaf 51147017281353) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 69638538156590)) (.empty)) (.node (.node (.leaf 52952473726965) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1838883647600328)) (.empty)) (.node (.node
  (.leaf 58914758274738) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  29952434839846) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 187156701385974))
  (.empty)) (.node (.node (.leaf 149322902229386) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 44650312860802) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  23624541069236) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.leaf 213526227714135) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  33253096288986)) (.empty)) (.node (.node (.leaf 59192387603815) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 25718407695178) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 22401039793198) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 216008724743053)) (.empty)) (.node (.node (.leaf 101069505512479) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 1215832911241728)) (.empty)) (.node
  (.node (.leaf 108877418934533) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 25480345018372) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 89630176676315)) (.empty)) (.node (.node (.leaf 213032849872193) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 520235733094662)) (.empty))
  (.node (.node (.leaf 63866876921256) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 24086337797870) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  293975317075167)) (.empty)) (.node (.node (.leaf 124551629722535) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 50685139076254)) (.empty)) (.node (.node (.leaf
  73691660256389) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 49895449930888) (.empty))) (.node (.node (.leaf 963605268941603) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 738973813369955)) (.empty)) (.node (.node (.leaf
  1096495627375585) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  61546484086935) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 33340118074043)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  557084903612243)) (.empty)) (.node (.node (.leaf 41952557836524) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 236993598458908)) (.empty)) (.node (.node (.leaf
  559520145162203) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 41405135651950) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 33046148904356)) (.empty)) (.node (.node (.leaf 228216322725084) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 386814265135368)) (.empty)) (.node (.node
  (.leaf 4428583572641818) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 21056151168940) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  169907283184312)) (.empty)) (.node (.node (.leaf 779685823891824) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 69705369459924) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 81537008960052) (.empty))) (.node (.node
  (.leaf 123941776380617) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  164722695662805)) (.empty)) (.node (.node (.leaf 217390728590208) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 21623446889408) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 14797227772804) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 64439396378784)) (.empty)) (.node (.node (.leaf 58074057541289) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 368682646363227)) (.empty)) (.node
  (.node (.leaf 70770532683299) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 52937148985237) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 38579979821363)) (.empty)) (.node (.node (.leaf 372807600577570) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 22944600124839) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 32862615823151) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 151971035369738) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 516315432078402)) (.empty)) (.node (.node (.leaf 32642342778081) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 384553650769283)) (.empty)) (.node
  (.node (.leaf 170565923250724) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 114840327249252) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 397115112469461)) (.empty)) (.node (.node (.leaf 119760857838083) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 24580627647118) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 16121935497097) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 1585104237301190)) (.empty)) (.node (.node (.leaf
  39535393414343) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  53472031823464)) (.empty)) (.node (.node (.leaf 112095400650523) (.empty)) (.empty)))
  (.empty))))))))

/-- Certificate definition `quadSub3_2`. -/
def quadSub3_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 59529568388977)) (.empty)) (.node (.node (.leaf 79748863444150) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 745270720204194)) (.empty)) (.node (.node
  (.leaf 74801839013978) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.leaf
  95800786648996) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 553089427195038))
  (.empty)) (.node (.node (.leaf 155594751393555) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 17149142522913) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  21175945064408) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 31069574131072) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  150688831115689)) (.empty)) (.node (.node (.leaf 235878900135727) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 38966307977503) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 15346119034746) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1090468319277889)) (.empty)) (.node (.node (.leaf 62391171403196) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 240342419405651)) (.empty)) (.node
  (.node (.leaf 154521275495098) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 49712871927736) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 23552191796534)) (.empty)) (.node (.node (.leaf 68382143707359) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 384679403735383)) (.empty))
  (.node (.node (.leaf 68833596986087) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 25187667092702) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  101807121097856)) (.empty)) (.node (.node (.leaf 159141255283229) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 145436337122818)) (.empty)) (.node (.node (.leaf
  24144384700987) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 100195661194511) (.empty))) (.node (.node (.leaf 97602772680603) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 52837200100465)) (.empty)) (.node (.node (.leaf
  794797472145467) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  198425677983438) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 31787023358495)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  358608354450923)) (.empty)) (.node (.node (.leaf 348319366208158) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 129799283892628)) (.empty)) (.node (.node (.leaf
  518100355324782) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 43153992581865)) (.empty)) (.node (.node (.leaf
  43367478299529) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  542358858586237)) (.empty)) (.node (.node (.leaf 382310978579041) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 41623708483323) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.leaf 264126369820850)) (.empty)) (.node (.node (.leaf 457350536123074)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 15708924239568) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 99064708036270) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 117573349503592) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 64957181266984)) (.empty)) (.node (.node (.leaf 76243462698281)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 31995723648027) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 16140246204471) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 403462800980372)) (.empty)) (.node (.node
  (.leaf 36807965991438) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  404688050739111)) (.empty)) (.node (.node (.leaf 147860907712390) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 36403339920496)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 615103690430336)) (.empty)) (.node
  (.node (.leaf 146478238561504) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 864383750429788)) (.empty)) (.node (.node (.leaf 45348493680584) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 139830433124784) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 473865232516740)) (.empty)) (.node (.node (.leaf
  74774940545960) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  273833071005628)) (.empty)) (.node (.node (.leaf 252160402398240) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 50936828547645) (.empty)))
  (.node (.node (.leaf 84885961867233) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  42625246411356)) (.empty)) (.node (.node (.leaf 346237304788690) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 19816214190777) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 30459176481422) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 86532608894484)) (.empty)) (.node (.node (.leaf 179187537020025) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 51679994605728)) (.empty)) (.node (.node
  (.leaf 123074892700247) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1580892268207183)) (.empty)) (.node (.node
  (.leaf 45053331899985) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 1257548603709528)) (.empty)) (.node (.node (.leaf 61034768773871) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 455386584338875) (.empty))) (.node (.node
  (.leaf 137041714542884) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  1495374010027453)) (.empty)) (.node (.node (.leaf 95972332065059) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 278750910231428) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.leaf 19871770062169) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.leaf 273735514481825) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 52572009956230)) (.empty)) (.node (.node (.leaf 56925574216563) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 16054298080422) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 54314855775176) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 141031171022757)) (.empty)) (.node (.node (.leaf
  104403145940062) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  225177820307251)) (.empty)) (.node (.node (.leaf 45198675020723) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 17736792915416)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 30617945073465)) (.empty)) (.node
  (.node (.leaf 152694399685247) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 3035722810373944)) (.empty)) (.node (.node (.leaf 31367880666079) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 42352087833882) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 178262960910644)) (.empty)) (.node (.node (.leaf
  157388283513617) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  89112539236898)) (.empty)) (.node (.node (.leaf 61669826712830) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 163930295142387) (.empty))) (.node
  (.node (.leaf 105931290992338) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  50804077350678)) (.empty)) (.node (.node (.leaf 1326353604930555) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 14712678101772) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 24334440805116) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 201571047916108)) (.empty)) (.node (.node (.leaf 49562687962510) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 76033061196343)) (.empty)) (.node (.node
  (.leaf 123958893063473) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 21637080735650) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 28132822261216)) (.empty)) (.node (.node (.leaf 97030676090149) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 366210862207574)) (.empty))
  (.node (.node (.leaf 178769864609522) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 36792622040744) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  230396687684862)) (.empty)) (.node (.node (.leaf 95303022889321) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 42327500916806) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 63804773826540) (.empty))) (.node (.node
  (.leaf 264534872084333) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  150304901371962)) (.empty)) (.node (.node (.leaf 545024724137707) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 12719203256024) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 83903729294537) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 63271756454540)) (.empty)) (.node (.node (.leaf 33225897363927) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 187709326259499)) (.empty)) (.node
  (.node (.leaf 145826313935658) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 77235044329684) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 25820551307971)) (.empty)) (.node (.node (.leaf 930763696758588) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 126738169134072) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 77862839452823) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 30572419472275) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 651489700776228)) (.empty)) (.node (.node (.leaf 415307684986991) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 347319256946871)) (.empty)) (.node (.node (.leaf
  158934662084646) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 86663466565450) (.empty))) (.node (.node (.leaf 64608382292728) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 292273480261896)) (.empty)) (.node (.node (.leaf
  319655675071343) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  21947963387068) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 17217392922395)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  167955913974473)) (.empty)) (.node (.node (.leaf 89935652032211) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 201261798983028)) (.empty)) (.node (.node (.leaf
  31715261807958) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 103962872807741)) (.empty)) (.node (.node
  (.leaf 86662503297250) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 746422788304968)) (.empty)) (.node (.node (.leaf 53811903036980) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.leaf 107691104114360) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 400652133790327)) (.empty)) (.node (.node (.leaf 111498558892437)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 41750198596465) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 27131679923734) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 34653439089807) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.leaf 262184474424369)) (.empty)) (.node (.node (.leaf 120022351264406)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 35687160746532) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 35169864140638) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 422649490811122)) (.empty)) (.node (.node
  (.leaf 26184536608230) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  447470118123415)) (.empty)) (.node (.node (.leaf 91700710857530) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 54862818200539)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 80210176209176)) (.empty)) (.node
  (.node (.leaf 71455645938902) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 2278188019088948)) (.empty)) (.node (.node (.leaf 186292453572296) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 29689389868883) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 84471216771349)) (.empty)) (.node (.node (.leaf
  1169734939334389) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  167242367087011)) (.empty)) (.node (.node (.leaf 52509131055838) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 43871968942443) (.empty)))
  (.node (.node (.leaf 90889454013755) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  81339868245339)) (.empty)) (.node (.node (.leaf 494270322132166) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 35639645635123) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 14533540732261) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 130966152452104)) (.empty)) (.node (.node (.leaf 67964905017002) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 107028430480845)) (.empty)) (.node
  (.node (.leaf 39615352512738) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 45504390289284) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.leaf 98083537107065)) (.empty)) (.node (.node (.leaf 79464246538271) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 456182142661020)) (.empty))
  (.node (.node (.leaf 261556185803488) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 70408287569142) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  453487946498525)) (.empty)) (.node (.node (.leaf 372586044840636) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 25994720009100) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 35309419545563) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 110734122942475) (.empty))) (.node (.node (.leaf 272434533667097)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 133943944479988)) (.empty)) (.node
  (.node (.leaf 570028589563714) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  20116681221806) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 39688352507090)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  148250866584348)) (.empty)) (.node (.node (.leaf 28839814704750) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 175743567989196)) (.empty)) (.node (.node (.leaf
  55310482851933) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 52169568523375) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  34232212957209)) (.empty)) (.node (.node (.leaf 104534195471757) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 1769175332067914)) (.empty)) (.node (.node (.leaf
  31333939174330) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  36360835383880) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 168304272086771))
  (.empty)) (.node (.node (.leaf 25562192084743) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.leaf 59194871989415)) (.empty)) (.node (.node (.leaf 357545590829080) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 77555228624001)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 435530574015008)) (.empty)) (.node
  (.node (.leaf 404154093488246) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  712829309369181) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 12313752731726)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  602686471232975)) (.empty)) (.node (.node (.leaf 196991732386435) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 240036044740589)) (.empty)) (.node (.node (.leaf
  327370132067154) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 208702916039374)) (.empty)) (.node (.node (.leaf
  55154745049706) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  333700618462331)) (.empty)) (.node (.node (.leaf 48043526624446) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 61802509204956) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.leaf 163175059471411)) (.empty)) (.node (.node (.leaf 84154444616583)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 28437736895130) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 18982528006922) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 119363548900429) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 42287177495559)) (.empty)) (.node (.node (.leaf 368521924874786)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 39372267248477) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 32752294685004) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 273918190779384)) (.empty)) (.node (.node
  (.leaf 499716924901834) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  511407901373547)) (.empty)) (.node (.node (.leaf 370720846278663) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 37127524680097)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 132342302916351)) (.empty)) (.node
  (.node (.leaf 469956929125468) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1640200327079971)) (.empty)) (.node (.node (.leaf 32939862871065) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 38973688074074) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 731824661613495)) (.empty)) (.node (.node (.leaf
  36080446419791) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  45401732447652)) (.empty)) (.node (.node (.leaf 132920873161996) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 37377477012622) (.empty)))
  (.node (.node (.leaf 131887219978160) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  53541974619832)) (.empty)) (.node (.node (.leaf 1034873927279350) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 19800268757871) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 38902917236916) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 125495836875314)) (.empty)) (.node (.node (.leaf 80499624721423) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 67697934679986)) (.empty)) (.node (.node
  (.leaf 339304498246609) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 29117092222220) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 424607431282050)) (.empty)) (.node (.node (.leaf 58513582914410) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 312436261667588)) (.empty))
  (.node (.node (.leaf 519269461587233) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 118719060616096) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  532320553947364)) (.empty)) (.node (.node (.leaf 96189505360525) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 55028690686188) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 66512603407796) (.empty))) (.node (.node
  (.leaf 57474600643693) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  107901750178106)) (.empty)) (.node (.node (.leaf 411504954360987) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 24235913015845) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 71424337204701) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 74666711623269)) (.empty)) (.node (.node (.leaf 184887094565016) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 166522746644609)) (.empty)) (.node
  (.node (.leaf 82596445942360) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 35740406347788) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 29568344563500)) (.empty)) (.node (.node (.leaf 192632088763714) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 72266054621597) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 22194602431574) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 90312588226902) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.leaf 1505286457747155)) (.empty)) (.node (.node (.leaf 21540520093002) (.empty)) (.empty))))
  (.node (.node (.node (.node (.empty) (.leaf 303849150604200)) (.empty)) (.node (.node (.leaf
  163578465826220) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 459545172734979) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  155681678527539)) (.empty)) (.node (.node (.leaf 178947947229259) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 21225784234471) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 58933394521779) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1214651847665508)) (.empty)) (.node (.node (.leaf 50752036966254) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 63554198820824)) (.empty)) (.node (.node
  (.leaf 37804113400053) (.empty)) (.empty))) (.empty))))))))

/-- Certificate definition `quadSub3_3`. -/
def quadSub3_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 72916587622452)) (.empty)) (.node (.node (.leaf 553586148046172) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 557781277396692)) (.empty)) (.node (.node
  (.leaf 315573290900572) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.leaf 83288084346532) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  1482337991509957)) (.empty)) (.node (.node (.leaf 341582348385010) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 36230513149664) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 34480265969407) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 46286985565615) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  81308643019464)) (.empty)) (.node (.node (.leaf 95340702126874) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 21532109894680) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 26234898501192) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 243197332327043)) (.empty)) (.node (.node (.leaf 51027865204929) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 203145975736182)) (.empty)) (.node
  (.node (.leaf 61826093403582) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 31073787714633) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 42855121722952)) (.empty)) (.node (.node (.leaf 38389810208128) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 570961861664068)) (.empty))
  (.node (.node (.leaf 126204069432488) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 45686242607096) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  79279943374310)) (.empty)) (.node (.node (.leaf 374043031404560) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 398902760711792)) (.empty)) (.node (.node (.leaf
  35336292817731) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 102086825380256) (.empty))) (.node (.node (.leaf 49248290131100) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 151244193135265)) (.empty)) (.node (.node (.leaf
  1192073405019358) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  44610198543876) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 17568116448441)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  186994299478178)) (.empty)) (.node (.node (.leaf 262497771524618) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 52002177499819)) (.empty)) (.node (.node (.leaf
  100850592603875) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 74805999498391) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.leaf 85409063951197)) (.empty)) (.node (.node (.leaf 23708723874225) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 270291611290335)) (.empty)) (.node (.node
  (.leaf 131409756118063) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 47218982944936) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  174422994987535)) (.empty)) (.node (.node (.leaf 165220385673274) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 23923720628806) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 62723915138761) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 681271017474445) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  293445031680820)) (.empty)) (.node (.node (.leaf 185068071691524) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 66506701026351) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 19019959311335) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1590182156648637)) (.empty)) (.node (.node (.leaf 32747108887451) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 429436679847748)) (.empty)) (.node
  (.node (.leaf 60715838040150) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 93929260715968) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 66065925465818)) (.empty)) (.node (.node (.leaf 114957546461494) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2310955050959104)) (.empty))
  (.node (.node (.leaf 50630231692377) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 35537431875695) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  197052027939541)) (.empty)) (.node (.node (.leaf 54432310813456) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 124109705383035)) (.empty)) (.node (.node (.leaf
  658906405687295) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 41236487808378) (.empty))) (.node (.node (.leaf 97775748432927) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 95731375172197)) (.empty)) (.node (.node (.leaf
  386149706664628) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  81643912823053) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 21817659822192)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  174818694379303)) (.empty)) (.node (.node (.leaf 64313355424095) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 117727792788594)) (.empty)) (.node (.node (.leaf
  219748901727584) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 178430740040707)) (.empty)) (.node (.node (.leaf
  28741707436955) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  812542282369062)) (.empty)) (.node (.node (.leaf 70701032946068) (.empty)) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 46712817293989) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.leaf 354254894255546)) (.empty)) (.node (.node (.leaf 107049696938626)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 38333004544600) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 31603905935537) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 156745674824758) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 74209037837137)) (.empty)) (.node (.node (.leaf 120707359018769)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 31201238524762) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 37651994853138) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 143196909003343)) (.empty)) (.node (.node
  (.leaf 78177080747554) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  545970149589615)) (.empty)) (.node (.node (.leaf 66428226629955) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 23501942625306)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 46245511515136)) (.empty)) (.node
  (.node (.leaf 1188334427513761) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 10281263530864202)) (.empty)) (.node (.node (.leaf 49381260916838) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 69594803138744) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 3030120948938842)) (.empty)) (.node (.node
  (.leaf 67571863424616) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  84128886892574)) (.empty)) (.node (.node (.leaf 197847759712608) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 68059133181264) (.empty)))
  (.node (.node (.leaf 57203232796215) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  33624621741643)) (.empty)) (.node (.node (.leaf 470322168406484) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 16406417087895) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 31424029015615) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 87992964082337)) (.empty)) (.node (.node (.leaf 32035622275908) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 37353146955576)) (.empty)) (.node (.node
  (.leaf 84949322420368) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 30026471597982) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 95963390818563)) (.empty)) (.node (.node (.leaf 27691375634150) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 506545904517638)) (.empty))
  (.node (.node (.leaf 286655529787792) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 65805367025227) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  300938251726756)) (.empty)) (.node (.node (.leaf 91389627185280) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 33854437419470) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.leaf 110109835248681) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 153791333222525)) (.empty)) (.node (.node (.leaf 454813333211625)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 13779266871305) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 626561752664268) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 57682419236116)) (.empty)) (.node (.node
  (.leaf 279626995576404) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  203602683530060)) (.empty)) (.node (.node (.leaf 258612474331433) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 53564441158157)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 24661822247576)) (.empty)) (.node
  (.node (.leaf 460581216915767) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  40470035973448) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 24126259808706)
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 54754024341013)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 306779661934391)) (.empty)) (.node
  (.node (.leaf 71897515833436) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  213187660072065)) (.empty)) (.node (.node (.leaf 318509793508293) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 183568368303000)
  (.empty))) (.node (.node (.leaf 151763680558571) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 112745348846088)) (.empty)) (.node (.node (.leaf 502029643340540) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 44267522288238) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 17956264433446) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 526799090433466)) (.empty)) (.node (.node (.leaf
  46747940194284) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  418814422214931)) (.empty)) (.node (.node (.leaf 33513660558360) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 223430903424383)) (.empty)) (.node (.node (.leaf 113715597422291) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 515205625981231)) (.empty))
  (.node (.node (.leaf 36138594384026) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.leaf 193997956403541) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  919630019379088)) (.empty)) (.node (.node (.leaf 52921476922292) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 59824652781534) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 14051441592208) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 101185211853621) (.empty))) (.node (.node (.leaf 681872582402447)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 183314758244685)) (.empty)) (.node
  (.node (.leaf 104023274295302) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  22758945167005) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 254642262983756)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  172115065702962)) (.empty)) (.node (.node (.leaf 40650485981879) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 551099544281286)) (.empty)) (.node (.node (.leaf
  77990377968522) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 33218094712600) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  65466643260874)) (.empty)) (.node (.node (.leaf 164503624736498) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 881868194520135)) (.empty)) (.node (.node (.leaf
  58012481420161) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf
  22355033452720) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 120605634343697))
  (.empty)) (.node (.node (.leaf 146123525094527) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.leaf 71172267930908)) (.empty)) (.node (.node (.leaf 33268441089896) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 80113941397323)
  (.empty))) (.node (.node (.leaf 220783189455730) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 365493726387610)) (.empty)) (.node (.node (.leaf 1366706873667353) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 27896457871089) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 12930562026522) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 253576587245125)) (.empty)) (.node (.node (.leaf
  97829422140014) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  224369598963102)) (.empty)) (.node (.node (.leaf 60484058952428) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  25005347593211) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 60225828723102))
  (.empty)) (.node (.node (.leaf 457205535582370) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 1131918705874132)) (.empty)) (.node (.node (.leaf 122427102192169)
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 96881919812415)
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf 461958169378158)) (.empty)) (.node
  (.node (.leaf 752546466094053) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  84738138416983) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 109997050528598)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  46100818867382) (.empty))) (.node (.node (.leaf 123173817487372) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.leaf 50748226062802)) (.empty)) (.node (.node (.leaf 354614142695198)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 19206220644625) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.leaf 19552915532959) (.empty)) (.empty))))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 96253068348976)) (.empty)) (.node (.node
  (.leaf 27122365660229) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  206305762546517)) (.empty)) (.node (.node (.leaf 103034257120923) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 29429967709405)
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf 29558722132955)) (.empty)) (.node
  (.node (.leaf 108652475942107) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 13340635153230660)) (.empty)) (.node (.node (.leaf 38908627444406) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.leaf 26492687438119) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 196780474254501)) (.empty)) (.node (.node (.leaf
  89405003164911) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  142069373225981)) (.empty)) (.node (.node (.leaf 239648938074746) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 178910243157409)
  (.empty))) (.node (.node (.leaf 88895630667470) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.leaf 133895124599634)) (.empty)) (.node (.node (.leaf 457924668547830) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 94200681954330) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 11353830451588) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 347757907766941)) (.empty)) (.node (.node (.leaf
  127871174152287) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  98236686859176)) (.empty)) (.node (.node (.leaf 39198955084871) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 79109361561262)) (.empty)) (.node (.node (.leaf 67246285709903) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 608411871425515)) (.empty)) (.node (.node
  (.leaf 115893777405281) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 41653267573296) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  242479663652922)) (.empty)) (.node (.node (.leaf 204900238822416) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 16676059727195) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 34183433895836) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 131014709731812) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  26740428110483)) (.empty)) (.node (.node (.leaf 164618358778540) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 24076804732173) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 15407769086445) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 299398596092118)) (.empty)) (.node (.node (.leaf 70426559201187) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 201891137524798)) (.empty)) (.node
  (.node (.leaf 88855882911121) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 20350654728136) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 91373115527042)) (.empty)) (.node (.node (.leaf 188700718116627) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 532331122943950)) (.empty))
  (.node (.node (.leaf 22456770575551) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 62405403610980) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  406544829489714)) (.empty)) (.node (.node (.leaf 64813886478882) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 93867437637618)) (.empty)) (.node (.node (.leaf
  72196844606553) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 73955665677321) (.empty))) (.node (.node (.leaf 143325023144906) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 60335616578537)) (.empty)) (.node (.node (.leaf
  781770934966981) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  36390419371807) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 173087708076282)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  139371644134092)) (.empty)) (.node (.node (.leaf 397776942169180) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 66484959839122)) (.empty)) (.node (.node (.leaf
  426964396935137) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 112412346581304) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 76811482436771)) (.empty)) (.node (.node (.leaf 79144460712179) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.leaf 310486215391364)) (.empty))
  (.node (.node (.leaf 242594821900981) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 45428351694182) (.empty)) (.empty))) (.node (.node (.node (.empty) (.leaf
  119870623738640)) (.empty)) (.node (.node (.leaf 120437949344143) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 343636003446950)) (.empty)) (.node (.node (.leaf
  48896571858261) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 59944117710867) (.empty))) (.node (.node (.leaf 70526356265278) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.leaf 49371381218761)) (.empty)) (.node (.node (.leaf
  368268706315506) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  33860828200076) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 17400669212998)
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  82789772220440)) (.empty)) (.node (.node (.leaf 101081002437844) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.leaf 257094808932591)) (.empty)) (.node (.node (.leaf
  234872846348938) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 31425904447087) (.empty))) (.empty)) (.node (.node (.node (.empty) (.leaf
  238908923834894)) (.empty)) (.node (.node (.leaf 560688643690904) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.leaf 113966828175358) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.leaf 14482620183672) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 13799328138464276)) (.empty)) (.node (.node (.leaf 39184139059677)
  (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf 245053986981242)) (.empty))
  (.node (.node (.leaf 456281159122386) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 85693901805454) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.leaf 312322043814256)) (.empty)) (.node (.node (.leaf 72644397141837) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 17982374718187) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.leaf 28206171788276) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 718366917556855)) (.empty)) (.node (.node (.leaf
  127699611688546) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.leaf
  61851443600528)) (.empty)) (.node (.node (.leaf 42320335011953) (.empty)) (.empty)))
  (.empty))))))))

end Papers.arxiv_2110_07264
