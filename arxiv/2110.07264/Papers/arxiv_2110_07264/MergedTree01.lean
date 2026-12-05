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
# Merged incoming-weight quadrant 01 for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `mergedSub01_0`. -/
def mergedSub01_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2547238084178279) (.leaf
  70195782020382)) (.node (.leaf 28627891715192) (.empty))) (.node (.node (.leaf 16721006906547)
  (.empty)) (.node (.leaf 27166088683949) (.empty)))) (.node (.node (.node (.leaf 145868638237488)
  (.leaf 59529568388977)) (.node (.leaf 24512401589113) (.empty))) (.node (.node (.leaf
  79748863444150) (.empty)) (.node (.leaf 41340308438480) (.empty))))) (.node (.node (.node (.node
  (.leaf 40564682930431) (.leaf 116690615182546)) (.node (.leaf 77882577677254) (.empty))) (.node
  (.node (.leaf 94836248524266) (.empty)) (.node (.leaf 64034306572374) (.empty)))) (.node (.node
  (.node (.leaf 346362003291511) (.leaf 745270720204194)) (.node (.leaf 15308272377983) (.empty)))
  (.node (.node (.leaf 74801839013978) (.empty)) (.node (.leaf 327420127890320) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 46154808375536) (.leaf 104450238415180)) (.node (.leaf
  95800786648996) (.empty))) (.node (.node (.leaf 91690118157661) (.empty)) (.node (.leaf
  46605786653247) (.empty)))) (.node (.node (.node (.leaf 50708771107196) (.leaf 553089427195038))
  (.node (.leaf 19480052944464) (.empty))) (.node (.node (.leaf 155594751393555) (.empty)) (.node
  (.leaf 42416962025957) (.empty))))) (.node (.node (.node (.node (.leaf 101005000946106) (.leaf
  76060664206076)) (.node (.leaf 68335540660090) (.empty))) (.node (.node (.leaf 17149142522913)
  (.empty)) (.node (.leaf 131482876161938) (.empty)))) (.node (.node (.node (.leaf 34831990122641)
  (.empty)) (.node (.leaf 39248131794553) (.empty))) (.node (.node (.leaf 21175945064408)
  (.empty)) (.node (.leaf 441687777833187) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 180787446642284) (.leaf 21860508759568)) (.node (.leaf 31069574131072) (.empty)))
  (.node (.node (.leaf 370878333137196) (.empty)) (.node (.leaf 40559305788716) (.empty)))) (.node
  (.node (.node (.leaf 29737261558402) (.leaf 150688831115689)) (.node (.leaf 13983150136621)
  (.empty))) (.node (.node (.leaf 235878900135727) (.empty)) (.node (.leaf 416333520598760)
  (.empty))))) (.node (.node (.node (.node (.leaf 22712938365919) (.leaf 107882157189884)) (.node
  (.leaf 1284100226239712) (.empty))) (.node (.node (.leaf 38966307977503) (.empty)) (.node (.leaf
  74725968692489) (.empty)))) (.node (.node (.node (.leaf 9462480771153) (.empty)) (.node (.leaf
  13307283615275) (.empty))) (.node (.node (.leaf 15346119034746) (.empty)) (.node (.leaf
  17307752233279) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 66759844779846) (.leaf
  35810482172427)) (.node (.leaf 121983120516628) (.empty))) (.node (.node (.leaf 249915665880509)
  (.empty)) (.node (.leaf 154796088309060) (.empty)))) (.node (.node (.node (.leaf 16263793847424)
  (.leaf 1090468319277889)) (.node (.leaf 143826507723741) (.empty))) (.node (.node (.leaf
  62391171403196) (.empty)) (.node (.leaf 66525348581646) (.empty))))) (.node (.node (.node (.node
  (.leaf 21394603562013) (.leaf 240342419405651)) (.node (.leaf 71175643565971) (.empty))) (.node
  (.node (.leaf 154521275495098) (.empty)) (.node (.leaf 124311308538668) (.empty)))) (.node
  (.node (.node (.leaf 12752185690113) (.empty)) (.node (.leaf 49208714893997) (.empty))) (.node
  (.node (.leaf 87949822898919) (.empty)) (.node (.leaf 20114689506537) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 119932237451179) (.leaf 71599728282542)) (.node
  (.leaf 49712871927736) (.empty))) (.node (.node (.leaf 126976310577058) (.empty)) (.node (.leaf
  92083543625520) (.empty)))) (.node (.node (.node (.leaf 629821970482028) (.leaf 23552191796534))
  (.node (.leaf 35247104430476) (.empty))) (.node (.node (.leaf 68382143707359) (.empty)) (.node
  (.leaf 49948832848838) (.empty))))) (.node (.node (.node (.node (.leaf 15382762189242) (.leaf
  278910940512959)) (.node (.leaf 8849521357545) (.empty))) (.node (.node (.leaf 15249638241666)
  (.empty)) (.node (.leaf 448911668962747) (.empty)))) (.node (.node (.node (.leaf 16565294159552)
  (.leaf 384679403735383)) (.node (.leaf 33820363493953) (.empty))) (.node (.node (.leaf
  68833596986087) (.empty)) (.node (.leaf 96974430542984) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 63250559322468) (.leaf 82575520329330)) (.node (.leaf 61376386684021)
  (.empty))) (.node (.node (.leaf 25187667092702) (.empty)) (.node (.leaf 294609036036979)
  (.empty)))) (.node (.node (.node (.leaf 40929336356116) (.leaf 101807121097856)) (.node (.leaf
  30854724202666) (.empty))) (.node (.node (.leaf 159141255283229) (.empty)) (.node (.leaf
  28364025638183) (.empty))))) (.node (.node (.node (.node (.leaf 33318531415337) (.leaf
  145436337122818)) (.node (.leaf 14320021709649) (.empty))) (.node (.node (.leaf 24144384700987)
  (.empty)) (.node (.leaf 31598443339012) (.empty)))) (.node (.node (.node (.leaf 62047491741765)
  (.empty)) (.node (.leaf 77391903799086) (.empty))) (.node (.node (.leaf 61262182122676)
  (.empty)) (.node (.leaf 63424080738067) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 30060715673994) (.leaf 223860554691436)) (.node (.leaf 100195661194511) (.empty))) (.node
  (.node (.leaf 97602772680603) (.empty)) (.node (.leaf 78937102810099) (.empty)))) (.node (.node
  (.node (.leaf 48545121414450) (.leaf 52837200100465)) (.node (.leaf 23264009168513) (.empty)))
  (.node (.node (.leaf 794797472145467) (.empty)) (.node (.leaf 143810305281173) (.empty)))))
  (.node (.node (.node (.node (.leaf 79988472228196) (.leaf 45797385687812)) (.node (.leaf
  7728532856022) (.empty))) (.node (.node (.leaf 198425677983438) (.empty)) (.node (.leaf
  28080795320573) (.empty)))) (.node (.node (.node (.leaf 16205025830223) (.empty)) (.node (.leaf
  77984274781300) (.empty))) (.node (.node (.leaf 31787023358495) (.empty)) (.node (.leaf
  43865577508784) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 34349088985176) (.leaf
  35825980576628)) (.node (.leaf 19404528733071) (.empty))) (.node (.node (.leaf 34772438941251)
  (.empty)) (.node (.leaf 118291679311482) (.empty)))) (.node (.node (.node (.leaf 34658519907435)
  (.leaf 358608354450923)) (.node (.leaf 71104079211364) (.empty))) (.node (.node (.leaf
  348319366208158) (.empty)) (.node (.leaf 601908955650025) (.empty))))) (.node (.node (.node
  (.node (.leaf 57264987283008) (.leaf 129799283892628)) (.node (.leaf 34549595061022) (.empty)))
  (.node (.node (.leaf 518100355324782) (.empty)) (.node (.leaf 21044178322268) (.empty)))) (.node
  (.node (.node (.leaf 15042199494549) (.empty)) (.node (.leaf 26058570403377) (.empty))) (.node
  (.node (.leaf 32013459385345) (.empty)) (.node (.leaf 35964741267521) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 115485878687098) (.leaf 24816723014260))
  (.node (.leaf 1274475469109777) (.empty))) (.node (.node (.leaf 14946419514742) (.empty)) (.node
  (.leaf 33881030526015) (.empty)))) (.node (.node (.node (.leaf 78670890189032) (.leaf
  43153992581865)) (.node (.leaf 15784456792455) (.empty))) (.node (.node (.leaf 43367478299529)
  (.empty)) (.node (.leaf 35992153648715) (.empty))))) (.node (.node (.node (.node (.leaf
  54957055231935) (.leaf 377104048305980)) (.node (.leaf 16737050160274) (.empty))) (.node (.node
  (.leaf 57297711175161) (.empty)) (.node (.leaf 56827134358667) (.empty)))) (.node (.node (.node
  (.leaf 50667762879180) (.leaf 542358858586237)) (.node (.leaf 21419255875558) (.empty))) (.node
  (.node (.leaf 382310978579041) (.empty)) (.node (.leaf 39705341651980) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 31046163855400) (.leaf 44202254219072)) (.node (.leaf
  115952806265472) (.empty))) (.node (.node (.leaf 41623708483323) (.empty)) (.node (.leaf
  64687211355870) (.empty)))) (.node (.node (.node (.leaf 26248217479640) (.leaf 264126369820850))
  (.node (.leaf 13527582578240) (.empty))) (.node (.node (.leaf 457350536123074) (.empty)) (.node
  (.leaf 68435978373151) (.empty))))) (.node (.node (.node (.node (.leaf 31293615136626) (.leaf
  409826131656377)) (.node (.leaf 10853410982750) (.empty))) (.node (.node (.leaf 15708924239568)
  (.empty)) (.node (.leaf 30255666390998) (.empty)))) (.node (.node (.node (.leaf 146709463069564)
  (.empty)) (.node (.leaf 40208580502678) (.empty))) (.node (.node (.leaf 99064708036270)
  (.empty)) (.node (.leaf 28159918164009) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 1128903618251913) (.leaf 25496367616765)) (.node (.leaf 33448271381577) (.empty))) (.node
  (.node (.leaf 117573349503592) (.empty)) (.node (.leaf 34035934382686) (.empty)))) (.node (.node
  (.node (.leaf 59707095444330) (.leaf 64957181266984)) (.node (.leaf 14346328454813) (.empty)))
  (.node (.node (.leaf 76243462698281) (.empty)) (.node (.leaf 1047223253420425) (.empty)))))
  (.node (.node (.node (.node (.leaf 262074186634466) (.leaf 383969467159663)) (.node (.leaf
  28635627015985) (.empty))) (.node (.node (.leaf 31995723648027) (.empty)) (.node (.leaf
  84451159976579) (.empty)))) (.node (.node (.node (.leaf 129862257701220) (.empty)) (.node (.leaf
  62149544030112) (.empty))) (.node (.node (.leaf 16140246204471) (.empty)) (.node (.leaf
  26960437775133) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 85726770660039) (.leaf
  30277693691156)) (.node (.leaf 8597573353776) (.empty))) (.node (.node (.leaf 162358913241962)
  (.empty)) (.node (.leaf 1898551462458316) (.empty)))) (.node (.node (.node (.leaf
  27089528048696) (.leaf 403462800980372)) (.node (.leaf 25187891197718) (.empty))) (.node (.node
  (.leaf 36807965991438) (.empty)) (.node (.leaf 281613887698564) (.empty))))) (.node (.node
  (.node (.node (.leaf 40638500297129) (.leaf 404688050739111)) (.node (.leaf 41780428285065)
  (.empty))) (.node (.node (.leaf 147860907712390) (.empty)) (.node (.leaf 127724702134525)
  (.empty)))) (.node (.node (.node (.leaf 32021217484571) (.empty)) (.node (.leaf 61822325502747)
  (.empty))) (.node (.node (.leaf 55574087775848) (.empty)) (.node (.leaf 65892326021379)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 109114089171455) (.leaf
  36826020934652)) (.node (.leaf 36403339920496) (.empty))) (.node (.node (.leaf 403482009251332)
  (.empty)) (.node (.leaf 16380672197300) (.empty)))) (.node (.node (.node (.leaf 51508119381349)
  (.leaf 615103690430336)) (.node (.leaf 13784382110988) (.empty))) (.node (.node (.leaf
  146478238561504) (.empty)) (.node (.leaf 48352155418526) (.empty))))) (.node (.node (.node
  (.node (.leaf 72885580262985) (.leaf 638777225003226)) (.node (.leaf 32125611533312) (.empty)))
  (.node (.node (.leaf 36436070104530) (.empty)) (.node (.leaf 72457858328524) (.empty)))) (.node
  (.node (.node (.leaf 17073459006330) (.leaf 864383750429788)) (.node (.leaf 18008797439764)
  (.empty))) (.node (.node (.leaf 45348493680584) (.empty)) (.node (.leaf 158698614074732)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 162924990499937) (.leaf 51421923628302))
  (.node (.leaf 66387643870009) (.empty))) (.node (.node (.leaf 139830433124784) (.empty)) (.node
  (.leaf 234809083308550) (.empty)))) (.node (.node (.node (.leaf 43725021297597) (.leaf
  473865232516740)) (.node (.leaf 77784349797036) (.empty))) (.node (.node (.leaf 74774940545960)
  (.empty)) (.node (.leaf 52049366858608) (.empty))))) (.node (.node (.node (.node (.leaf
  27410544606267) (.leaf 273833071005628)) (.node (.leaf 5947902052730) (.empty))) (.node (.node
  (.leaf 252160402398240) (.empty)) (.node (.leaf 89178775032766) (.empty)))) (.node (.node (.node
  (.leaf 46576286398445) (.empty)) (.node (.leaf 12839768315911) (.empty))) (.node (.node (.leaf
  20437708025500) (.empty)) (.node (.leaf 35341059892607) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 50991504601628) (.leaf 37470228979544)) (.node (.leaf
  50936828547645) (.empty))) (.node (.node (.leaf 84885961867233) (.empty)) (.node (.leaf
  36525669099528) (.empty)))) (.node (.node (.node (.leaf 18693534139747) (.leaf 42625246411356))
  (.node (.leaf 656647784903905) (.empty))) (.node (.node (.leaf 346237304788690) (.empty)) (.node
  (.leaf 40592952997974) (.empty))))) (.node (.node (.node (.node (.leaf 279535327338954) (.leaf
  85675593361784)) (.node (.leaf 13683336641728) (.empty))) (.node (.node (.leaf 19816214190777)
  (.empty)) (.node (.leaf 77372885996850) (.empty)))) (.node (.node (.node (.leaf 8224225138106)
  (.empty)) (.node (.leaf 230353575985440) (.empty))) (.node (.node (.leaf 30459176481422)
  (.empty)) (.node (.leaf 180192541846489) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  77871463325658) (.leaf 52991663697640)) (.node (.leaf 13707314682940) (.empty))) (.node (.node
  (.leaf 33342010289058) (.empty)) (.node (.leaf 56313509889111) (.empty)))) (.node (.node (.node
  (.leaf 13630413109776) (.leaf 86532608894484)) (.node (.leaf 65889560159023) (.empty))) (.node
  (.node (.leaf 179187537020025) (.empty)) (.node (.leaf 2036793990150518) (.empty))))) (.node
  (.node (.node (.node (.leaf 66684131527140) (.leaf 51679994605728)) (.node (.leaf
  54060511864616) (.empty))) (.node (.node (.leaf 123074892700247) (.empty)) (.node (.leaf
  27649418351404) (.empty)))) (.node (.node (.node (.leaf 59566239076880) (.empty)) (.node (.leaf
  49463446493867) (.empty))) (.node (.node (.leaf 17423135876622) (.empty)) (.node (.leaf
  28696460703387) (.empty)))))))))

/-- Certificate definition `mergedSub01_1`. -/
def mergedSub01_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1018161638386065) (.leaf
  18015370005957)) (.node (.leaf 34871436329490) (.empty))) (.node (.node (.leaf 111955723429497)
  (.empty)) (.node (.leaf 33187840432435) (.empty)))) (.node (.node (.node (.leaf 29222552680570)
  (.leaf 1580892268207183)) (.node (.leaf 25353577694647) (.empty))) (.node (.node (.leaf
  45053331899985) (.empty)) (.node (.leaf 29662019579188) (.empty))))) (.node (.node (.node (.node
  (.leaf 49196663809538) (.leaf 119500263486396)) (.node (.leaf 54822413099223) (.empty))) (.node
  (.node (.leaf 285055366614568) (.empty)) (.node (.leaf 78929467789185) (.empty)))) (.node (.node
  (.node (.leaf 9867799173292) (.leaf 1257548603709528)) (.node (.leaf 10995696274629) (.empty)))
  (.node (.node (.leaf 61034768773871) (.empty)) (.node (.leaf 80491706278863) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 151095961645087) (.leaf 30320104514005)) (.node (.leaf
  455386584338875) (.empty))) (.node (.node (.leaf 137041714542884) (.empty)) (.node (.leaf
  20039515620985) (.empty)))) (.node (.node (.node (.leaf 32177154566317) (.leaf
  1495374010027453)) (.node (.leaf 14448041232084) (.empty))) (.node (.node (.leaf 95972332065059)
  (.empty)) (.node (.leaf 91271461241823) (.empty))))) (.node (.node (.node (.node (.leaf
  32028819006579) (.leaf 95044078939086)) (.node (.leaf 29296269011942) (.empty))) (.node (.node
  (.leaf 278750910231428) (.empty)) (.node (.leaf 136862927142003) (.empty)))) (.node (.node
  (.node (.leaf 52563828788895) (.empty)) (.node (.leaf 60640625398702) (.empty))) (.node (.node
  (.leaf 19871770062169) (.empty)) (.node (.leaf 30318973193733) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 32387595843149) (.leaf 36332470161870)) (.node (.leaf
  48581179982754) (.empty))) (.node (.node (.leaf 273735514481825) (.empty)) (.node (.leaf
  187234686343258) (.empty)))) (.node (.node (.node (.leaf 71759548996597) (.leaf 52572009956230))
  (.node (.leaf 28053559344648) (.empty))) (.node (.node (.leaf 56925574216563) (.empty)) (.node
  (.leaf 157401574399931) (.empty))))) (.node (.node (.node (.node (.leaf 30976247079932) (.leaf
  51020772831725)) (.node (.leaf 15659225883035) (.empty))) (.node (.node (.leaf 16054298080422)
  (.empty)) (.node (.leaf 208225080785843) (.empty)))) (.node (.node (.node (.leaf 84877776997807)
  (.empty)) (.node (.leaf 77476338826160) (.empty))) (.node (.node (.leaf 54314855775176)
  (.empty)) (.node (.leaf 25392279742286) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  80358073318149) (.leaf 51423346899378)) (.node (.leaf 48239066994811) (.empty))) (.node (.node
  (.leaf 59396452452638) (.empty)) (.node (.leaf 207138997262097) (.empty)))) (.node (.node (.node
  (.leaf 65210600554194) (.leaf 141031171022757)) (.node (.leaf 20376966919741) (.empty))) (.node
  (.node (.leaf 104403145940062) (.empty)) (.node (.leaf 255347742826998) (.empty))))) (.node
  (.node (.node (.node (.leaf 17242565471432) (.leaf 225177820307251)) (.node (.leaf
  9547591549823) (.empty))) (.node (.node (.leaf 45198675020723) (.empty)) (.node (.leaf
  30248094772274) (.empty)))) (.node (.node (.node (.leaf 28436821191885) (.empty)) (.node (.leaf
  179526001374271) (.empty))) (.node (.node (.leaf 51497073257589) (.empty)) (.node (.leaf
  38333282122660) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  314859532007991) (.leaf 43389424444152)) (.node (.leaf 17736792915416) (.empty))) (.node (.node
  (.leaf 88188455211128) (.empty)) (.node (.leaf 58828962762365) (.empty)))) (.node (.node (.node
  (.leaf 546549122202991) (.leaf 30617945073465)) (.node (.leaf 23980172399682) (.empty))) (.node
  (.node (.leaf 152694399685247) (.empty)) (.node (.leaf 83906540648624) (.empty))))) (.node
  (.node (.node (.node (.leaf 116919999426194) (.leaf 136714474096689)) (.node (.leaf
  9330504981900) (.empty))) (.node (.node (.leaf 38351074380568) (.empty)) (.node (.leaf
  29479882533932) (.empty)))) (.node (.node (.node (.leaf 30631746060286) (.leaf
  3035722810373944)) (.node (.leaf 121026061487902) (.empty))) (.node (.node (.leaf
  31367880666079) (.empty)) (.node (.leaf 476730731028851) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 80691074622122) (.leaf 45959271293745)) (.node (.leaf 63746905728520)
  (.empty))) (.node (.node (.leaf 42352087833882) (.empty)) (.node (.leaf 218246526896983)
  (.empty)))) (.node (.node (.node (.leaf 24844403789255) (.leaf 178262960910644)) (.node (.leaf
  286151418486873) (.empty))) (.node (.node (.leaf 157388283513617) (.empty)) (.node (.leaf
  198877534781204) (.empty))))) (.node (.node (.node (.node (.leaf 1478812614379463) (.leaf
  89112539236898)) (.node (.leaf 9526984866518) (.empty))) (.node (.node (.leaf 61669826712830)
  (.empty)) (.node (.leaf 33789891903102) (.empty)))) (.node (.node (.node (.leaf 7612677909155)
  (.empty)) (.node (.leaf 10573026415296) (.empty))) (.node (.node (.leaf 14793429378214)
  (.empty)) (.node (.leaf 3310766507947784) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 32313448374104) (.leaf 19848773226347)) (.node (.leaf 163930295142387) (.empty)))
  (.node (.node (.leaf 105931290992338) (.empty)) (.node (.leaf 68237946541567) (.empty)))) (.node
  (.node (.node (.leaf 17182037734908) (.leaf 50804077350678)) (.node (.leaf 9624055611424)
  (.empty))) (.node (.node (.leaf 1326353604930555) (.empty)) (.node (.leaf 59638136569024)
  (.empty))))) (.node (.node (.node (.node (.leaf 204529981212232) (.leaf 129338833567177)) (.node
  (.leaf 25921222582223) (.empty))) (.node (.node (.leaf 14712678101772) (.empty)) (.node (.leaf
  75394391103465) (.empty)))) (.node (.node (.node (.leaf 16002613681554) (.empty)) (.node (.leaf
  57224012532584) (.empty))) (.node (.node (.leaf 24334440805116) (.empty)) (.node (.leaf
  40753386212148) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 24156612730808) (.leaf
  75489052279840)) (.node (.leaf 141423417818435) (.empty))) (.node (.node (.leaf 135243125530490)
  (.empty)) (.node (.leaf 173878528251093) (.empty)))) (.node (.node (.node (.leaf 18596239493355)
  (.leaf 201571047916108)) (.node (.leaf 127533187642374) (.empty))) (.node (.node (.leaf
  49562687962510) (.empty)) (.node (.leaf 135531782870804) (.empty))))) (.node (.node (.node
  (.node (.leaf 114940742205364) (.leaf 76033061196343)) (.node (.leaf 34453841841717) (.empty)))
  (.node (.node (.leaf 123958893063473) (.empty)) (.node (.leaf 28529569841200) (.empty)))) (.node
  (.node (.node (.leaf 33727644858927) (.empty)) (.node (.leaf 16050588026536) (.empty))) (.node
  (.node (.leaf 224498961471765) (.empty)) (.node (.leaf 15451345067516) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 114264752267572) (.leaf 27371925625246))
  (.node (.leaf 21637080735650) (.empty))) (.node (.node (.leaf 21437937598557) (.empty)) (.node
  (.leaf 80048281822068) (.empty)))) (.node (.node (.node (.leaf 40250384577804) (.leaf
  28132822261216)) (.node (.leaf 52321193605397) (.empty))) (.node (.node (.leaf 97030676090149)
  (.empty)) (.node (.leaf 57169844215713) (.empty))))) (.node (.node (.node (.node (.leaf
  66231727479600) (.leaf 669433654104103)) (.node (.leaf 32329505485880) (.empty))) (.node (.node
  (.leaf 50785835234152) (.empty)) (.node (.leaf 39294509178945) (.empty)))) (.node (.node (.node
  (.leaf 13534473845406) (.leaf 366210862207574)) (.node (.leaf 23509633060578) (.empty))) (.node
  (.node (.leaf 178769864609522) (.empty)) (.node (.leaf 93949529344099) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 42485214549975) (.leaf 81136453370706)) (.node (.leaf
  69938929726819) (.empty))) (.node (.node (.leaf 36792622040744) (.empty)) (.node (.leaf
  65821475212770) (.empty)))) (.node (.node (.node (.leaf 16283500527168) (.leaf 230396687684862))
  (.node (.leaf 189140574891091) (.empty))) (.node (.node (.leaf 95303022889321) (.empty)) (.node
  (.leaf 45942555669834) (.empty))))) (.node (.node (.node (.node (.leaf 71811114445900) (.leaf
  88814388955556)) (.node (.leaf 111831751357906) (.empty))) (.node (.node (.leaf 42327500916806)
  (.empty)) (.node (.leaf 84469885302422) (.empty)))) (.node (.node (.node (.leaf 16564344560326)
  (.empty)) (.node (.leaf 14539250138268) (.empty))) (.node (.node (.leaf 98916810533996)
  (.empty)) (.node (.leaf 42013171418110) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 44154369877963) (.leaf 243976895948046)) (.node (.leaf 63804773826540) (.empty))) (.node
  (.node (.leaf 264534872084333) (.empty)) (.node (.leaf 128710081748420) (.empty)))) (.node
  (.node (.node (.leaf 66644044315367) (.leaf 150304901371962)) (.node (.leaf 7564106158310)
  (.empty))) (.node (.node (.leaf 545024724137707) (.empty)) (.node (.leaf 99143013880760)
  (.empty))))) (.node (.node (.node (.node (.leaf 29265890174900) (.leaf 382426720256355)) (.node
  (.leaf 8592102530709) (.empty))) (.node (.node (.leaf 12719203256024) (.empty)) (.node (.leaf
  94189315719728) (.empty)))) (.node (.node (.node (.leaf 81034971274825) (.empty)) (.node (.leaf
  30361789909977) (.empty))) (.node (.node (.leaf 83903729294537) (.empty)) (.node (.leaf
  75014072884911) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 24166238243944) (.leaf
  1139444203799289)) (.node (.leaf 13056622194843) (.empty))) (.node (.node (.leaf 42338932724416)
  (.empty)) (.node (.leaf 314461368181896) (.empty)))) (.node (.node (.node (.leaf
  2336860366642730) (.leaf 63271756454540)) (.node (.leaf 20819253209952) (.empty))) (.node (.node
  (.leaf 33225897363927) (.empty)) (.node (.leaf 41041748254740) (.empty))))) (.node (.node (.node
  (.node (.leaf 28003373981336) (.leaf 187709326259499)) (.node (.leaf 38769689199829) (.empty)))
  (.node (.node (.leaf 145826313935658) (.empty)) (.node (.leaf 32766907526726) (.empty)))) (.node
  (.node (.node (.leaf 169590083952698) (.empty)) (.node (.leaf 133730046561046) (.empty))) (.node
  (.node (.leaf 264961397199629) (.empty)) (.node (.leaf 23777734050496) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 79172933264461) (.leaf 44029991132252)) (.node
  (.leaf 77235044329684) (.empty))) (.node (.node (.leaf 140930078680214) (.empty)) (.node (.leaf
  12808876845147) (.empty)))) (.node (.node (.node (.leaf 52944255937328) (.leaf 25820551307971))
  (.node (.leaf 22655281127702) (.empty))) (.node (.node (.leaf 930763696758588) (.empty)) (.node
  (.leaf 93499661220770) (.empty))))) (.node (.node (.node (.node (.leaf 12711796237381) (.leaf
  86326752942593)) (.node (.leaf 16464739583070) (.empty))) (.node (.node (.leaf 126738169134072)
  (.empty)) (.node (.leaf 32682550156346) (.empty)))) (.node (.node (.node (.leaf 13862613991797)
  (.empty)) (.node (.leaf 76669985640441) (.empty))) (.node (.node (.leaf 77862839452823)
  (.empty)) (.node (.leaf 103420361364404) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  56159974091878) (.leaf 27925087425826)) (.node (.leaf 16324903823077) (.empty))) (.node (.node
  (.leaf 30572419472275) (.empty)) (.node (.leaf 46924060881684) (.empty)))) (.node (.node (.node
  (.leaf 27164745459623) (.leaf 651489700776228)) (.node (.leaf 70594508840795) (.empty))) (.node
  (.node (.leaf 415307684986991) (.empty)) (.node (.leaf 155581790672473) (.empty))))) (.node
  (.node (.node (.node (.leaf 45916897349121) (.leaf 347319256946871)) (.node (.leaf
  32887094959543) (.empty))) (.node (.node (.leaf 158934662084646) (.empty)) (.node (.leaf
  44146512469945) (.empty)))) (.node (.node (.node (.leaf 34206852933526) (.empty)) (.node (.leaf
  79803587531508) (.empty))) (.node (.node (.leaf 18445790928530) (.empty)) (.node (.leaf
  71227107045296) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  1702216242874535) (.leaf 19156335239443)) (.node (.leaf 86663466565450) (.empty))) (.node (.node
  (.leaf 64608382292728) (.empty)) (.node (.leaf 43803371465738) (.empty)))) (.node (.node (.node
  (.leaf 13458568657895) (.leaf 292273480261896)) (.node (.leaf 22497628633142) (.empty))) (.node
  (.node (.leaf 319655675071343) (.empty)) (.node (.leaf 447239731405827) (.empty))))) (.node
  (.node (.node (.node (.leaf 71264292831766) (.leaf 106214395443655)) (.node (.leaf
  38387458115484) (.empty))) (.node (.node (.leaf 21947963387068) (.empty)) (.node (.leaf
  504265073314832) (.empty)))) (.node (.node (.node (.leaf 15764822257665) (.empty)) (.node (.leaf
  19452333981920) (.empty))) (.node (.node (.leaf 17217392922395) (.empty)) (.node (.leaf
  29019639542138) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 57801037652537) (.leaf
  52392684151872)) (.node (.leaf 35444282533240) (.empty))) (.node (.node (.leaf 133850156812900)
  (.empty)) (.node (.leaf 1301414250191212) (.empty)))) (.node (.node (.node (.leaf
  18490861798228) (.leaf 167955913974473)) (.node (.leaf 13972348039170) (.empty))) (.node (.node
  (.leaf 89935652032211) (.empty)) (.node (.leaf 581864979465433) (.empty))))) (.node (.node
  (.node (.node (.leaf 54368535537600) (.leaf 201261798983028)) (.node (.leaf 99855147636891)
  (.empty))) (.node (.node (.leaf 31715261807958) (.empty)) (.node (.leaf 75453782463136)
  (.empty)))) (.node (.node (.node (.leaf 35152024076331) (.empty)) (.node (.leaf 17781689053647)
  (.empty))) (.node (.node (.leaf 19067766240690) (.empty)) (.node (.leaf 35752762861625)
  (.empty)))))))))

/-- Certificate definition `mergedSub01_2`. -/
def mergedSub01_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 595753951440902) (.leaf
  16487444971028)) (.node (.leaf 49564132343360) (.empty))) (.node (.node (.leaf 18608895375145)
  (.empty)) (.node (.leaf 34546684256437) (.empty)))) (.node (.node (.node (.leaf 61343802123360)
  (.leaf 103962872807741)) (.node (.leaf 122198987895498) (.empty))) (.node (.node (.leaf
  86662503297250) (.empty)) (.node (.leaf 45276306212211) (.empty))))) (.node (.node (.node (.node
  (.leaf 62036437086750) (.leaf 55103401855572)) (.node (.leaf 85309579630757) (.empty))) (.node
  (.node (.leaf 25978429356987) (.empty)) (.node (.leaf 70264211119081) (.empty)))) (.node (.node
  (.node (.leaf 14071974560635) (.leaf 746422788304968)) (.node (.leaf 43981603219650) (.empty)))
  (.node (.node (.leaf 53811903036980) (.empty)) (.node (.leaf 450874885010533) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 43852506314191) (.leaf 15077441668150)) (.node (.leaf
  107691104114360) (.empty))) (.node (.node (.leaf 38465471350824) (.empty)) (.node (.leaf
  21745438723349) (.empty)))) (.node (.node (.node (.leaf 14797545884272) (.leaf 400652133790327))
  (.node (.leaf 382692516346938) (.empty))) (.node (.node (.leaf 111498558892437) (.empty)) (.node
  (.leaf 58340266247453) (.empty))))) (.node (.node (.node (.node (.leaf 67754423957359) (.leaf
  102863000010619)) (.node (.leaf 20268751317097) (.empty))) (.node (.node (.leaf 41750198596465)
  (.empty)) (.node (.leaf 423647387888854) (.empty)))) (.node (.node (.node (.leaf 15697310525898)
  (.empty)) (.node (.leaf 23840836325276) (.empty))) (.node (.node (.leaf 27131679923734)
  (.empty)) (.node (.leaf 110615139412860) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 40668959595986) (.leaf 20387126225016)) (.node (.leaf 34653439089807) (.empty)))
  (.node (.node (.leaf 4942155010119560) (.empty)) (.node (.leaf 37476363450789) (.empty))))
  (.node (.node (.node (.leaf 34977252650876) (.leaf 262184474424369)) (.node (.leaf
  15635159917654) (.empty))) (.node (.node (.leaf 120022351264406) (.empty)) (.node (.leaf
  100053807359728) (.empty))))) (.node (.node (.node (.node (.leaf 116533292892022) (.leaf
  642724546368258)) (.node (.leaf 23415090690733) (.empty))) (.node (.node (.leaf 35687160746532)
  (.empty)) (.node (.leaf 127088974343390) (.empty)))) (.node (.node (.node (.leaf
  143745000840799) (.empty)) (.node (.leaf 17755815792415) (.empty))) (.node (.node (.leaf
  35169864140638) (.empty)) (.node (.leaf 23892545576714) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 57470017740230) (.leaf 259047072630400)) (.node (.leaf 30323881005317)
  (.empty))) (.node (.node (.leaf 119097845542019) (.empty)) (.node (.leaf 244505342341673)
  (.empty)))) (.node (.node (.node (.leaf 67317271733286) (.leaf 422649490811122)) (.node (.leaf
  29822459194616) (.empty))) (.node (.node (.leaf 26184536608230) (.empty)) (.node (.leaf
  131889865557211) (.empty))))) (.node (.node (.node (.node (.leaf 11736232462825) (.leaf
  447470118123415)) (.node (.leaf 7405624478105) (.empty))) (.node (.node (.leaf 91700710857530)
  (.empty)) (.node (.leaf 97528263605358) (.empty)))) (.node (.node (.node (.leaf 106434693385314)
  (.empty)) (.node (.leaf 10966583851207) (.empty))) (.node (.node (.leaf 90217525037008)
  (.empty)) (.node (.leaf 42638785522467) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 246323611340569) (.leaf 89941059876765)) (.node (.leaf 54862818200539)
  (.empty))) (.node (.node (.leaf 27939917710060) (.empty)) (.node (.leaf 50230891853054)
  (.empty)))) (.node (.node (.node (.leaf 184224643614919) (.leaf 80210176209176)) (.node (.leaf
  23656815441660) (.empty))) (.node (.node (.leaf 71455645938902) (.empty)) (.node (.leaf
  23842152009827) (.empty))))) (.node (.node (.node (.node (.leaf 12924147393388) (.leaf
  237211046907028)) (.node (.leaf 5990447062478) (.empty))) (.node (.node (.leaf 28012873991793)
  (.empty)) (.node (.leaf 57621924952386) (.empty)))) (.node (.node (.node (.leaf 27576375475024)
  (.leaf 2278188019088948)) (.node (.leaf 82429566890953) (.empty))) (.node (.node (.leaf
  186292453572296) (.empty)) (.node (.leaf 52397255051534) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 76682451865533) (.leaf 47997556518512)) (.node (.leaf 33126444246156)
  (.empty))) (.node (.node (.leaf 29689389868883) (.empty)) (.node (.leaf 53956926074176)
  (.empty)))) (.node (.node (.node (.leaf 23331537002913) (.leaf 84471216771349)) (.node (.leaf
  31086544741683) (.empty))) (.node (.node (.leaf 1169734939334389) (.empty)) (.node (.leaf
  20110994883493) (.empty))))) (.node (.node (.node (.node (.leaf 42785820295447) (.leaf
  167242367087011)) (.node (.leaf 58372705310812) (.empty))) (.node (.node (.leaf 52509131055838)
  (.empty)) (.node (.leaf 33376966363199) (.empty)))) (.node (.node (.node (.leaf 16633634746571)
  (.empty)) (.node (.leaf 48302512802528) (.empty))) (.node (.node (.leaf 102112728977605)
  (.empty)) (.node (.leaf 280432885819514) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 483959622856816) (.leaf 71494711718647)) (.node (.leaf 43871968942443) (.empty)))
  (.node (.node (.leaf 90889454013755) (.empty)) (.node (.leaf 42734746402876) (.empty)))) (.node
  (.node (.node (.leaf 15660438554660) (.leaf 81339868245339)) (.node (.leaf 12149901073306)
  (.empty))) (.node (.node (.leaf 494270322132166) (.empty)) (.node (.leaf 554507480963657)
  (.empty))))) (.node (.node (.node (.node (.leaf 59427835276929) (.leaf 96756829237759)) (.node
  (.leaf 18357325658163) (.empty))) (.node (.node (.leaf 35639645635123) (.empty)) (.node (.leaf
  182122196986016) (.empty)))) (.node (.node (.node (.leaf 26807210389676) (.empty)) (.node (.leaf
  270553689844505) (.empty))) (.node (.node (.leaf 14533540732261) (.empty)) (.node (.leaf
  31341401942051) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 138046571806356) (.leaf
  30750326511826)) (.node (.leaf 67646698335680) (.empty))) (.node (.node (.leaf 58172268348930)
  (.empty)) (.node (.leaf 249222015004474) (.empty)))) (.node (.node (.node (.leaf 86959412041758)
  (.leaf 130966152452104)) (.node (.leaf 60917643587615) (.empty))) (.node (.node (.leaf
  67964905017002) (.empty)) (.node (.leaf 431155780727811) (.empty))))) (.node (.node (.node
  (.node (.leaf 90524946620596) (.leaf 107028430480845)) (.node (.leaf 50197288159359) (.empty)))
  (.node (.node (.leaf 39615352512738) (.empty)) (.node (.leaf 90346974710426) (.empty)))) (.node
  (.node (.node (.leaf 17310166931191) (.empty)) (.node (.leaf 14173711534142) (.empty))) (.node
  (.node (.leaf 39208769941481) (.empty)) (.node (.leaf 32043862765784) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 131081931675792) (.leaf 94508376688139))
  (.node (.leaf 45504390289284) (.empty))) (.node (.node (.leaf 14912968303478) (.empty)) (.node
  (.leaf 65546433406091) (.empty)))) (.node (.node (.node (.leaf 608285399623663) (.leaf
  98083537107065)) (.node (.leaf 11191866068106) (.empty))) (.node (.node (.leaf 79464246538271)
  (.empty)) (.node (.leaf 79484167754309) (.empty))))) (.node (.node (.node (.node (.leaf
  32235653304620) (.leaf 795231007587952)) (.node (.leaf 11725153812821) (.empty))) (.node (.node
  (.leaf 22646765327103) (.empty)) (.node (.leaf 56470613203313) (.empty)))) (.node (.node (.node
  (.leaf 75520360794948) (.leaf 456182142661020)) (.node (.leaf 35823533785241) (.empty))) (.node
  (.node (.leaf 261556185803488) (.empty)) (.node (.leaf 239911426760896) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 39647280986269) (.leaf 42860755499262)) (.node (.leaf
  120489263564792) (.empty))) (.node (.node (.leaf 70408287569142) (.empty)) (.node (.leaf
  153762694843122) (.empty)))) (.node (.node (.node (.leaf 54741267783517) (.leaf
  453487946498525)) (.node (.leaf 41745179817808) (.empty))) (.node (.node (.leaf 372586044840636)
  (.empty)) (.node (.leaf 32228638142261) (.empty))))) (.node (.node (.node (.node (.leaf
  584255921238942) (.leaf 121623685069618)) (.node (.leaf 7156780404431) (.empty))) (.node (.node
  (.leaf 25994720009100) (.empty)) (.node (.leaf 39884450691593) (.empty)))) (.node (.node (.node
  (.leaf 60185278268366) (.empty)) (.node (.leaf 21020572981040) (.empty))) (.node (.node (.leaf
  35309419545563) (.empty)) (.node (.leaf 640147703363048) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 218574100522212) (.leaf 18672834234250)) (.node (.leaf
  110734122942475) (.empty))) (.node (.node (.leaf 272434533667097) (.empty)) (.node (.leaf
  119492012342538) (.empty)))) (.node (.node (.node (.leaf 40855187857336) (.leaf
  133943944479988)) (.node (.leaf 14390168450419) (.empty))) (.node (.node (.leaf 570028589563714)
  (.empty)) (.node (.leaf 42199476464474) (.empty))))) (.node (.node (.node (.node (.leaf
  17981737939659) (.leaf 145830210674743)) (.node (.leaf 166254391623987) (.empty))) (.node (.node
  (.leaf 20116681221806) (.empty)) (.node (.leaf 82743740851885) (.empty)))) (.node (.node (.node
  (.leaf 22043256618166) (.empty)) (.node (.leaf 40227751692210) (.empty))) (.node (.node (.leaf
  39688352507090) (.empty)) (.node (.leaf 57941857525369) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 15220063635535) (.leaf 29378680054992)) (.node (.leaf 70400214940076)
  (.empty))) (.node (.node (.leaf 91357046341290) (.empty)) (.node (.leaf 888319659074245)
  (.empty)))) (.node (.node (.node (.leaf 58163066010585) (.leaf 148250866584348)) (.node (.leaf
  29514647071980) (.empty))) (.node (.node (.leaf 28839814704750) (.empty)) (.node (.leaf
  44539199853801) (.empty))))) (.node (.node (.node (.node (.leaf 14787495795144) (.leaf
  175743567989196)) (.node (.leaf 20920637597727) (.empty))) (.node (.node (.leaf 55310482851933)
  (.empty)) (.node (.leaf 32913865874506) (.empty)))) (.node (.node (.node (.leaf 96915622653773)
  (.empty)) (.node (.leaf 22864246955142) (.empty))) (.node (.node (.leaf 503732020899598)
  (.empty)) (.node (.leaf 29091470076180) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 67394907417590) (.leaf 62039093470646)) (.node (.leaf 52169568523375)
  (.empty))) (.node (.node (.leaf 31523281581949) (.empty)) (.node (.leaf 71583097331372)
  (.empty)))) (.node (.node (.node (.leaf 109499743147867) (.leaf 34232212957209)) (.node (.leaf
  25711378128676) (.empty))) (.node (.node (.leaf 104534195471757) (.empty)) (.node (.leaf
  40068529751735) (.empty))))) (.node (.node (.node (.node (.leaf 32011764098288) (.leaf
  250457976510785)) (.node (.leaf 15665652638776) (.empty))) (.node (.node (.leaf 70071729540724)
  (.empty)) (.node (.leaf 86446738333959) (.empty)))) (.node (.node (.node (.leaf 27353525122295)
  (.leaf 1769175332067914)) (.node (.leaf 46668215886033) (.empty))) (.node (.node (.leaf
  31333939174330) (.empty)) (.node (.leaf 47220986051902) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 145951595464986) (.leaf 43273944977699)) (.node (.leaf 43906342701260)
  (.empty))) (.node (.node (.leaf 36360835383880) (.empty)) (.node (.leaf 621552793191206)
  (.empty)))) (.node (.node (.node (.leaf 33948886607657) (.leaf 168304272086771)) (.node (.leaf
  41156406990164) (.empty))) (.node (.node (.leaf 25562192084743) (.empty)) (.node (.leaf
  169017524608984) (.empty))))) (.node (.node (.node (.node (.leaf 20363663926387) (.leaf
  59194871989415)) (.node (.leaf 14734920616558) (.empty))) (.node (.node (.leaf 357545590829080)
  (.empty)) (.node (.leaf 52341009649464) (.empty)))) (.node (.node (.node (.leaf 18914864730617)
  (.empty)) (.node (.leaf 358465343882762) (.empty))) (.node (.node (.leaf 24807085950785)
  (.empty)) (.node (.leaf 42284589340694) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 266910935264208) (.leaf 46438128474412)) (.node (.leaf 77555228624001) (.empty))) (.node
  (.node (.leaf 73082055884520) (.empty)) (.node (.leaf 69134302433438) (.empty)))) (.node (.node
  (.node (.leaf 19836701839789) (.leaf 435530574015008)) (.node (.leaf 75092763550392) (.empty)))
  (.node (.node (.leaf 404154093488246) (.empty)) (.node (.leaf 285924912262732) (.empty)))))
  (.node (.node (.node (.node (.leaf 101132484536220) (.leaf 59718404820876)) (.node (.leaf
  18001341893353) (.empty))) (.node (.node (.leaf 712829309369181) (.empty)) (.node (.leaf
  71303954444200) (.empty)))) (.node (.node (.node (.leaf 6991876396651) (.empty)) (.node (.leaf
  15787061012551) (.empty))) (.node (.node (.leaf 12313752731726) (.empty)) (.node (.leaf
  28022637786655) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 139338891670832) (.leaf
  30336250507475)) (.node (.leaf 18544199621986) (.empty))) (.node (.node (.leaf 543782115525441)
  (.empty)) (.node (.leaf 93422121797011) (.empty)))) (.node (.node (.node (.leaf 58786893287082)
  (.leaf 602686471232975)) (.node (.leaf 11493201016369) (.empty))) (.node (.node (.leaf
  196991732386435) (.empty)) (.node (.leaf 1699857803329256) (.empty))))) (.node (.node (.node
  (.node (.leaf 83441542418495) (.leaf 240036044740589)) (.node (.leaf 141029246458056) (.empty)))
  (.node (.node (.leaf 327370132067154) (.empty)) (.node (.leaf 37235314908592) (.empty)))) (.node
  (.node (.node (.leaf 38444694237805) (.empty)) (.node (.leaf 12006898198936) (.empty))) (.node
  (.node (.leaf 34869339481281) (.empty)) (.node (.leaf 20711413836162) (.empty)))))))))

/-- Certificate definition `mergedSub01_3`. -/
def mergedSub01_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1300380594271677) (.leaf
  24790934082826)) (.node (.leaf 119629641490797) (.empty))) (.node (.node (.leaf 77075621453084)
  (.empty)) (.node (.leaf 34256193667301) (.empty)))) (.node (.node (.node (.leaf 64243178970909)
  (.leaf 208702916039374)) (.node (.leaf 24464789638336) (.empty))) (.node (.node (.leaf
  55154745049706) (.empty)) (.node (.leaf 29692012900523) (.empty))))) (.node (.node (.node (.node
  (.leaf 28301685636387) (.leaf 149610813858639)) (.node (.leaf 23284305083160) (.empty))) (.node
  (.node (.leaf 41351774741615) (.empty)) (.node (.leaf 2374311354542144) (.empty)))) (.node
  (.node (.node (.leaf 10311465513392) (.leaf 333700618462331)) (.node (.leaf 8650976636859)
  (.empty))) (.node (.node (.leaf 48043526624446) (.empty)) (.node (.leaf 36706204842555)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 167502828113813) (.leaf 46276081418228))
  (.node (.leaf 316671759424248) (.empty))) (.node (.node (.leaf 61802509204956) (.empty)) (.node
  (.leaf 170173827778308) (.empty)))) (.node (.node (.node (.leaf 19898153246212) (.leaf
  163175059471411)) (.node (.leaf 25900266642505) (.empty))) (.node (.node (.leaf 84154444616583)
  (.empty)) (.node (.leaf 93314735392241) (.empty))))) (.node (.node (.node (.node (.leaf
  19770569659778) (.leaf 206813962965601)) (.node (.leaf 15218284171592) (.empty))) (.node (.node
  (.leaf 28437736895130) (.empty)) (.node (.leaf 386104056502717) (.empty)))) (.node (.node (.node
  (.leaf 132242002783152) (.empty)) (.node (.leaf 46266851885757) (.empty))) (.node (.node (.leaf
  18982528006922) (.empty)) (.node (.leaf 74248771461846) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 43014639005284) (.leaf 55890488445138)) (.node (.leaf
  57998189830699) (.empty))) (.node (.node (.leaf 119363548900429) (.empty)) (.node (.leaf
  26229002728773) (.empty)))) (.node (.node (.node (.leaf 103769741315786) (.leaf 42287177495559))
  (.node (.leaf 20007309713912) (.empty))) (.node (.node (.leaf 368521924874786) (.empty)) (.node
  (.leaf 68132382520275) (.empty))))) (.node (.node (.node (.node (.leaf 111855130378550) (.leaf
  148794863482570)) (.node (.leaf 13907609434958) (.empty))) (.node (.node (.leaf 39372267248477)
  (.empty)) (.node (.leaf 153484760069205) (.empty)))) (.node (.node (.node (.leaf 28435360253636)
  (.empty)) (.node (.leaf 34290997440730) (.empty))) (.node (.node (.leaf 32752294685004)
  (.empty)) (.node (.leaf 39176237641040) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  21505996013792) (.leaf 21208534384166)) (.node (.leaf 21491847446344) (.empty))) (.node (.node
  (.leaf 98376554387966) (.empty)) (.node (.leaf 756400739808013) (.empty)))) (.node (.node (.node
  (.leaf 29405366736699) (.leaf 273918190779384)) (.node (.leaf 26813976970337) (.empty))) (.node
  (.node (.leaf 499716924901834) (.empty)) (.node (.leaf 118298726086684) (.empty))))) (.node
  (.node (.node (.node (.leaf 32407483432915) (.leaf 511407901373547)) (.node (.leaf
  24354517764560) (.empty))) (.node (.node (.leaf 370720846278663) (.empty)) (.node (.leaf
  35936231386006) (.empty)))) (.node (.node (.node (.leaf 141940066078411) (.empty)) (.node (.leaf
  13120153651416) (.empty))) (.node (.node (.leaf 33711020098917) (.empty)) (.node (.leaf
  47469849264106) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  261811945349239) (.leaf 30204285436893)) (.node (.leaf 37127524680097) (.empty))) (.node (.node
  (.leaf 21560778315108) (.empty)) (.node (.leaf 73818533171025) (.empty)))) (.node (.node (.node
  (.leaf 36060448826946) (.leaf 132342302916351)) (.node (.leaf 43560968933398) (.empty))) (.node
  (.node (.leaf 469956929125468) (.empty)) (.node (.leaf 82876192749060) (.empty))))) (.node
  (.node (.node (.node (.leaf 37258309736784) (.leaf 69040978240130)) (.node (.leaf
  212125960786686) (.empty))) (.node (.node (.leaf 41043227305550) (.empty)) (.node (.leaf
  44374703810175) (.empty)))) (.node (.node (.node (.leaf 47090742551278) (.leaf
  1640200327079971)) (.node (.leaf 57118861080545) (.empty))) (.node (.node (.leaf 32939862871065)
  (.empty)) (.node (.leaf 111750125910458) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  67865184498629) (.leaf 20185079124248)) (.node (.leaf 34271617447228) (.empty))) (.node (.node
  (.leaf 38973688074074) (.empty)) (.node (.leaf 64446513014035) (.empty)))) (.node (.node (.node
  (.leaf 28138563770934) (.leaf 731824661613495)) (.node (.leaf 653238033285666) (.empty))) (.node
  (.node (.leaf 36080446419791) (.empty)) (.node (.leaf 113580464606772) (.empty))))) (.node
  (.node (.node (.node (.leaf 31418974391486) (.leaf 45401732447652)) (.node (.leaf
  50868572563845) (.empty))) (.node (.node (.leaf 132920873161996) (.empty)) (.node (.leaf
  66228472941236) (.empty)))) (.node (.node (.node (.leaf 9007550422560) (.empty)) (.node (.leaf
  9246098527446) (.empty))) (.node (.node (.leaf 21247104617526) (.empty)) (.node (.leaf
  84277008787509) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 135875272452111)
  (.leaf 260018120268188)) (.node (.leaf 37377477012622) (.empty))) (.node (.node (.leaf
  131887219978160) (.empty)) (.node (.leaf 61538337410572) (.empty)))) (.node (.node (.node (.leaf
  72142715413575) (.leaf 53541974619832)) (.node (.leaf 19798712822008) (.empty))) (.node (.node
  (.leaf 1034873927279350) (.empty)) (.node (.leaf 44449948940970) (.empty))))) (.node (.node
  (.node (.node (.leaf 518560376278175) (.leaf 65133957757504)) (.node (.leaf 9121070315280)
  (.empty))) (.node (.node (.leaf 19800268757871) (.empty)) (.node (.leaf 33157446851362)
  (.empty)))) (.node (.node (.node (.leaf 41443337015163) (.empty)) (.node (.leaf 150985182615802)
  (.empty))) (.node (.node (.leaf 38902917236916) (.empty)) (.node (.leaf 286895002337594)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 25807105493738) (.leaf 589182769054147))
  (.node (.leaf 9221111283904) (.empty))) (.node (.node (.leaf 54495795297293) (.empty)) (.node
  (.leaf 96872405681116) (.empty)))) (.node (.node (.node (.leaf 240536519270240) (.leaf
  125495836875314)) (.node (.leaf 20809700383166) (.empty))) (.node (.node (.leaf 80499624721423)
  (.empty)) (.node (.leaf 733848930145824) (.empty))))) (.node (.node (.node (.node (.leaf
  69546601440194) (.leaf 67697934679986)) (.node (.leaf 64392262707567) (.empty))) (.node (.node
  (.leaf 339304498246609) (.empty)) (.node (.leaf 47151009370605) (.empty)))) (.node (.node (.node
  (.leaf 21379048594747) (.empty)) (.node (.leaf 42605068124820) (.empty))) (.node (.node (.leaf
  53482900770668) (.empty)) (.node (.leaf 58891968136266) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 197576100417545) (.leaf 22468137177996)) (.node (.leaf
  29117092222220) (.empty))) (.node (.node (.leaf 477931375671288) (.empty)) (.node (.leaf
  38728685635650) (.empty)))) (.node (.node (.node (.leaf 170009455448221) (.leaf
  424607431282050)) (.node (.leaf 13874995562732) (.empty))) (.node (.node (.leaf 58513582914410)
  (.empty)) (.node (.leaf 45494834353121) (.empty))))) (.node (.node (.node (.node (.leaf
  35981162923354) (.leaf 263846906972378)) (.node (.leaf 21862835321376) (.empty))) (.node (.node
  (.leaf 112220423827033) (.empty)) (.node (.leaf 93310690441687) (.empty)))) (.node (.node (.node
  (.leaf 12245805650428) (.leaf 312436261667588)) (.node (.leaf 14275135270388) (.empty))) (.node
  (.node (.leaf 519269461587233) (.empty)) (.node (.leaf 179829119277103) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 54346633491005) (.leaf 140136457614034)) (.node (.leaf
  99213935404041) (.empty))) (.node (.node (.leaf 118719060616096) (.empty)) (.node (.leaf
  25596526837204) (.empty)))) (.node (.node (.node (.leaf 36204681490064) (.leaf 532320553947364))
  (.node (.leaf 35772947419554) (.empty))) (.node (.node (.leaf 96189505360525) (.empty)) (.node
  (.leaf 30607455794845) (.empty))))) (.node (.node (.node (.node (.leaf 31776482806991) (.leaf
  722705955172646)) (.node (.leaf 51683004858114) (.empty))) (.node (.node (.leaf 55028690686188)
  (.empty)) (.node (.leaf 56875154045437) (.empty)))) (.node (.node (.node (.leaf 41243932393306)
  (.empty)) (.node (.leaf 16165568640169) (.empty))) (.node (.node (.leaf 39191549330672)
  (.empty)) (.node (.leaf 111519996574346) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 124343584018868) (.leaf 80049587956969)) (.node (.leaf 66512603407796) (.empty)))
  (.node (.node (.leaf 57474600643693) (.empty)) (.node (.leaf 56422963069902) (.empty)))) (.node
  (.node (.node (.leaf 132988887043057) (.leaf 107901750178106)) (.node (.leaf 25639216636739)
  (.empty))) (.node (.node (.leaf 411504954360987) (.empty)) (.node (.leaf 42139573116441)
  (.empty))))) (.node (.node (.node (.node (.leaf 44701898241990) (.leaf 39938035659056)) (.node
  (.leaf 5332462307409) (.empty))) (.node (.node (.leaf 24235913015845) (.empty)) (.node (.leaf
  59271933157735) (.empty)))) (.node (.node (.node (.leaf 10584774580708) (.empty)) (.node (.leaf
  246171551521571) (.empty))) (.node (.node (.leaf 71424337204701) (.empty)) (.node (.leaf
  71855100946394) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 40077559428087) (.leaf
  37627055885254)) (.node (.leaf 79499512792701) (.empty))) (.node (.node (.leaf 36246709251273)
  (.empty)) (.node (.leaf 232183290649244) (.empty)))) (.node (.node (.node (.leaf
  213790619199711) (.leaf 74666711623269)) (.node (.leaf 111856268648376) (.empty))) (.node (.node
  (.leaf 184887094565016) (.empty)) (.node (.leaf 86336450934141) (.empty))))) (.node (.node
  (.node (.node (.leaf 31789101519387) (.leaf 166522746644609)) (.node (.leaf 19261987254117)
  (.empty))) (.node (.node (.leaf 82596445942360) (.empty)) (.node (.leaf 23561130618156)
  (.empty)))) (.node (.node (.node (.leaf 11299801880406) (.empty)) (.node (.leaf
  1051589801155558) (.empty))) (.node (.node (.leaf 29694161590216) (.empty)) (.node (.leaf
  23557745841500) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  324802000796834) (.leaf 22183368864458)) (.node (.leaf 35740406347788) (.empty))) (.node (.node
  (.leaf 59906885237832) (.empty)) (.node (.leaf 22885052814059) (.empty)))) (.node (.node (.node
  (.leaf 30594184551516) (.leaf 29568344563500)) (.node (.leaf 14857457376073) (.empty))) (.node
  (.node (.leaf 192632088763714) (.empty)) (.node (.leaf 5711099165099782) (.empty))))) (.node
  (.node (.node (.node (.leaf 122590842090482) (.leaf 241851890532623)) (.node (.leaf
  25550768892823) (.empty))) (.node (.node (.leaf 72266054621597) (.empty)) (.node (.leaf
  70661209346389) (.empty)))) (.node (.node (.node (.leaf 12335851115700) (.empty)) (.node (.leaf
  28243093367213) (.empty))) (.node (.node (.leaf 22194602431574) (.empty)) (.node (.leaf
  176973184000944) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 142271224169514) (.leaf
  18083230480580)) (.node (.leaf 11948344031341) (.empty))) (.node (.node (.leaf 90312588226902)
  (.empty)) (.node (.leaf 86278296421023) (.empty)))) (.node (.node (.node (.leaf 28144441708779)
  (.leaf 1505286457747155)) (.node (.leaf 149695805668733) (.empty))) (.node (.node (.leaf
  21540520093002) (.empty)) (.node (.leaf 688211378147463) (.empty))))) (.node (.node (.node
  (.node (.leaf 226230615696186) (.leaf 303849150604200)) (.node (.leaf 19432098169475) (.empty)))
  (.node (.node (.leaf 163578465826220) (.empty)) (.node (.leaf 60615683404900) (.empty)))) (.node
  (.node (.node (.leaf 20209611245980) (.empty)) (.node (.leaf 15903023066721) (.empty))) (.node
  (.node (.leaf 31201864866404) (.empty)) (.node (.leaf 71178143736769) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 84288647887157) (.leaf 44209546651295)) (.node (.leaf
  459545172734979) (.empty))) (.node (.node (.leaf 118581763856201) (.empty)) (.node (.leaf
  93093596023974) (.empty)))) (.node (.node (.node (.leaf 10627428541987) (.leaf 155681678527539))
  (.node (.leaf 33512798761790) (.empty))) (.node (.node (.leaf 178947947229259) (.empty)) (.node
  (.leaf 56837869651958) (.empty))))) (.node (.node (.node (.node (.leaf 43379943397645) (.leaf
  124687630918526)) (.node (.leaf 58504924489183) (.empty))) (.node (.node (.leaf 21225784234471)
  (.empty)) (.node (.leaf 35475600931116) (.empty)))) (.node (.node (.node (.leaf 51661244245978)
  (.empty)) (.node (.leaf 20110717088458) (.empty))) (.node (.node (.leaf 58933394521779)
  (.empty)) (.node (.leaf 39052347405866) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  75127376531996) (.leaf 85803694614654)) (.node (.leaf 24212155472022) (.empty))) (.node (.node
  (.leaf 297628458530186) (.empty)) (.node (.leaf 153785736501140) (.empty)))) (.node (.node
  (.node (.leaf 87712162237480) (.leaf 1214651847665508)) (.node (.leaf 20420204457659) (.empty)))
  (.node (.node (.leaf 50752036966254) (.empty)) (.node (.leaf 124863015757927) (.empty)))))
  (.node (.node (.node (.node (.leaf 25185834880582) (.leaf 63554198820824)) (.node (.leaf
  26794172219100) (.empty))) (.node (.node (.leaf 37804113400053) (.empty)) (.node (.leaf
  20151694392563) (.empty)))) (.node (.node (.node (.leaf 22138105211235) (.empty)) (.node (.leaf
  19271927286086) (.empty))) (.node (.node (.leaf 527627697276604) (.empty)) (.node (.leaf
  22599717560998) (.empty)))))))))

/-- Certificate definition `mergedSub01_4`. -/
def mergedSub01_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1287941139051400) (.leaf
  28677061801253)) (.node (.leaf 68774430781543) (.empty))) (.node (.node (.leaf 24363483285992)
  (.empty)) (.node (.leaf 13706831876924) (.empty)))) (.node (.node (.node (.leaf 40782978535288)
  (.leaf 72916587622452)) (.node (.leaf 22849154125068) (.empty))) (.node (.node (.leaf
  553586148046172) (.empty)) (.node (.leaf 21342508504011) (.empty))))) (.node (.node (.node
  (.node (.leaf 18781170286011) (.leaf 115352080365447)) (.node (.leaf 124683899243222) (.empty)))
  (.node (.node (.leaf 43436624188328) (.empty)) (.node (.leaf 61089856167239) (.empty)))) (.node
  (.node (.node (.leaf 30261603089031) (.leaf 557781277396692)) (.node (.leaf 21562140762702)
  (.empty))) (.node (.node (.leaf 315573290900572) (.empty)) (.node (.leaf 275250577239740)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 44343928814999) (.leaf 23393464739163))
  (.node (.leaf 83288084346532) (.empty))) (.node (.node (.leaf 81378719010661) (.empty)) (.node
  (.leaf 26196651339849) (.empty)))) (.node (.node (.node (.leaf 26997350301350) (.leaf
  1482337991509957)) (.node (.leaf 76132712816244) (.empty))) (.node (.node (.leaf
  341582348385010) (.empty)) (.node (.leaf 24598776803223) (.empty))))) (.node (.node (.node
  (.node (.leaf 55539591970064) (.leaf 119459672755603)) (.node (.leaf 24095723208066) (.empty)))
  (.node (.node (.leaf 36230513149664) (.empty)) (.node (.leaf 91289842926373) (.empty)))) (.node
  (.node (.node (.leaf 16916970792378) (.empty)) (.node (.leaf 83715297075113) (.empty))) (.node
  (.node (.leaf 34480265969407) (.empty)) (.node (.leaf 78151703435660) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 285023556326540) (.leaf 13041072229299)) (.node (.leaf
  46286985565615) (.empty))) (.node (.node (.leaf 336621615913147) (.empty)) (.node (.leaf
  94911883499367) (.empty)))) (.node (.node (.node (.leaf 36740689310025) (.leaf 81308643019464))
  (.node (.leaf 14714274342035) (.empty))) (.node (.node (.leaf 95340702126874) (.empty)) (.node
  (.leaf 244141785744110) (.empty))))) (.node (.node (.node (.node (.leaf 64881480347496) (.leaf
  300452222379216)) (.node (.leaf 108268107203932) (.empty))) (.node (.node (.leaf 21532109894680)
  (.empty)) (.node (.leaf 210622267943746) (.empty)))) (.node (.node (.node (.leaf 18112406650540)
  (.empty)) (.node (.leaf 12661726105328) (.empty))) (.node (.node (.leaf 26234898501192)
  (.empty)) (.node (.leaf 25331949118494) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  54795404392327) (.leaf 51023140971688)) (.node (.leaf 68728280827811) (.empty))) (.node (.node
  (.leaf 162976363976223) (.empty)) (.node (.leaf 800910481617496) (.empty)))) (.node (.node
  (.node (.leaf 31558452635344) (.leaf 243197332327043)) (.node (.leaf 43273044559627) (.empty)))
  (.node (.node (.leaf 51027865204929) (.empty)) (.node (.leaf 99578153132804) (.empty))))) (.node
  (.node (.node (.node (.leaf 12934380249693) (.leaf 203145975736182)) (.node (.leaf
  8395561835969) (.empty))) (.node (.node (.leaf 61826093403582) (.empty)) (.node (.leaf
  869819324771913) (.empty)))) (.node (.node (.node (.leaf 27071832156232) (.empty)) (.node (.leaf
  20022758455134) (.empty))) (.node (.node (.leaf 33200763270435) (.empty)) (.node (.leaf
  25532136324741) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  105667270423093) (.leaf 642647858062790)) (.node (.leaf 31073787714633) (.empty))) (.node (.node
  (.leaf 37727528277316) (.empty)) (.node (.leaf 40396362815567) (.empty)))) (.node (.node (.node
  (.leaf 965646338783962) (.leaf 42855121722952)) (.node (.leaf 21604150013736) (.empty))) (.node
  (.node (.leaf 38389810208128) (.empty)) (.node (.leaf 30386414146839) (.empty))))) (.node (.node
  (.node (.node (.leaf 13304609756451) (.leaf 799211869562366)) (.node (.leaf 7648207387028)
  (.empty))) (.node (.node (.leaf 25817742478272) (.empty)) (.node (.leaf 84105613143245)
  (.empty)))) (.node (.node (.node (.leaf 61756292734151) (.leaf 570961861664068)) (.node (.leaf
  19777924920877) (.empty))) (.node (.node (.leaf 126204069432488) (.empty)) (.node (.leaf
  80962747709916) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 126624472012630) (.leaf
  133935278950285)) (.node (.leaf 19655611294534) (.empty))) (.node (.node (.leaf 45686242607096)
  (.empty)) (.node (.leaf 143624164607304) (.empty)))) (.node (.node (.node (.leaf 57584368104724)
  (.leaf 79279943374310)) (.node (.leaf 24846540169920) (.empty))) (.node (.node (.leaf
  374043031404560) (.empty)) (.node (.leaf 29795230808986) (.empty))))) (.node (.node (.node
  (.node (.leaf 95221621525178) (.leaf 398902760711792)) (.node (.leaf 39739976151938) (.empty)))
  (.node (.node (.leaf 35336292817731) (.empty)) (.node (.leaf 19950290564073) (.empty)))) (.node
  (.node (.node (.leaf 249024345849048) (.empty)) (.node (.leaf 25923570262234) (.empty))) (.node
  (.node (.leaf 34166644755127) (.empty)) (.node (.leaf 142893411483876) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 96916151288209) (.leaf 50845411255613)) (.node (.leaf
  102086825380256) (.empty))) (.node (.node (.leaf 49248290131100) (.empty)) (.node (.leaf
  92171622835302) (.empty)))) (.node (.node (.node (.leaf 27383390936336) (.leaf 151244193135265))
  (.node (.leaf 52370644097746) (.empty))) (.node (.node (.leaf 1192073405019358) (.empty)) (.node
  (.leaf 104146129315922) (.empty))))) (.node (.node (.node (.node (.leaf 198452808917740) (.leaf
  52656617152578)) (.node (.leaf 34211984562048) (.empty))) (.node (.node (.leaf 44610198543876)
  (.empty)) (.node (.leaf 42687200366066) (.empty)))) (.node (.node (.node (.leaf 11159140407526)
  (.empty)) (.node (.leaf 307237532784568) (.empty))) (.node (.node (.leaf 17568116448441)
  (.empty)) (.node (.leaf 18460665848981) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  64912756164350) (.leaf 30863703690981)) (.node (.leaf 18976975958778) (.empty))) (.node (.node
  (.leaf 69229960009014) (.empty)) (.node (.leaf 263301359499054) (.empty)))) (.node (.node (.node
  (.leaf 78520064689995) (.leaf 186994299478178)) (.node (.leaf 43234647476634) (.empty))) (.node
  (.node (.leaf 262497771524618) (.empty)) (.node (.leaf 317621826947160) (.empty))))) (.node
  (.node (.node (.node (.leaf 30182264592214) (.leaf 52002177499819)) (.node (.leaf
  193705774234475) (.empty))) (.node (.node (.leaf 100850592603875) (.empty)) (.node (.leaf
  36831554762592) (.empty)))) (.node (.node (.node (.leaf 10460840968351) (.empty)) (.node (.leaf
  17091442557374) (.empty))) (.node (.node (.leaf 39276668231734) (.empty)) (.node (.leaf
  16692359097890) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  155678528585688) (.leaf 40337841509362)) (.node (.leaf 74805999498391) (.empty))) (.node (.node
  (.leaf 13355719007019) (.empty)) (.node (.leaf 87251387963294) (.empty)))) (.node (.node (.node
  (.leaf 241183988077851) (.leaf 85409063951197)) (.node (.leaf 21544352271506) (.empty))) (.node
  (.node (.leaf 23708723874225) (.empty)) (.node (.leaf 57539563632023) (.empty))))) (.node (.node
  (.node (.node (.leaf 22205677054293) (.leaf 199822560108805)) (.node (.leaf 17367427775205)
  (.empty))) (.node (.node (.leaf 38755593465614) (.empty)) (.node (.leaf 95703278195605)
  (.empty)))) (.node (.node (.node (.leaf 23893214959001) (.leaf 270291611290335)) (.node (.leaf
  148803465202224) (.empty))) (.node (.node (.leaf 131409756118063) (.empty)) (.node (.leaf
  46397010113586) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 38622703244699) (.leaf
  78521856278499)) (.node (.leaf 55604553103058) (.empty))) (.node (.node (.leaf 47218982944936)
  (.empty)) (.node (.leaf 186885635992283) (.empty)))) (.node (.node (.node (.leaf 19851017164942)
  (.leaf 174422994987535)) (.node (.leaf 21429885023914) (.empty))) (.node (.node (.leaf
  165220385673274) (.empty)) (.node (.leaf 32839776891127) (.empty))))) (.node (.node (.node
  (.node (.leaf 43456534224060) (.leaf 164011131334313)) (.node (.leaf 10316054416119) (.empty)))
  (.node (.node (.leaf 23923720628806) (.empty)) (.node (.leaf 34725974398710) (.empty)))) (.node
  (.node (.node (.leaf 30569190969694) (.empty)) (.node (.leaf 86533967193948) (.empty))) (.node
  (.node (.leaf 62723915138761) (.empty)) (.node (.leaf 93067714316946) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 143879291925976) (.leaf 21885376876649)) (.node (.leaf
  81092447138553) (.empty))) (.node (.node (.leaf 681271017474445) (.empty)) (.node (.leaf
  48933772819477) (.empty)))) (.node (.node (.node (.leaf 46737398043056) (.leaf 293445031680820))
  (.node (.leaf 7831705205691) (.empty))) (.node (.node (.leaf 185068071691524) (.empty)) (.node
  (.leaf 141037806677089) (.empty))))) (.node (.node (.node (.node (.leaf 27663454003715) (.leaf
  470279387702303)) (.node (.leaf 42112512615129) (.empty))) (.node (.node (.leaf 66506701026351)
  (.empty)) (.node (.leaf 143926108532676) (.empty)))) (.node (.node (.node (.leaf 72128747028711)
  (.empty)) (.node (.leaf 26395131995180) (.empty))) (.node (.node (.leaf 19019959311335)
  (.empty)) (.node (.leaf 27111859424598) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  30004488399976) (.leaf 50989960382472)) (.node (.leaf 19545739226943) (.empty))) (.node (.node
  (.leaf 745522379581855) (.empty)) (.node (.leaf 443441720211334) (.empty)))) (.node (.node
  (.node (.leaf 33906325318093) (.leaf 1590182156648637)) (.node (.leaf 16085072793200) (.empty)))
  (.node (.node (.leaf 32747108887451) (.empty)) (.node (.leaf 53320551013652) (.empty))))) (.node
  (.node (.node (.node (.leaf 30473908001579) (.leaf 429436679847748)) (.node (.leaf
  72914134708147) (.empty))) (.node (.node (.leaf 60715838040150) (.empty)) (.node (.leaf
  54458786513053) (.empty)))) (.node (.node (.node (.leaf 27615013741176) (.empty)) (.node (.leaf
  54159870064197) (.empty))) (.node (.node (.leaf 229432571094857) (.empty)) (.node (.leaf
  46797210572159) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  44469255617680) (.leaf 16567379478950)) (.node (.leaf 93929260715968) (.empty))) (.node (.node
  (.leaf 108107234676355) (.empty)) (.node (.leaf 33165463434234) (.empty)))) (.node (.node (.node
  (.leaf 50959698280020) (.leaf 66065925465818)) (.node (.leaf 27512207906900) (.empty))) (.node
  (.node (.leaf 114957546461494) (.empty)) (.node (.leaf 53214577310214) (.empty))))) (.node
  (.node (.node (.node (.leaf 23126045230923) (.leaf 145551788119430)) (.node (.leaf
  34935520678484) (.empty))) (.node (.node (.leaf 46123913690507) (.empty)) (.node (.leaf
  51504034523208) (.empty)))) (.node (.node (.node (.leaf 61090243181946) (.leaf
  2310955050959104)) (.node (.leaf 19439094007687) (.empty))) (.node (.node (.leaf 50630231692377)
  (.empty)) (.node (.leaf 96846362933270) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  65486334262010) (.leaf 31461779986704)) (.node (.leaf 433626243751247) (.empty))) (.node (.node
  (.leaf 35537431875695) (.empty)) (.node (.leaf 120872703224008) (.empty)))) (.node (.node (.node
  (.leaf 18284999980827) (.leaf 197052027939541)) (.node (.leaf 109300968854950) (.empty))) (.node
  (.node (.leaf 54432310813456) (.empty)) (.node (.leaf 104250437698732) (.empty))))) (.node
  (.node (.node (.node (.leaf 22273437432514) (.leaf 124109705383035)) (.node (.leaf
  10049134248772) (.empty))) (.node (.node (.leaf 658906405687295) (.empty)) (.node (.leaf
  23973120193503) (.empty)))) (.node (.node (.node (.leaf 25698312784314) (.empty)) (.node (.leaf
  24894529805088) (.empty))) (.node (.node (.leaf 91838889540419) (.empty)) (.node (.leaf
  47014855680442) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 85587293765927)
  (.leaf 109203586758898)) (.node (.leaf 41236487808378) (.empty))) (.node (.node (.leaf
  97775748432927) (.empty)) (.node (.leaf 83351123178126) (.empty)))) (.node (.node (.node (.leaf
  35117149696679) (.leaf 95731375172197)) (.node (.leaf 99066153291700) (.empty))) (.node (.node
  (.leaf 386149706664628) (.empty)) (.node (.leaf 474284746958767) (.empty))))) (.node (.node
  (.node (.node (.leaf 414107817261496) (.leaf 104010461177838)) (.node (.leaf 8692789637299)
  (.empty))) (.node (.node (.leaf 81643912823053) (.empty)) (.node (.leaf 215658551889461)
  (.empty)))) (.node (.node (.node (.leaf 6430396785428) (.empty)) (.node (.leaf 32719475140394)
  (.empty))) (.node (.node (.leaf 21817659822192) (.empty)) (.node (.leaf 297760187206772)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 1486410062187818) (.leaf
  31656127024719)) (.node (.leaf 9921649966948) (.empty))) (.node (.node (.leaf 39624857585903)
  (.empty)) (.node (.leaf 58393952508174) (.empty)))) (.node (.node (.node (.leaf 23634569683826)
  (.leaf 174818694379303)) (.node (.leaf 21686793606399) (.empty))) (.node (.node (.leaf
  64313355424095) (.empty)) (.node (.leaf 32306683826546214) (.empty))))) (.node (.node (.node
  (.node (.leaf 171457386971378) (.leaf 117727792788594)) (.node (.leaf 174427997222289)
  (.empty))) (.node (.node (.leaf 219748901727584) (.empty)) (.node (.leaf 25452901023292)
  (.empty)))) (.node (.node (.node (.leaf 88542551636662) (.empty)) (.node (.leaf 25820553730802)
  (.empty))) (.node (.node (.leaf 27784880652225) (.empty)) (.node (.leaf 19299445143822)
  (.empty)))))))))

/-- Certificate definition `mergedSub01_5`. -/
def mergedSub01_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 419624949184676) (.leaf
  13766079793528)) (.node (.leaf 83068051008885) (.empty))) (.node (.node (.leaf 34162579732007)
  (.empty)) (.node (.leaf 36431432788873) (.empty)))) (.node (.node (.node (.leaf 44435232516421)
  (.leaf 178430740040707)) (.node (.leaf 52865386680208) (.empty))) (.node (.node (.leaf
  28741707436955) (.empty)) (.node (.leaf 41265789956028) (.empty))))) (.node (.node (.node (.node
  (.leaf 15560870950850) (.leaf 79212039231112)) (.node (.leaf 92013208984872) (.empty))) (.node
  (.node (.leaf 111754107278024) (.empty)) (.node (.leaf 358330131426152) (.empty)))) (.node
  (.node (.node (.leaf 9102219696563) (.leaf 812542282369062)) (.node (.leaf 7866872193235)
  (.empty))) (.node (.node (.leaf 70701032946068) (.empty)) (.node (.leaf 50200976024058)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 64419483647309) (.leaf 19377308953539))
  (.node (.leaf 4822274869785129) (.empty))) (.node (.node (.leaf 46712817293989) (.empty)) (.node
  (.leaf 24279622142952) (.empty)))) (.node (.node (.node (.leaf 21042342764138) (.leaf
  354254894255546)) (.node (.leaf 24779046517858) (.empty))) (.node (.node (.leaf 107049696938626)
  (.empty)) (.node (.leaf 36763361735849) (.empty))))) (.node (.node (.node (.node (.leaf
  27441019736367) (.leaf 243301482053574)) (.node (.leaf 122313823894694) (.empty))) (.node (.node
  (.leaf 38333004544600) (.empty)) (.node (.leaf 275357067623379) (.empty)))) (.node (.node (.node
  (.leaf 28480306631630) (.empty)) (.node (.leaf 86697470831554) (.empty))) (.node (.node (.leaf
  31603905935537) (.empty)) (.node (.leaf 58814891179106) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 35925303995794) (.leaf 198551780107451)) (.node (.leaf
  27824685526170) (.empty))) (.node (.node (.leaf 156745674824758) (.empty)) (.node (.leaf
  25943348220964) (.empty)))) (.node (.node (.node (.leaf 526559212412593) (.leaf 74209037837137))
  (.node (.leaf 10966006290951) (.empty))) (.node (.node (.leaf 120707359018769) (.empty)) (.node
  (.leaf 171491391493576) (.empty))))) (.node (.node (.node (.node (.leaf 32496053985100) (.leaf
  77704408897173)) (.node (.leaf 12996232036734) (.empty))) (.node (.node (.leaf 31201238524762)
  (.empty)) (.node (.leaf 274663680447341) (.empty)))) (.node (.node (.node (.leaf 23972382235138)
  (.empty)) (.node (.leaf 42056610769984) (.empty))) (.node (.node (.leaf 37651994853138)
  (.empty)) (.node (.leaf 162448431382820) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  54455009776925) (.leaf 37657100448208)) (.node (.leaf 16447229460433) (.empty))) (.node (.node
  (.leaf 66275712071821) (.empty)) (.node (.leaf 318554079929680) (.empty)))) (.node (.node (.node
  (.leaf 154622993091810) (.leaf 143196909003343)) (.node (.leaf 40850338295880) (.empty))) (.node
  (.node (.leaf 78177080747554) (.empty)) (.node (.leaf 270526726007177) (.empty))))) (.node
  (.node (.node (.node (.leaf 66027013074688) (.leaf 545970149589615)) (.node (.leaf
  11396277347889) (.empty))) (.node (.node (.leaf 66428226629955) (.empty)) (.node (.leaf
  25724580192404) (.empty)))) (.node (.node (.node (.leaf 97991652834734) (.empty)) (.node (.leaf
  43152185498377) (.empty))) (.node (.node (.leaf 20340746521245) (.empty)) (.node (.leaf
  90539747234599) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  96703767269845) (.leaf 20784646382997)) (.node (.leaf 23501942625306) (.empty))) (.node (.node
  (.leaf 36429460429808) (.empty)) (.node (.leaf 45098739901034) (.empty)))) (.node (.node (.node
  (.leaf 45438910683078) (.leaf 46245511515136)) (.node (.leaf 17785779603327) (.empty))) (.node
  (.node (.leaf 1188334427513761) (.empty)) (.node (.leaf 45995464867353) (.empty))))) (.node
  (.node (.node (.node (.leaf 70068518586319) (.leaf 116119930591932)) (.node (.leaf
  14047579911999) (.empty))) (.node (.node (.leaf 123883473200681) (.empty)) (.node (.leaf
  43250067241672) (.empty)))) (.node (.node (.node (.leaf 69260220584158) (.leaf
  10281263530864202)) (.node (.leaf 26050515903520) (.empty))) (.node (.node (.leaf
  49381260916838) (.empty)) (.node (.leaf 262774604614024) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 84142405809336) (.leaf 28111040655096)) (.node (.leaf 25478221895404)
  (.empty))) (.node (.node (.leaf 69594803138744) (.empty)) (.node (.leaf 157608462118261)
  (.empty)))) (.node (.node (.node (.leaf 30496764601565) (.leaf 3030120948938842)) (.node (.leaf
  123522242759692) (.empty))) (.node (.node (.leaf 67571863424616) (.empty)) (.node (.leaf
  56157125255121) (.empty))))) (.node (.node (.node (.node (.leaf 131060978381031) (.leaf
  84128886892574)) (.node (.leaf 22781583410186) (.empty))) (.node (.node (.leaf 197847759712608)
  (.empty)) (.node (.leaf 19107318468984) (.empty)))) (.node (.node (.node (.leaf 7063072796250)
  (.empty)) (.node (.leaf 9042769912703) (.empty))) (.node (.node (.leaf 23188399649955) (.empty))
  (.node (.leaf 159815074117618) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  66049840747717) (.leaf 51490439483663)) (.node (.leaf 68059133181264) (.empty))) (.node (.node
  (.leaf 57203232796215) (.empty)) (.node (.leaf 305999187377080) (.empty)))) (.node (.node (.node
  (.leaf 16670994342851) (.leaf 33624621741643)) (.node (.leaf 11334905397802) (.empty))) (.node
  (.node (.leaf 470322168406484) (.empty)) (.node (.leaf 55655624047291) (.empty))))) (.node
  (.node (.node (.node (.leaf 351967758386207) (.leaf 177784639211923)) (.node (.leaf
  21784934700978) (.empty))) (.node (.node (.leaf 16406417087895) (.empty)) (.node (.leaf
  35641058432468) (.empty)))) (.node (.node (.node (.leaf 22319096043045) (.empty)) (.node (.leaf
  44119731679464) (.empty))) (.node (.node (.leaf 31424029015615) (.empty)) (.node (.leaf
  135002424819103) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 21475197035215) (.leaf
  120688832219898)) (.node (.leaf 15289628506780) (.empty))) (.node (.node (.leaf 53745374260060)
  (.empty)) (.node (.leaf 326253719110584) (.empty)))) (.node (.node (.node (.leaf 62514673044458)
  (.leaf 87992964082337)) (.node (.leaf 62775927470295) (.empty))) (.node (.node (.leaf
  32035622275908) (.empty)) (.node (.leaf 160534442104074) (.empty))))) (.node (.node (.node
  (.node (.leaf 99945874977687) (.leaf 37353146955576)) (.node (.leaf 71422622673840) (.empty)))
  (.node (.node (.leaf 84949322420368) (.empty)) (.node (.leaf 72314501345770) (.empty)))) (.node
  (.node (.node (.leaf 75672564356610) (.empty)) (.node (.leaf 91012964126445) (.empty))) (.node
  (.node (.leaf 44708795275440) (.empty)) (.node (.leaf 29055512623595) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 993710879692398) (.leaf 19223646969225))
  (.node (.leaf 30026471597982) (.empty))) (.node (.node (.leaf 48634994751788) (.empty)) (.node
  (.leaf 86296919413006) (.empty)))) (.node (.node (.node (.leaf 62290770394083) (.leaf
  95963390818563)) (.node (.leaf 25823121764777) (.empty))) (.node (.node (.leaf 27691375634150)
  (.empty)) (.node (.leaf 108709393364588) (.empty))))) (.node (.node (.node (.node (.leaf
  487172752852700) (.leaf 403709795843306)) (.node (.leaf 16155707138742) (.empty))) (.node (.node
  (.leaf 30490219996005) (.empty)) (.node (.leaf 68148422561720) (.empty)))) (.node (.node (.node
  (.leaf 18002447875599) (.leaf 506545904517638)) (.node (.leaf 13047855517825) (.empty))) (.node
  (.node (.leaf 286655529787792) (.empty)) (.node (.leaf 208583282735803) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 118523136475977) (.leaf 142145834920267)) (.node (.leaf
  28965521000684) (.empty))) (.node (.node (.leaf 65805367025227) (.empty)) (.node (.leaf
  39214186629933) (.empty)))) (.node (.node (.node (.leaf 34051062486534) (.leaf 300938251726756))
  (.node (.leaf 78615910373193) (.empty))) (.node (.node (.leaf 91389627185280) (.empty)) (.node
  (.leaf 185304449849472) (.empty))))) (.node (.node (.node (.node (.leaf 78031424515451) (.leaf
  90180070781818)) (.node (.leaf 23035673853712) (.empty))) (.node (.node (.leaf 33854437419470)
  (.empty)) (.node (.leaf 316076304408139) (.empty)))) (.node (.node (.node (.leaf 18626895526231)
  (.empty)) (.node (.leaf 22419958630029) (.empty))) (.node (.node (.leaf 59018457620346)
  (.empty)) (.node (.leaf 101516480197501) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 103316608508554) (.leaf 170440033300813)) (.node (.leaf 50819739010650) (.empty)))
  (.node (.node (.leaf 110109835248681) (.empty)) (.node (.leaf 182516162893165) (.empty))))
  (.node (.node (.node (.leaf 103330101792968) (.leaf 153791333222525)) (.node (.leaf
  14578670615354) (.empty))) (.node (.node (.leaf 454813333211625) (.empty)) (.node (.leaf
  77900543219415) (.empty))))) (.node (.node (.node (.node (.leaf 21571278198082) (.leaf
  49096972314698)) (.node (.leaf 5803142547723) (.empty))) (.node (.node (.leaf 13779266871305)
  (.empty)) (.node (.leaf 37561496319098) (.empty)))) (.node (.node (.node (.leaf 21995573246860)
  (.empty)) (.node (.leaf 62167852011438) (.empty))) (.node (.node (.leaf 626561752664268)
  (.empty)) (.node (.leaf 28828578341146) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  18592453177220) (.leaf 166400370547462)) (.node (.leaf 33730621252953) (.empty))) (.node (.node
  (.leaf 45635852624472) (.empty)) (.node (.leaf 159265146655812) (.empty)))) (.node (.node (.node
  (.leaf 176024773589412) (.leaf 57682419236116)) (.node (.leaf 51021595865269) (.empty))) (.node
  (.node (.leaf 279626995576404) (.empty)) (.node (.leaf 54587736855224) (.empty))))) (.node
  (.node (.node (.node (.leaf 16784827665095) (.leaf 203602683530060)) (.node (.leaf
  48674997307079) (.empty))) (.node (.node (.leaf 258612474331433) (.empty)) (.node (.leaf
  18075941783682) (.empty)))) (.node (.node (.node (.leaf 21194999460030) (.empty)) (.node (.leaf
  97640460476906) (.empty))) (.node (.node (.leaf 388809302956828) (.empty)) (.node (.leaf
  32967934676700) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  277420979071298) (.leaf 12720398265656)) (.node (.leaf 53564441158157) (.empty))) (.node (.node
  (.leaf 129147084584176) (.empty)) (.node (.leaf 24048835331815) (.empty)))) (.node (.node (.node
  (.leaf 59745207581276) (.leaf 24661822247576)) (.node (.leaf 41193684272529) (.empty))) (.node
  (.node (.leaf 460581216915767) (.empty)) (.node (.leaf 175538395499118) (.empty))))) (.node
  (.node (.node (.node (.leaf 29789280328836) (.leaf 172305066904974)) (.node (.leaf
  50652191285949) (.empty))) (.node (.node (.leaf 40470035973448) (.empty)) (.node (.leaf
  45309727977814) (.empty)))) (.node (.node (.node (.leaf 8546244073592) (.empty)) (.node (.leaf
  350543829183931) (.empty))) (.node (.node (.leaf 24126259808706) (.empty)) (.node (.leaf
  50014105819269) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 105590944058004) (.leaf
  27319317502050)) (.node (.leaf 13368113529713) (.empty))) (.node (.node (.leaf 54754024341013)
  (.empty)) (.node (.leaf 73707968180346) (.empty)))) (.node (.node (.node (.leaf 14651733745776)
  (.leaf 306779661934391)) (.node (.leaf 380075132581634) (.empty))) (.node (.node (.leaf
  71897515833436) (.empty)) (.node (.leaf 385526252805983) (.empty))))) (.node (.node (.node
  (.node (.leaf 54994910528451) (.leaf 213187660072065)) (.node (.leaf 61034386670617) (.empty)))
  (.node (.node (.leaf 318509793508293) (.empty)) (.node (.leaf 29791234360858) (.empty)))) (.node
  (.node (.node (.leaf 13670454705675) (.empty)) (.node (.leaf 23071661179160) (.empty))) (.node
  (.node (.leaf 18216773397709) (.empty)) (.node (.leaf 39197195113639) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 212578426722988) (.leaf 20252913520411)) (.node (.leaf
  183568368303000) (.empty))) (.node (.node (.leaf 151763680558571) (.empty)) (.node (.leaf
  145415014906180) (.empty)))) (.node (.node (.node (.leaf 19567671349157) (.leaf
  112745348846088)) (.node (.leaf 29390896818128) (.empty))) (.node (.node (.leaf 502029643340540)
  (.empty)) (.node (.leaf 189035386706570) (.empty))))) (.node (.node (.node (.node (.leaf
  66642057541012) (.leaf 577449031636839)) (.node (.leaf 17960752011465) (.empty))) (.node (.node
  (.leaf 44267522288238) (.empty)) (.node (.leaf 93750641304922) (.empty)))) (.node (.node (.node
  (.leaf 203959670231114) (.empty)) (.node (.leaf 13122784371963) (.empty))) (.node (.node (.leaf
  17956264433446) (.empty)) (.node (.leaf 35549104721193) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 32443329702401) (.leaf 166982936171575)) (.node (.leaf 85658818149762)
  (.empty))) (.node (.node (.leaf 695887966123700) (.empty)) (.node (.leaf 267008598704219)
  (.empty)))) (.node (.node (.node (.leaf 25470671633141) (.leaf 526799090433466)) (.node (.leaf
  9959638141818) (.empty))) (.node (.node (.leaf 46747940194284) (.empty)) (.node (.leaf
  150903596901584) (.empty))))) (.node (.node (.node (.node (.leaf 46852632081469) (.leaf
  418814422214931)) (.node (.leaf 45783793619549) (.empty))) (.node (.node (.leaf 33513660558360)
  (.empty)) (.node (.leaf 38571382814583) (.empty)))) (.node (.node (.node (.leaf 80134754146672)
  (.empty)) (.node (.leaf 9789826185144) (.empty))) (.node (.node (.leaf 66765216837859) (.empty))
  (.node (.leaf 57764963032479) (.empty)))))))))

/-- Certificate definition `mergedSub01_6`. -/
def mergedSub01_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 373522001972609) (.leaf
  30837649845897)) (.node (.leaf 44234124190434) (.empty))) (.node (.node (.leaf 54821467143828)
  (.empty)) (.node (.leaf 50858648738457) (.empty)))) (.node (.node (.node (.leaf 31028610316111)
  (.leaf 223430903424383)) (.node (.leaf 51416147805085) (.empty))) (.node (.node (.leaf
  113715597422291) (.empty)) (.node (.leaf 77650527664629) (.empty))))) (.node (.node (.node
  (.node (.leaf 257986988091937) (.leaf 83189578707786)) (.node (.leaf 24623876827314) (.empty)))
  (.node (.node (.leaf 65546669455716) (.empty)) (.node (.leaf 178106053739252) (.empty)))) (.node
  (.node (.node (.leaf 11819425530294) (.leaf 515205625981231)) (.node (.leaf 11654311567034)
  (.empty))) (.node (.node (.leaf 36138594384026) (.empty)) (.node (.leaf 1609815138973832)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 331071555305498) (.leaf 26572051673565))
  (.node (.leaf 193997956403541) (.empty))) (.node (.node (.leaf 66071793185970) (.empty)) (.node
  (.leaf 19515293054905) (.empty)))) (.node (.node (.node (.leaf 37742930458182) (.leaf
  919630019379088)) (.node (.leaf 51276133027815) (.empty))) (.node (.node (.leaf 52921476922292)
  (.empty)) (.node (.leaf 221357200408225) (.empty))))) (.node (.node (.node (.node (.leaf
  123147690052981) (.leaf 53073183309002)) (.node (.leaf 72506320134674) (.empty))) (.node (.node
  (.leaf 59824652781534) (.empty)) (.node (.leaf 588902493292380) (.empty)))) (.node (.node (.node
  (.leaf 18885241791785) (.empty)) (.node (.leaf 22674984585533) (.empty))) (.node (.node (.leaf
  14051441592208) (.empty)) (.node (.leaf 43423966925705) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 33314266927024) (.leaf 43720915327548)) (.node (.leaf
  101185211853621) (.empty))) (.node (.node (.leaf 681872582402447) (.empty)) (.node (.leaf
  85370920210804) (.empty)))) (.node (.node (.node (.leaf 20234021855922) (.leaf 183314758244685))
  (.node (.leaf 23838216059491) (.empty))) (.node (.node (.leaf 104023274295302) (.empty)) (.node
  (.leaf 143718929007225) (.empty))))) (.node (.node (.node (.node (.leaf 81341885866798) (.leaf
  127986129109152)) (.node (.leaf 42946737083337) (.empty))) (.node (.node (.leaf 22758945167005)
  (.empty)) (.node (.leaf 70919341317817) (.empty)))) (.node (.node (.node (.leaf 34556680790670)
  (.empty)) (.node (.leaf 20542777170888) (.empty))) (.node (.node (.leaf 254642262983756)
  (.empty)) (.node (.leaf 15400643628156) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  52753345514490) (.leaf 59264947658702)) (.node (.leaf 99273058095600) (.empty))) (.node (.node
  (.leaf 48512316757540) (.empty)) (.node (.leaf 614427492964721) (.empty)))) (.node (.node (.node
  (.leaf 32559040193996) (.leaf 172115065702962)) (.node (.leaf 19345904197880) (.empty))) (.node
  (.node (.leaf 40650485981879) (.empty)) (.node (.leaf 87767233571878) (.empty))))) (.node (.node
  (.node (.node (.leaf 16259376871268) (.leaf 551099544281286)) (.node (.leaf 7987313816636)
  (.empty))) (.node (.node (.leaf 77990377968522) (.empty)) (.node (.leaf 57647009890851)
  (.empty)))) (.node (.node (.node (.leaf 63200038315909) (.empty)) (.node (.leaf 34576072730536)
  (.empty))) (.node (.node (.leaf 227868515735124) (.empty)) (.node (.leaf 21936610413532)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 339905217437993) (.leaf
  76269538996780)) (.node (.leaf 33218094712600) (.empty))) (.node (.node (.leaf 69427588827366)
  (.empty)) (.node (.leaf 46952644613236) (.empty)))) (.node (.node (.node (.leaf 411870310081948)
  (.leaf 65466643260874)) (.node (.leaf 19102449090001) (.empty))) (.node (.node (.leaf
  164503624736498) (.empty)) (.node (.leaf 43118177552895) (.empty))))) (.node (.node (.node
  (.node (.leaf 15111708736167) (.leaf 95302920428846)) (.node (.leaf 6449541216956) (.empty)))
  (.node (.node (.leaf 17830303297223) (.empty)) (.node (.leaf 32537649262818) (.empty)))) (.node
  (.node (.node (.leaf 11531590964803) (.leaf 881868194520135)) (.node (.leaf 902143216204180)
  (.empty))) (.node (.node (.leaf 58012481420161) (.empty)) (.node (.leaf 115805348102290)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 103181259989380) (.leaf 26957343929873))
  (.node (.leaf 81098401322620) (.empty))) (.node (.node (.leaf 22355033452720) (.empty)) (.node
  (.leaf 172504106887297) (.empty)))) (.node (.node (.node (.leaf 31451303821235) (.leaf
  120605634343697)) (.node (.leaf 383598264832228) (.empty))) (.node (.node (.leaf
  146123525094527) (.empty)) (.node (.leaf 39657027602810) (.empty))))) (.node (.node (.node
  (.node (.leaf 200937839719950) (.leaf 71172267930908)) (.node (.leaf 25382253719706) (.empty)))
  (.node (.node (.leaf 33268441089896) (.empty)) (.node (.leaf 41035395681034) (.empty)))) (.node
  (.node (.node (.leaf 11024628030713) (.empty)) (.node (.leaf 80717552833726) (.empty))) (.node
  (.node (.leaf 32184725847873) (.empty)) (.node (.leaf 338072281342635) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 106498718003425) (.leaf 31203475094958)) (.node (.leaf
  80113941397323) (.empty))) (.node (.node (.leaf 220783189455730) (.empty)) (.node (.leaf
  20815154254084) (.empty)))) (.node (.node (.node (.leaf 13270175589837) (.leaf 365493726387610))
  (.node (.leaf 12497249080402) (.empty))) (.node (.node (.leaf 1366706873667353) (.empty)) (.node
  (.leaf 150099896991842) (.empty))))) (.node (.node (.node (.node (.leaf 76818034031510) (.leaf
  877885432154430)) (.node (.leaf 13132924487443) (.empty))) (.node (.node (.leaf 27896457871089)
  (.empty)) (.node (.leaf 48599980402411) (.empty)))) (.node (.node (.node (.leaf 31688552756127)
  (.empty)) (.node (.leaf 156653066712178) (.empty))) (.node (.node (.leaf 12930562026522)
  (.empty)) (.node (.leaf 53473409844862) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  24517900788755) (.leaf 70891887517318)) (.node (.leaf 29979215840781) (.empty))) (.node (.node
  (.leaf 286177919265874) (.empty)) (.node (.leaf 149612326775804) (.empty)))) (.node (.node
  (.node (.leaf 42954275506387) (.leaf 253576587245125)) (.node (.leaf 72905108733734) (.empty)))
  (.node (.node (.leaf 97829422140014) (.empty)) (.node (.leaf 178946077929468) (.empty)))))
  (.node (.node (.node (.node (.leaf 203045339852250) (.leaf 224369598963102)) (.node (.leaf
  14972152294755) (.empty))) (.node (.node (.leaf 60484058952428) (.empty)) (.node (.leaf
  49520684665613) (.empty)))) (.node (.node (.node (.leaf 158832285297025) (.empty)) (.node (.leaf
  15868229690624) (.empty))) (.node (.node (.leaf 95566452415383) (.empty)) (.node (.leaf
  30691518568157) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  81588294213918) (.leaf 25637921891064)) (.node (.leaf 25005347593211) (.empty))) (.node (.node
  (.leaf 18177881904254) (.empty)) (.node (.leaf 34159799557508) (.empty)))) (.node (.node (.node
  (.leaf 109220387011231) (.leaf 60225828723102)) (.node (.leaf 20786350481286) (.empty))) (.node
  (.node (.leaf 457205535582370) (.empty)) (.node (.leaf 32683968522046) (.empty))))) (.node
  (.node (.node (.node (.leaf 109153688882004) (.leaf 1254563653637034)) (.node (.leaf
  29405605710376) (.empty))) (.node (.node (.leaf 22780994239720) (.empty)) (.node (.leaf
  45750522325571) (.empty)))) (.node (.node (.node (.leaf 40295113301117) (.leaf
  1131918705874132)) (.node (.leaf 29657551489390) (.empty))) (.node (.node (.leaf
  122427102192169) (.empty)) (.node (.leaf 136427956880469) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 21063636359554) (.leaf 59993587063390)) (.node (.leaf 131153344061836)
  (.empty))) (.node (.node (.leaf 96881919812415) (.empty)) (.node (.leaf 45039927798533)
  (.empty)))) (.node (.node (.node (.leaf 30390469631173) (.leaf 461958169378158)) (.node (.leaf
  36847228745334) (.empty))) (.node (.node (.leaf 752546466094053) (.empty)) (.node (.leaf
  87306220758159) (.empty))))) (.node (.node (.node (.node (.leaf 128207655691161) (.leaf
  94996138777896)) (.node (.leaf 11580511269569) (.empty))) (.node (.node (.leaf 84738138416983)
  (.empty)) (.node (.leaf 41678805731101) (.empty)))) (.node (.node (.node (.leaf 19670938971850)
  (.empty)) (.node (.leaf 8982973018017) (.empty))) (.node (.node (.leaf 109997050528598)
  (.empty)) (.node (.leaf 155461867593598) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 68168714417092) (.leaf 23019128606184)) (.node (.leaf 46100818867382) (.empty)))
  (.node (.node (.leaf 123173817487372) (.empty)) (.node (.leaf 1181360360207962) (.empty))))
  (.node (.node (.node (.leaf 30803928426919) (.leaf 50748226062802)) (.node (.leaf 9898266924668)
  (.empty))) (.node (.node (.leaf 354614142695198) (.empty)) (.node (.leaf 68257950266533)
  (.empty))))) (.node (.node (.node (.node (.leaf 26766930989205) (.leaf 250729733193784)) (.node
  (.leaf 13138363080187) (.empty))) (.node (.node (.leaf 19206220644625) (.empty)) (.node (.leaf
  217239607318605) (.empty)))) (.node (.node (.node (.leaf 47318758852086) (.empty)) (.node (.leaf
  44965836986228) (.empty))) (.node (.node (.leaf 19552915532959) (.empty)) (.node (.leaf
  85782079598223) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 27545562688507) (.leaf
  118438289325255)) (.node (.leaf 30852368439413) (.empty))) (.node (.node (.leaf 25971435358335)
  (.empty)) (.node (.leaf 1211442119243803) (.empty)))) (.node (.node (.node (.leaf
  124839052612506) (.leaf 96253068348976)) (.node (.leaf 33890656823135) (.empty))) (.node (.node
  (.leaf 27122365660229) (.empty)) (.node (.leaf 37939747088284) (.empty))))) (.node (.node (.node
  (.node (.leaf 20707796063292) (.leaf 206305762546517)) (.node (.leaf 15178470063108) (.empty)))
  (.node (.node (.leaf 103034257120923) (.empty)) (.node (.leaf 57474691863566) (.empty)))) (.node
  (.node (.node (.leaf 40235589138443) (.empty)) (.node (.leaf 40361184762321) (.empty))) (.node
  (.node (.leaf 100340477587617) (.empty)) (.node (.leaf 28414321560737) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 116897294312940) (.leaf 298749077660563))
  (.node (.leaf 29429967709405) (.empty))) (.node (.node (.leaf 75813307906641) (.empty)) (.node
  (.leaf 25696886505098) (.empty)))) (.node (.node (.node (.leaf 274580779588526) (.leaf
  29558722132955)) (.node (.leaf 12249682639960) (.empty))) (.node (.node (.leaf 108652475942107)
  (.empty)) (.node (.leaf 48728723369453) (.empty))))) (.node (.node (.node (.node (.leaf
  20603966198083) (.leaf 95769363338262)) (.node (.leaf 13886069640247) (.empty))) (.node (.node
  (.leaf 116736111356430) (.empty)) (.node (.leaf 63060472208841) (.empty)))) (.node (.node (.node
  (.leaf 131753330059582) (.leaf 13340635153230660)) (.node (.leaf 44355062511462) (.empty)))
  (.node (.node (.leaf 38908627444406) (.empty)) (.node (.leaf 39019717129238) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 133247256701197) (.leaf 92347276805546)) (.node (.leaf
  19269990892567) (.empty))) (.node (.node (.leaf 26492687438119) (.empty)) (.node (.leaf
  66511222011512) (.empty)))) (.node (.node (.node (.leaf 68440388708657) (.leaf 196780474254501))
  (.node (.leaf 26278144048784) (.empty))) (.node (.node (.leaf 89405003164911) (.empty)) (.node
  (.leaf 546246392533318) (.empty))))) (.node (.node (.node (.node (.leaf 36352596822609) (.leaf
  142069373225981)) (.node (.leaf 11057264552206) (.empty))) (.node (.node (.leaf 239648938074746)
  (.empty)) (.node (.leaf 50718899785072) (.empty)))) (.node (.node (.node (.leaf 37876191873577)
  (.empty)) (.node (.leaf 47831955988477) (.empty))) (.node (.node (.leaf 41170312184696)
  (.empty)) (.node (.leaf 175246563367429) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 192302316017359) (.leaf 32136132151572)) (.node (.leaf 178910243157409) (.empty)))
  (.node (.node (.leaf 88895630667470) (.empty)) (.node (.leaf 28657255268980) (.empty)))) (.node
  (.node (.node (.leaf 10301391404348) (.leaf 133895124599634)) (.node (.leaf 49460985621404)
  (.empty))) (.node (.node (.leaf 457924668547830) (.empty)) (.node (.leaf 108989257663324)
  (.empty))))) (.node (.node (.node (.node (.leaf 48645966438523) (.leaf 32171137561463)) (.node
  (.leaf 65815931703622) (.empty))) (.node (.node (.leaf 94200681954330) (.empty)) (.node (.leaf
  211870866663137) (.empty)))) (.node (.node (.node (.leaf 10314139368488) (.empty)) (.node (.leaf
  21292221064900) (.empty))) (.node (.node (.leaf 11353830451588) (.empty)) (.node (.leaf
  24409021269252) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 186399238294406) (.leaf
  46880738961238)) (.node (.leaf 150556594338532) (.empty))) (.node (.node (.leaf 370068035167254)
  (.empty)) (.node (.leaf 122969985382095) (.empty)))) (.node (.node (.node (.leaf 46769227567650)
  (.leaf 347757907766941)) (.node (.leaf 19149516721002) (.empty))) (.node (.node (.leaf
  127871174152287) (.empty)) (.node (.leaf 323980156634996) (.empty))))) (.node (.node (.node
  (.node (.leaf 33248901932702) (.leaf 98236686859176)) (.node (.leaf 1868485065341530) (.empty)))
  (.node (.node (.leaf 39198955084871) (.empty)) (.node (.leaf 27095514782923) (.empty)))) (.node
  (.node (.node (.leaf 14841563194388) (.empty)) (.node (.leaf 15562259191338) (.empty))) (.node
  (.node (.leaf 31452396342337) (.empty)) (.node (.leaf 23277016629730) (.empty)))))))))

/-- Certificate definition `mergedSub01_7`. -/
def mergedSub01_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 287144231434716) (.leaf
  42692479175174)) (.node (.leaf 174410686219482) (.empty))) (.node (.node (.leaf 136368339344170)
  (.empty)) (.node (.leaf 41534021653504) (.empty)))) (.node (.node (.node (.leaf 232212760545096)
  (.leaf 79109361561262)) (.node (.leaf 12579133560884) (.empty))) (.node (.node (.leaf
  67246285709903) (.empty)) (.node (.leaf 34997097075400) (.empty))))) (.node (.node (.node (.node
  (.leaf 67610626111901) (.leaf 523892794650398)) (.node (.leaf 10951593216242) (.empty))) (.node
  (.node (.leaf 108042316171151) (.empty)) (.node (.leaf 229331079654139) (.empty)))) (.node
  (.node (.node (.leaf 88232582079027) (.leaf 608411871425515)) (.node (.leaf 14385675100254)
  (.empty))) (.node (.node (.leaf 115893777405281) (.empty)) (.node (.leaf 33570757182030)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 69496039069762) (.leaf 121984941312829))
  (.node (.leaf 348795862724109) (.empty))) (.node (.node (.leaf 41653267573296) (.empty)) (.node
  (.leaf 106540405563601) (.empty)))) (.node (.node (.node (.leaf 18787780742888) (.leaf
  242479663652922)) (.node (.leaf 20912406561392) (.empty))) (.node (.node (.leaf 204900238822416)
  (.empty)) (.node (.leaf 102110570119643) (.empty))))) (.node (.node (.node (.node (.leaf
  20731828475045) (.leaf 1673128498399613)) (.node (.leaf 7943915167914) (.empty))) (.node (.node
  (.leaf 16676059727195) (.empty)) (.node (.leaf 37812186175992) (.empty)))) (.node (.node (.node
  (.leaf 1558330444543833) (.empty)) (.node (.leaf 16138474415288) (.empty))) (.node (.node (.leaf
  34183433895836) (.empty)) (.node (.leaf 46864565199800) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 75850638290591) (.leaf 26580173158110)) (.node (.leaf
  64406051978393) (.empty))) (.node (.node (.leaf 131014709731812) (.empty)) (.node (.leaf
  26617118950895) (.empty)))) (.node (.node (.node (.leaf 26695281199364) (.leaf 26740428110483))
  (.node (.leaf 37483928259915) (.empty))) (.node (.node (.leaf 164618358778540) (.empty)) (.node
  (.leaf 260140710333734) (.empty))))) (.node (.node (.node (.node (.leaf 52998839085502) (.leaf
  101609407274155)) (.node (.leaf 28407516858705) (.empty))) (.node (.node (.leaf 24076804732173)
  (.empty)) (.node (.leaf 123385239852015) (.empty)))) (.node (.node (.node (.leaf 79724448437893)
  (.empty)) (.node (.leaf 61441860954940) (.empty))) (.node (.node (.leaf 15407769086445)
  (.empty)) (.node (.leaf 75044056210538) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  42667514339199) (.leaf 24712140016838)) (.node (.leaf 14823558035891) (.empty))) (.node (.node
  (.leaf 40300207813863) (.empty)) (.node (.leaf 1464655365659107) (.empty)))) (.node (.node
  (.node (.leaf 31495265729615) (.leaf 299398596092118)) (.node (.leaf 96145722381666) (.empty)))
  (.node (.node (.leaf 70426559201187) (.empty)) (.node (.leaf 166275628497539) (.empty)))))
  (.node (.node (.node (.node (.leaf 22828154309118) (.leaf 201891137524798)) (.node (.leaf
  289585531367693) (.empty))) (.node (.node (.leaf 88855882911121) (.empty)) (.node (.leaf
  33654231299669) (.empty)))) (.node (.node (.node (.leaf 88464227962912) (.empty)) (.node (.leaf
  28244452402412) (.empty))) (.node (.node (.leaf 73646998516880) (.empty)) (.node (.leaf
  27268817563379) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  534133872711855) (.leaf 34498355621433)) (.node (.leaf 20350654728136) (.empty))) (.node (.node
  (.leaf 67457929317251) (.empty)) (.node (.leaf 39091139009785) (.empty)))) (.node (.node (.node
  (.leaf 44170721841002) (.leaf 91373115527042)) (.node (.leaf 31523842390214) (.empty))) (.node
  (.node (.leaf 188700718116627) (.empty)) (.node (.leaf 201634902120606) (.empty))))) (.node
  (.node (.node (.node (.leaf 112423245409694) (.leaf 99920030464226)) (.node (.leaf
  52701192373459) (.empty))) (.node (.node (.leaf 73489838891885) (.empty)) (.node (.leaf
  153915391264615) (.empty)))) (.node (.node (.node (.leaf 17109921108959) (.leaf
  532331122943950)) (.node (.leaf 20882856962364) (.empty))) (.node (.node (.leaf 22456770575551)
  (.empty)) (.node (.leaf 369399637469488) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  151804700909086) (.leaf 38273444875100)) (.node (.leaf 116122801575917) (.empty))) (.node (.node
  (.leaf 62405403610980) (.empty)) (.node (.leaf 72392157877019) (.empty)))) (.node (.node (.node
  (.leaf 45718736430328) (.leaf 406544829489714)) (.node (.leaf 398587459370112) (.empty))) (.node
  (.node (.leaf 64813886478882) (.empty)) (.node (.leaf 43737258592176) (.empty))))) (.node (.node
  (.node (.node (.leaf 53074920341531) (.leaf 93867437637618)) (.node (.leaf 13614787817303)
  (.empty))) (.node (.node (.leaf 72196844606553) (.empty)) (.node (.leaf 438313258553379)
  (.empty)))) (.node (.node (.node (.leaf 10406731613273) (.empty)) (.node (.leaf 10668087898710)
  (.empty))) (.node (.node (.leaf 12501206676287) (.empty)) (.node (.leaf 43226465961637)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 116092916472367) (.leaf
  107878001575175)) (.node (.leaf 73955665677321) (.empty))) (.node (.node (.leaf 143325023144906)
  (.empty)) (.node (.leaf 19209038419950) (.empty)))) (.node (.node (.node (.leaf 31972206042886)
  (.leaf 60335616578537)) (.node (.leaf 34915611196100) (.empty))) (.node (.node (.leaf
  781770934966981) (.empty)) (.node (.leaf 35671803308495) (.empty))))) (.node (.node (.node
  (.node (.leaf 128898312170883) (.leaf 41811250796275)) (.node (.leaf 13216995722457) (.empty)))
  (.node (.node (.leaf 36390419371807) (.empty)) (.node (.leaf 53930730124887) (.empty)))) (.node
  (.node (.node (.leaf 9327656501233) (.empty)) (.node (.leaf 59815863542914) (.empty))) (.node
  (.node (.leaf 173087708076282) (.empty)) (.node (.leaf 74734786463703) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 39294303569132) (.leaf 69210066011105)) (.node (.leaf
  13224605609377) (.empty))) (.node (.node (.leaf 43931846608149) (.empty)) (.node (.leaf
  84318690932827) (.empty)))) (.node (.node (.node (.leaf 42589725212993) (.leaf 139371644134092))
  (.node (.leaf 39282105648911) (.empty))) (.node (.node (.leaf 397776942169180) (.empty)) (.node
  (.leaf 368090704674681) (.empty))))) (.node (.node (.node (.node (.leaf 110471882137335) (.leaf
  66484959839122)) (.node (.leaf 27993828076640) (.empty))) (.node (.node (.leaf 426964396935137)
  (.empty)) (.node (.leaf 30518181602829) (.empty)))) (.node (.node (.node (.leaf 21809457202212)
  (.empty)) (.node (.leaf 22337121980258) (.empty))) (.node (.node (.leaf 26398061537754)
  (.empty)) (.node (.leaf 20839375556056) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 370407068870287) (.leaf 43200503572868)) (.node (.leaf
  112412346581304) (.empty))) (.node (.node (.leaf 73093806723411) (.empty)) (.node (.leaf
  93508204720439) (.empty)))) (.node (.node (.node (.leaf 119316468673048) (.leaf 76811482436771))
  (.node (.leaf 33052070165572) (.empty))) (.node (.node (.leaf 79144460712179) (.empty)) (.node
  (.leaf 25890429799046) (.empty))))) (.node (.node (.node (.node (.leaf 18434456909001) (.leaf
  576709525106776)) (.node (.leaf 39540024217182) (.empty))) (.node (.node (.leaf 25137804364580)
  (.empty)) (.node (.leaf 105332206047663) (.empty)))) (.node (.node (.node (.leaf 7236306223905)
  (.leaf 310486215391364)) (.node (.leaf 17518093576644) (.empty))) (.node (.node (.leaf
  242594821900981) (.empty)) (.node (.leaf 66271603126947) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 26675668850702) (.leaf 46969670902948)) (.node (.leaf 367515751703635)
  (.empty))) (.node (.node (.leaf 45428351694182) (.empty)) (.node (.leaf 62106087219539)
  (.empty)))) (.node (.node (.node (.leaf 18105490394298) (.leaf 119870623738640)) (.node (.leaf
  36281992552717) (.empty))) (.node (.node (.leaf 120437949344143) (.empty)) (.node (.leaf
  18251059883530) (.empty))))) (.node (.node (.node (.node (.leaf 28835450865408) (.leaf
  343636003446950)) (.node (.leaf 14313813271803) (.empty))) (.node (.node (.leaf 48896571858261)
  (.empty)) (.node (.leaf 67624194695648) (.empty)))) (.node (.node (.node (.leaf 38151417025456)
  (.empty)) (.node (.leaf 50696625329817) (.empty))) (.node (.node (.leaf 30621355439750)
  (.empty)) (.node (.leaf 100716081765133) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 57286735104318) (.leaf 347611562366492)) (.node (.leaf 59944117710867) (.empty)))
  (.node (.node (.leaf 70526356265278) (.empty)) (.node (.leaf 33678195549799) (.empty)))) (.node
  (.node (.node (.leaf 876218409413513) (.leaf 49371381218761)) (.node (.leaf 13671901021335)
  (.empty))) (.node (.node (.leaf 368268706315506) (.empty)) (.node (.leaf 59814965119420)
  (.empty))))) (.node (.node (.node (.node (.leaf 304898793533886) (.leaf 40851065669235)) (.node
  (.leaf 6831478333742) (.empty))) (.node (.node (.leaf 33860828200076) (.empty)) (.node (.leaf
  50846845484417) (.empty)))) (.node (.node (.node (.leaf 16611720897921) (.empty)) (.node (.leaf
  165509838263268) (.empty))) (.node (.node (.leaf 17400669212998) (.empty)) (.node (.leaf
  170478487805210) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 75853933372350) (.leaf
  81718926850014)) (.node (.leaf 53407132849280) (.empty))) (.node (.node (.leaf 23056589175676)
  (.empty)) (.node (.leaf 182626065383443) (.empty)))) (.node (.node (.node (.leaf 67477755934840)
  (.leaf 82789772220440)) (.node (.leaf 42498776912293) (.empty))) (.node (.node (.leaf
  101081002437844) (.empty)) (.node (.leaf 2161344383797530) (.empty))))) (.node (.node (.node
  (.node (.leaf 96741703988246) (.leaf 257094808932591)) (.node (.leaf 11070905098110) (.empty)))
  (.node (.node (.leaf 234872846348938) (.empty)) (.node (.leaf 39458999964447) (.empty)))) (.node
  (.node (.node (.leaf 15618877669480) (.empty)) (.node (.leaf 52148167085960) (.empty))) (.node
  (.node (.leaf 24864604007431) (.empty)) (.node (.leaf 61189300686169) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 111494392485235) (.leaf 27006128038408)) (.node
  (.leaf 31425904447087) (.empty))) (.node (.node (.leaf 124400782080290) (.empty)) (.node (.leaf
  18307938489330) (.empty)))) (.node (.node (.node (.leaf 19196026914483) (.leaf 238908923834894))
  (.node (.leaf 19611665126282) (.empty))) (.node (.node (.leaf 560688643690904) (.empty)) (.node
  (.leaf 579754397438756) (.empty))))) (.node (.node (.node (.node (.leaf 56687449753258) (.leaf
  342026274224903)) (.node (.leaf 122722976793437) (.empty))) (.node (.node (.leaf
  113966828175358) (.empty)) (.node (.leaf 41362355046020) (.empty)))) (.node (.node (.node (.leaf
  12964594438738) (.empty)) (.node (.leaf 20388785419990) (.empty))) (.node (.node (.leaf
  14482620183672) (.empty)) (.node (.leaf 34592155096252) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 54756025709247) (.leaf 19835257165045)) (.node (.leaf 13345763988934)
  (.empty))) (.node (.node (.leaf 1816896407126271) (.empty)) (.node (.leaf 64538266361642)
  (.empty)))) (.node (.node (.node (.leaf 20459918324301) (.leaf 13799328138464276)) (.node (.leaf
  49647849631661) (.empty))) (.node (.node (.leaf 39184139059677) (.empty)) (.node (.leaf
  152313155701847) (.empty))))) (.node (.node (.node (.node (.leaf 32096416623938) (.leaf
  245053986981242)) (.node (.leaf 40883808298803) (.empty))) (.node (.node (.leaf 456281159122386)
  (.empty)) (.node (.leaf 109446956293697) (.empty)))) (.node (.node (.node (.leaf 19539143125107)
  (.empty)) (.node (.leaf 40053979946762) (.empty))) (.node (.node (.leaf 45978510006696)
  (.empty)) (.node (.leaf 36056353555334) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 59570748996562) (.leaf 27703126964456)) (.node (.leaf 85693901805454) (.empty))) (.node
  (.node (.leaf 47473549661026) (.empty)) (.node (.leaf 742401187299438) (.empty)))) (.node (.node
  (.node (.leaf 19459049004670) (.leaf 312322043814256)) (.node (.leaf 44017859929821) (.empty)))
  (.node (.node (.leaf 72644397141837) (.empty)) (.node (.leaf 73270672446425) (.empty))))) (.node
  (.node (.node (.node (.leaf 104603083231948) (.leaf 36449302304523)) (.node (.leaf
  111506650523361) (.empty))) (.node (.node (.leaf 17982374718187) (.empty)) (.node (.leaf
  54560144156668) (.empty)))) (.node (.node (.node (.leaf 34747182317355) (.empty)) (.node (.leaf
  197125734996208) (.empty))) (.node (.node (.leaf 28206171788276) (.empty)) (.node (.leaf
  91946326389136) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 85632265127809) (.leaf
  72609923034369)) (.node (.leaf 27985676665286) (.empty))) (.node (.node (.leaf 72314351309306)
  (.empty)) (.node (.leaf 156322073240672) (.empty)))) (.node (.node (.node (.leaf 50573880163480)
  (.leaf 718366917556855)) (.node (.leaf 27020376752816) (.empty))) (.node (.node (.leaf
  127699611688546) (.empty)) (.node (.leaf 152700608066036) (.empty))))) (.node (.node (.node
  (.node (.leaf 39042731958848) (.leaf 61851443600528)) (.node (.leaf 21310654409601) (.empty)))
  (.node (.node (.leaf 42320335011953) (.empty)) (.node (.leaf 40013952763415) (.empty)))) (.node
  (.node (.node (.leaf 9719414118112) (.empty)) (.node (.leaf 54772425618164) (.empty))) (.node
  (.node (.leaf 113858032834021) (.empty)) (.node (.leaf 38918007913859) (.empty)))))))))

/-- Certificate definition `mergedTree01`. -/
def mergedTree01 : NatTree :=
  .node
    (.node (.node mergedSub01_0 mergedSub01_1) (.node mergedSub01_2 mergedSub01_3))
    (.node (.node mergedSub01_4 mergedSub01_5) (.node mergedSub01_6 mergedSub01_7))

theorem mergedTree01_def :
    mergedTree01 =
      .node
        (.node (.node mergedSub01_0 mergedSub01_1) (.node mergedSub01_2 mergedSub01_3))
        (.node (.node mergedSub01_4 mergedSub01_5) (.node mergedSub01_6 mergedSub01_7)) := rfl

end Papers.arxiv_2110_07264
