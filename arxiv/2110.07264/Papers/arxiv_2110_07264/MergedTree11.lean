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
# Merged incoming-weight quadrant 11 for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `mergedSub11_0`. -/
def mergedSub11_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1518641556996812) (.leaf
  20359541136500)) (.node (.leaf 100267618647132) (.empty))) (.node (.node (.leaf 62791503146666)
  (.empty)) (.node (.leaf 39179877136066) (.empty)))) (.node (.node (.node (.leaf 35052874824027)
  (.leaf 100882143643330)) (.node (.leaf 40619271617191) (.empty))) (.node (.node (.leaf
  100327642153510) (.empty)) (.node (.leaf 81889858710084) (.empty))))) (.node (.node (.node
  (.node (.leaf 30941632138192) (.leaf 670906197786058)) (.node (.leaf 32779085690156) (.empty)))
  (.node (.node (.leaf 135483117537542) (.empty)) (.node (.leaf 97232690944763) (.empty)))) (.node
  (.node (.node (.leaf 214419714850203) (.leaf 382155395934763)) (.node (.leaf 7009672221086)
  (.empty))) (.node (.node (.leaf 47906605427067) (.empty)) (.node (.leaf 133879240223920)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 53612388993428) (.leaf 80012303625938))
  (.node (.leaf 331896624401663) (.empty))) (.node (.node (.leaf 327949827642604) (.empty)) (.node
  (.leaf 70441558625422) (.empty)))) (.node (.node (.node (.leaf 16900586634348) (.leaf
  575927156360917)) (.node (.leaf 19943171514014) (.empty))) (.node (.node (.leaf 86411248176459)
  (.empty)) (.node (.leaf 48367512227136) (.empty))))) (.node (.node (.node (.node (.leaf
  41473682261810) (.leaf 244301467963637)) (.node (.leaf 31376205744492) (.empty))) (.node (.node
  (.leaf 13495894501406) (.empty)) (.node (.leaf 200902989633163) (.empty)))) (.node (.node (.node
  (.leaf 116817865092791) (.empty)) (.node (.leaf 20167849798283) (.empty))) (.node (.node (.leaf
  32932022321032) (.empty)) (.node (.leaf 83232426367871) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 90635738479918) (.leaf 12811333780530)) (.node (.leaf
  16819896089267) (.empty))) (.node (.node (.leaf 137990263120399) (.empty)) (.node (.leaf
  26410107549268) (.empty)))) (.node (.node (.node (.leaf 15788235795335) (.leaf 47860171676595))
  (.node (.leaf 60550390144091) (.empty))) (.node (.node (.leaf 316697506796142) (.empty)) (.node
  (.leaf 434460698393988) (.empty))))) (.node (.node (.node (.node (.leaf 64563376342727) (.leaf
  142908947799540)) (.node (.leaf 154394559673799) (.empty))) (.node (.node (.leaf 93193095271794)
  (.empty)) (.node (.leaf 43218596378904) (.empty)))) (.node (.node (.node (.leaf 12528835248556)
  (.empty)) (.node (.leaf 23295360484290) (.empty))) (.node (.node (.leaf 21770422251262)
  (.empty)) (.node (.leaf 35641743781699) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  59277485574976) (.leaf 73383427852416)) (.node (.leaf 42208785753858) (.empty))) (.node (.node
  (.leaf 82641000655336) (.empty)) (.node (.leaf 130842512112460) (.empty)))) (.node (.node (.node
  (.leaf 12845884662870) (.leaf 404641900491573)) (.node (.leaf 591054050973161) (.empty))) (.node
  (.node (.leaf 30787162717710) (.empty)) (.node (.leaf 138230664246300) (.empty))))) (.node
  (.node (.node (.node (.leaf 60616634405014) (.leaf 91956084991218)) (.node (.leaf
  38680932972130) (.empty))) (.node (.node (.leaf 268633047368806) (.empty)) (.node (.leaf
  90962552030539) (.empty)))) (.node (.node (.node (.leaf 23473767605131) (.empty)) (.node (.leaf
  31610723609818) (.empty))) (.node (.node (.leaf 70152949231932) (.empty)) (.node (.leaf
  16445663971694) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  401794604201040) (.leaf 149548526955169)) (.node (.leaf 16675865034390) (.empty))) (.node (.node
  (.leaf 59888797580561) (.empty)) (.node (.leaf 27611463508503) (.empty)))) (.node (.node (.node
  (.leaf 269803603565130) (.leaf 65217621973689)) (.node (.leaf 32029218357594) (.empty))) (.node
  (.node (.leaf 39983432716051) (.empty)) (.node (.leaf 244200278448781) (.empty))))) (.node
  (.node (.node (.node (.leaf 32815854485998) (.leaf 160961005955161)) (.node (.leaf
  14086183118528) (.empty))) (.node (.node (.leaf 32963884299460) (.empty)) (.node (.leaf
  856006882284129) (.empty)))) (.node (.node (.node (.leaf 10330214027761) (.leaf
  237579540342617)) (.node (.leaf 25496117958638) (.empty))) (.node (.node (.leaf 146078925578967)
  (.empty)) (.node (.leaf 148366010840784) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  310781897412660) (.leaf 41921001724023)) (.node (.leaf 43781668772762) (.empty))) (.node (.node
  (.leaf 49314880614432) (.empty)) (.node (.leaf 95898975647134) (.empty)))) (.node (.node (.node
  (.leaf 30033871672807) (.leaf 302968625028634)) (.node (.leaf 41246842305996) (.empty))) (.node
  (.node (.leaf 269747718121872) (.empty)) (.node (.leaf 71726339652539) (.empty))))) (.node
  (.node (.node (.node (.leaf 28823679614136) (.leaf 393230982835551)) (.node (.leaf
  27591254741096) (.empty))) (.node (.node (.leaf 21583070785788) (.empty)) (.node (.leaf
  97960095970912) (.empty)))) (.node (.node (.node (.leaf 40742787508217) (.empty)) (.node (.leaf
  25250531766183) (.empty))) (.node (.node (.leaf 19698207147784) (.empty)) (.node (.leaf
  55588254629474) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 35864875166480)
  (.leaf 283676941330230)) (.node (.leaf 138984512875522) (.empty))) (.node (.node (.leaf
  135706800408105) (.empty)) (.node (.leaf 33695585931475) (.empty)))) (.node (.node (.node (.leaf
  64411346567377) (.leaf 32449694160353)) (.node (.leaf 13118236776178) (.empty))) (.node (.node
  (.leaf 3189096670071921) (.empty)) (.node (.leaf 50456113839108) (.empty))))) (.node (.node
  (.node (.node (.leaf 43242369238308) (.leaf 76979865270522)) (.node (.leaf 14521241950643)
  (.empty))) (.node (.node (.leaf 43557403479335) (.empty)) (.node (.leaf 34307091922855)
  (.empty)))) (.node (.node (.node (.leaf 19373282265989) (.empty)) (.node (.leaf 223224306232562)
  (.empty))) (.node (.node (.leaf 89141521004472) (.empty)) (.node (.leaf 53970280999683)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 17126351324899) (.leaf 23855310045408))
  (.node (.leaf 13454643946530) (.empty))) (.node (.node (.leaf 18711479439604) (.empty)) (.node
  (.leaf 90424264675811) (.empty)))) (.node (.node (.node (.leaf 59329434753369) (.leaf
  118558312926551)) (.node (.leaf 46330855751227) (.empty))) (.node (.node (.leaf
  2810232837330082) (.empty)) (.node (.leaf 184470296734402) (.empty))))) (.node (.node (.node
  (.node (.leaf 83790548333244) (.leaf 141126900839381)) (.node (.leaf 23766287673551) (.empty)))
  (.node (.node (.leaf 101803933005034) (.empty)) (.node (.leaf 48631167764505) (.empty)))) (.node
  (.node (.node (.leaf 24320827314778) (.empty)) (.node (.leaf 64021315932488) (.empty))) (.node
  (.node (.leaf 63098560556632) (.empty)) (.node (.leaf 68872923269933) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 224517044492202) (.leaf 11822486879651))
  (.node (.leaf 867183952254940) (.empty))) (.node (.node (.leaf 26384962069469) (.empty)) (.node
  (.leaf 19355522928351) (.empty)))) (.node (.node (.node (.leaf 96534376066715) (.leaf
  73393354025028)) (.node (.leaf 17682012673596) (.empty))) (.node (.node (.leaf 36104601230893)
  (.empty)) (.node (.leaf 24664624138781) (.empty))))) (.node (.node (.node (.node (.leaf
  28414009526233) (.leaf 499517171242821)) (.node (.leaf 62564624362495) (.empty))) (.node (.node
  (.leaf 33760692801461) (.empty)) (.node (.leaf 170326126566556) (.empty)))) (.node (.node (.node
  (.leaf 15080404394726) (.leaf 904809016250610)) (.node (.leaf 41750945349380) (.empty))) (.node
  (.node (.leaf 100285657094520) (.empty)) (.node (.leaf 65688872829688) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 27250287524108) (.leaf 21835209887132)) (.node (.leaf
  301966760752848) (.empty))) (.node (.node (.leaf 72989486750382) (.empty)) (.node (.leaf
  141495797527718) (.empty)))) (.node (.node (.node (.leaf 9582155206278) (.leaf 341985875818990))
  (.node (.leaf 10414488814176) (.empty))) (.node (.node (.leaf 144068230068369) (.empty)) (.node
  (.leaf 35608218719125) (.empty))))) (.node (.node (.node (.node (.leaf 58008011523112) (.leaf
  556615430365722)) (.node (.leaf 27823531854923) (.empty))) (.node (.node (.leaf 19936252143252)
  (.empty)) (.node (.leaf 79964372803081) (.empty)))) (.node (.node (.node (.leaf 45437283823636)
  (.empty)) (.node (.leaf 22432919940059) (.empty))) (.node (.node (.leaf 35728763972734)
  (.empty)) (.node (.leaf 33332661220616) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 174922223976549) (.leaf 58916249424685)) (.node (.leaf 39513069636161) (.empty))) (.node
  (.node (.leaf 230985546578009) (.empty)) (.node (.leaf 64801661285773) (.empty)))) (.node (.node
  (.node (.leaf 184511881367425) (.leaf 42063289411614)) (.node (.leaf 30441433996924) (.empty)))
  (.node (.node (.leaf 186213780506396) (.empty)) (.node (.leaf 167847790333735) (.empty)))))
  (.node (.node (.node (.node (.leaf 105406487818240) (.leaf 171713291421552)) (.node (.leaf
  12993670015231) (.empty))) (.node (.node (.leaf 17466360099882) (.empty)) (.node (.leaf
  49447888889930) (.empty)))) (.node (.node (.node (.leaf 103364231423117) (.empty)) (.node (.leaf
  94526285430019) (.empty))) (.node (.node (.leaf 10067483394241) (.empty)) (.node (.leaf
  96663188941590) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 23125283728872) (.leaf
  25781926689225)) (.node (.leaf 14409051917572) (.empty))) (.node (.node (.leaf 110496178665944)
  (.empty)) (.node (.leaf 1607525243265273) (.empty)))) (.node (.node (.node (.leaf
  42954404675779) (.leaf 261723912241519)) (.node (.leaf 48892335138040) (.empty))) (.node (.node
  (.leaf 85190832213483) (.empty)) (.node (.leaf 304393148233161) (.empty))))) (.node (.node
  (.node (.node (.leaf 211127521463648) (.leaf 296120957519374)) (.node (.leaf 19942022099884)
  (.empty))) (.node (.node (.leaf 82303849486114) (.empty)) (.node (.leaf 38812752135659)
  (.empty)))) (.node (.node (.node (.leaf 20931703950860) (.empty)) (.node (.leaf 26645761278192)
  (.empty))) (.node (.node (.leaf 49633281038723) (.empty)) (.node (.leaf 382565384445996)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 136254513178431) (.leaf
  25278714768295)) (.node (.leaf 20696864538668) (.empty))) (.node (.node (.leaf 97422363147840)
  (.empty)) (.node (.leaf 30875172224846) (.empty)))) (.node (.node (.node (.leaf 95483970440544)
  (.leaf 430120081664016)) (.node (.leaf 25901170819448) (.empty))) (.node (.node (.leaf
  332855354654134) (.empty)) (.node (.leaf 79268545840325) (.empty))))) (.node (.node (.node
  (.node (.leaf 98602376919104) (.leaf 137491281573643)) (.node (.leaf 48301353228631) (.empty)))
  (.node (.node (.leaf 154775732283242) (.empty)) (.node (.leaf 25780927997216) (.empty)))) (.node
  (.node (.node (.leaf 11051335012650) (.leaf 2682164107246853)) (.node (.leaf 12702159527282)
  (.empty))) (.node (.node (.leaf 23570091474682) (.empty)) (.node (.leaf 88684308049078)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 322552834984013) (.leaf 20899755217848))
  (.node (.leaf 46761014798855) (.empty))) (.node (.node (.leaf 221755860143079) (.empty)) (.node
  (.leaf 71843542896225) (.empty)))) (.node (.node (.node (.leaf 54952581212739) (.leaf
  1535082429696623)) (.node (.leaf 91430589207635) (.empty))) (.node (.node (.leaf 51661614173648)
  (.empty)) (.node (.leaf 100739771812585) (.empty))))) (.node (.node (.node (.node (.leaf
  18239211692532) (.leaf 84991342059574)) (.node (.leaf 13022756852377) (.empty))) (.node (.node
  (.leaf 2006921140271686) (.empty)) (.node (.leaf 40198560282303) (.empty)))) (.node (.node
  (.node (.leaf 15737338763302) (.empty)) (.node (.leaf 20831684915075) (.empty))) (.node (.node
  (.leaf 20026144499517) (.empty)) (.node (.leaf 39960545038599) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 42952020345841) (.leaf 117275458789202)) (.node (.leaf
  46820973790406) (.empty))) (.node (.node (.leaf 54666537450570) (.empty)) (.node (.leaf
  116900994462708) (.empty)))) (.node (.node (.node (.leaf 35858038258152) (.leaf 55525138220506))
  (.node (.leaf 114847001526068) (.empty))) (.node (.node (.leaf 146440824273739) (.empty)) (.node
  (.leaf 58122284364179) (.empty))))) (.node (.node (.node (.node (.leaf 140073088131340) (.leaf
  39600170277781)) (.node (.leaf 18727382556795) (.empty))) (.node (.node (.leaf 19757646587780)
  (.empty)) (.node (.leaf 69265224890283) (.empty)))) (.node (.node (.node (.leaf 25010407718117)
  (.empty)) (.node (.leaf 139801470655527) (.empty))) (.node (.node (.leaf 42299813037366)
  (.empty)) (.node (.leaf 93149744865056) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  118957272289741) (.leaf 162042855031426)) (.node (.leaf 23997416895172) (.empty))) (.node (.node
  (.leaf 45897780949954) (.empty)) (.node (.leaf 92359061498619) (.empty)))) (.node (.node (.node
  (.leaf 36074230736733) (.leaf 168166225589153)) (.node (.leaf 17066163603283) (.empty))) (.node
  (.node (.leaf 118331070453386) (.empty)) (.node (.leaf 1701757660587932) (.empty))))) (.node
  (.node (.node (.node (.leaf 37595878999965) (.leaf 41916197346208)) (.node (.leaf
  30247850851390) (.empty))) (.node (.node (.leaf 60982199274624) (.empty)) (.node (.leaf
  15985139066385) (.empty)))) (.node (.node (.node (.leaf 24940944233160) (.empty)) (.node (.leaf
  236304465794591) (.empty))) (.node (.node (.leaf 29703700064364) (.empty)) (.node (.leaf
  21883803710740) (.empty)))))))))

/-- Certificate definition `mergedSub11_1`. -/
def mergedSub11_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 284614259601438) (.leaf
  17144312557845)) (.node (.leaf 29752358711483) (.empty))) (.node (.node (.leaf 33720258043176)
  (.empty)) (.node (.leaf 21648270576393) (.empty)))) (.node (.node (.node (.leaf 52477222914487)
  (.leaf 229408923771369)) (.node (.leaf 56228030437607) (.empty))) (.node (.node (.leaf
  135875026339907) (.empty)) (.node (.leaf 13564586127959) (.empty))))) (.node (.node (.node
  (.node (.leaf 32607451379388) (.leaf 185406480271944)) (.node (.leaf 28493332494265) (.empty)))
  (.node (.node (.leaf 83266668782395) (.empty)) (.node (.leaf 72815683897769) (.empty)))) (.node
  (.node (.node (.leaf 12455971682865) (.leaf 2786602326626838)) (.node (.leaf 35695475808852)
  (.empty))) (.node (.node (.leaf 150300577344755) (.empty)) (.node (.leaf 118641050168617)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 42693354086358) (.leaf 63395757713922))
  (.node (.leaf 734335453206214) (.empty))) (.node (.node (.leaf 36559119910317) (.empty)) (.node
  (.leaf 30963729694020) (.empty)))) (.node (.node (.node (.leaf 25555376515424) (.leaf
  325398027874720)) (.node (.leaf 40785033274137) (.empty))) (.node (.node (.leaf 393951055050018)
  (.empty)) (.node (.leaf 81586632443035) (.empty))))) (.node (.node (.node (.node (.leaf
  49672750738020) (.leaf 51912102238687)) (.node (.leaf 18505716967326) (.empty))) (.node (.node
  (.leaf 350286538828447) (.empty)) (.node (.leaf 70105686824088) (.empty)))) (.node (.node (.node
  (.leaf 35512514953611) (.empty)) (.node (.leaf 25424377824655) (.empty))) (.node (.node (.leaf
  26190666699738) (.empty)) (.node (.leaf 53182653368576) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 59435926240166) (.leaf 25055429796851)) (.node (.leaf
  96824263781229) (.empty))) (.node (.node (.leaf 649377554594832) (.empty)) (.node (.leaf
  122997196555725) (.empty)))) (.node (.node (.node (.leaf 52094010335347) (.leaf 55481383441250))
  (.node (.leaf 34758744513289) (.empty))) (.node (.node (.leaf 103084879737556) (.empty)) (.node
  (.leaf 111903525500574) (.empty))))) (.node (.node (.node (.node (.leaf 22007465972359) (.leaf
  112391720808059)) (.node (.leaf 11049618500975) (.empty))) (.node (.node (.leaf 12239749425713)
  (.empty)) (.node (.leaf 1403843596137353) (.empty)))) (.node (.node (.node (.leaf
  32194217081092) (.empty)) (.node (.leaf 25862342484628) (.empty))) (.node (.node (.leaf
  18665466149246) (.empty)) (.node (.leaf 25744487312379) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 97095936920485) (.leaf 53303363325236)) (.node (.leaf 63947312773899)
  (.empty))) (.node (.node (.leaf 34001053863202) (.empty)) (.node (.leaf 877222955179572)
  (.empty)))) (.node (.node (.node (.leaf 37493672111674) (.leaf 96474053976136)) (.node (.leaf
  11680567755376) (.empty))) (.node (.node (.leaf 36963073188538) (.empty)) (.node (.leaf
  117661142440069) (.empty))))) (.node (.node (.node (.node (.leaf 35511548235027) (.leaf
  404175656941176)) (.node (.leaf 17342300931613) (.empty))) (.node (.node (.leaf 56155964429667)
  (.empty)) (.node (.leaf 53808883969566) (.empty)))) (.node (.node (.node (.leaf 80245735683915)
  (.empty)) (.node (.leaf 40810256893495) (.empty))) (.node (.node (.leaf 56364778910290)
  (.empty)) (.node (.leaf 21353101813266) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 222930407190500) (.leaf 124371385794430)) (.node (.leaf 14948435881274)
  (.empty))) (.node (.node (.leaf 58533937119678) (.empty)) (.node (.leaf 102151306338016)
  (.empty)))) (.node (.node (.node (.leaf 194955002230208) (.leaf 24537325001888)) (.node (.leaf
  8720740373770) (.empty))) (.node (.node (.leaf 113164577035120) (.empty)) (.node (.leaf
  30985903924066) (.empty))))) (.node (.node (.node (.node (.leaf 41273384246809) (.leaf
  409117430997999)) (.node (.leaf 16793670498758) (.empty))) (.node (.node (.leaf 32294494378024)
  (.empty)) (.node (.leaf 36173927603736) (.empty)))) (.node (.node (.node (.leaf 141542776010068)
  (.leaf 1920276190991902)) (.node (.leaf 37506037416556) (.empty))) (.node (.node (.leaf
  58903556982350) (.empty)) (.node (.leaf 163208447916048) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 41138226150046) (.leaf 206172412763383)) (.node (.leaf 32548723269811)
  (.empty))) (.node (.node (.leaf 25767579053578) (.empty)) (.node (.leaf 100533303188652)
  (.empty)))) (.node (.node (.node (.leaf 118950753855500) (.leaf 308369328424934)) (.node (.leaf
  81904930789313) (.empty))) (.node (.node (.leaf 114149413782154) (.empty)) (.node (.leaf
  47554614009711) (.empty))))) (.node (.node (.node (.node (.leaf 183041209956308) (.leaf
  104444943717169)) (.node (.leaf 14776374086066) (.empty))) (.node (.node (.leaf 36582240894360)
  (.empty)) (.node (.leaf 28003868985078) (.empty)))) (.node (.node (.node (.leaf 13933794674468)
  (.empty)) (.node (.leaf 18116977544192) (.empty))) (.node (.node (.leaf 29260732156636)
  (.empty)) (.node (.leaf 2419732763252818) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 94787743174231) (.leaf 29289747641792)) (.node (.leaf 47975590476201) (.empty)))
  (.node (.node (.leaf 190559263516382) (.empty)) (.node (.leaf 45363193841075) (.empty)))) (.node
  (.node (.node (.leaf 30020335840190) (.leaf 95472705165200)) (.node (.leaf 15184322279346)
  (.empty))) (.node (.node (.leaf 2865587765403638) (.empty)) (.node (.leaf 124289706864880)
  (.empty))))) (.node (.node (.node (.node (.leaf 89545913163451) (.leaf 57314950228356)) (.node
  (.leaf 151760000999204) (.empty))) (.node (.node (.leaf 23401895619805) (.empty)) (.node (.leaf
  46375784214525) (.empty)))) (.node (.node (.node (.leaf 7325899113408) (.empty)) (.node (.leaf
  35367110674370) (.empty))) (.node (.node (.leaf 11406990355212) (.empty)) (.node (.leaf
  35212245280879) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 76037211140189) (.leaf
  34980415045679)) (.node (.leaf 60077738317240) (.empty))) (.node (.node (.leaf 205953796293330)
  (.empty)) (.node (.leaf 91295200465337) (.empty)))) (.node (.node (.node (.leaf 21241795916550)
  (.leaf 296560429380273)) (.node (.leaf 166924975452554) (.empty))) (.node (.node (.leaf
  56996273135254) (.empty)) (.node (.leaf 96400867927710) (.empty))))) (.node (.node (.node (.node
  (.leaf 67976469542401) (.leaf 126629204242992)) (.node (.leaf 116840601609553) (.empty))) (.node
  (.node (.leaf 182178794339002) (.empty)) (.node (.leaf 61673136689553) (.empty)))) (.node (.node
  (.node (.leaf 17633940739932) (.empty)) (.node (.leaf 29594622442630) (.empty))) (.node (.node
  (.leaf 45515304231034) (.empty)) (.node (.leaf 18234078932914) (.empty))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 127082767014599) (.leaf 96675645317197)) (.node
  (.leaf 25640717283268) (.empty))) (.node (.node (.leaf 34249918926536) (.empty)) (.node (.leaf
  274976858896336) (.empty)))) (.node (.node (.node (.leaf 93318877232261) (.leaf 31859774245146))
  (.node (.leaf 16792585697716) (.empty))) (.node (.node (.leaf 49303781116964) (.empty)) (.node
  (.leaf 30262110476464) (.empty))))) (.node (.node (.node (.node (.leaf 47909636769585) (.leaf
  353188912537470)) (.node (.leaf 12676880270078) (.empty))) (.node (.node (.leaf 16763406116505)
  (.empty)) (.node (.leaf 29525259596618) (.empty)))) (.node (.node (.node (.leaf 13344896543376)
  (.leaf 166307764366913)) (.node (.leaf 78321104379586) (.empty))) (.node (.node (.leaf
  353462624932606) (.empty)) (.node (.leaf 172520180591820) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 24810818056260) (.leaf 50195860439158)) (.node (.leaf 48636182594086)
  (.empty))) (.node (.node (.leaf 81043834482745) (.empty)) (.node (.leaf 106684787381651)
  (.empty)))) (.node (.node (.node (.leaf 32555581499206) (.leaf 103384887108988)) (.node (.leaf
  449148248531568) (.empty))) (.node (.node (.leaf 167424354515097) (.empty)) (.node (.leaf
  29067107490572) (.empty))))) (.node (.node (.node (.node (.leaf 113279122209696) (.leaf
  133824012142724)) (.node (.leaf 22647536095552) (.empty))) (.node (.node (.leaf 15818996049824)
  (.empty)) (.node (.leaf 97037675605351) (.empty)))) (.node (.node (.node (.leaf 11724591598367)
  (.empty)) (.node (.leaf 52253078602655) (.empty))) (.node (.node (.leaf 68288851295022)
  (.empty)) (.node (.leaf 141587019892744) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 78004395744514) (.leaf 91745121182477)) (.node (.leaf 51835780746924) (.empty)))
  (.node (.node (.leaf 1089332835147849) (.empty)) (.node (.leaf 56796895240764) (.empty))))
  (.node (.node (.node (.leaf 31574760959912) (.leaf 695001666094755)) (.node (.leaf
  5896721779974) (.empty))) (.node (.node (.leaf 269847243336805) (.empty)) (.node (.leaf
  51300261511980) (.empty))))) (.node (.node (.node (.node (.leaf 54749520907733) (.leaf
  239026947504472)) (.node (.leaf 23375141845619) (.empty))) (.node (.node (.leaf 20079684745726)
  (.empty)) (.node (.leaf 166960813229830) (.empty)))) (.node (.node (.node (.leaf 18982404427255)
  (.empty)) (.node (.leaf 58939166874475) (.empty))) (.node (.node (.leaf 62206037775216)
  (.empty)) (.node (.leaf 65264037247779) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  24614037365992) (.leaf 195535546482569)) (.node (.leaf 34556775747063) (.empty))) (.node (.node
  (.leaf 122868406927278) (.empty)) (.node (.leaf 681501421742404) (.empty)))) (.node (.node
  (.node (.leaf 259592053461666) (.leaf 115216729592277)) (.node (.leaf 25864597782435) (.empty)))
  (.node (.node (.leaf 49377961891870) (.empty)) (.node (.leaf 63295847347334) (.empty))))) (.node
  (.node (.node (.node (.leaf 40978333715603) (.leaf 902673315451793)) (.node (.leaf
  16149120008714) (.empty))) (.node (.node (.leaf 121398680758243) (.empty)) (.node (.leaf
  47824548450004) (.empty)))) (.node (.node (.node (.leaf 87222230989032) (.empty)) (.node (.leaf
  46277788780860) (.empty))) (.node (.node (.leaf 131911481749103) (.empty)) (.node (.leaf
  12950741615483) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  66626654606106) (.leaf 25244286002365)) (.node (.leaf 477493629263182) (.empty))) (.node (.node
  (.leaf 62581234778830) (.empty)) (.node (.leaf 27096449090114) (.empty)))) (.node (.node (.node
  (.leaf 21971382990420) (.leaf 33831790907546)) (.node (.leaf 18743397999138) (.empty))) (.node
  (.node (.leaf 305681250637522) (.empty)) (.node (.leaf 196282464309840) (.empty))))) (.node
  (.node (.node (.node (.leaf 20728899851286) (.leaf 158456607156414)) (.node (.leaf
  14741215496181) (.empty))) (.node (.node (.leaf 146620172267921) (.empty)) (.node (.leaf
  28228684324396) (.empty)))) (.node (.node (.node (.leaf 25143594988321) (.empty)) (.node (.leaf
  52026269985074) (.empty))) (.node (.node (.leaf 174868267962626) (.empty)) (.node (.leaf
  31109439672224) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 63236910539626) (.leaf
  43243325835224)) (.node (.leaf 37165168809575) (.empty))) (.node (.node (.leaf 47883778929745)
  (.empty)) (.node (.leaf 109833002775092) (.empty)))) (.node (.node (.node (.leaf 54170155908497)
  (.leaf 389715203192710)) (.node (.leaf 47428302434222) (.empty))) (.node (.node (.leaf
  77791595213601) (.empty)) (.node (.leaf 231679386401738) (.empty))))) (.node (.node (.node
  (.node (.leaf 19504620346234) (.leaf 362326234370056)) (.node (.leaf 18219255274095) (.empty)))
  (.node (.node (.leaf 96732287880709) (.empty)) (.node (.leaf 27397661809718) (.empty)))) (.node
  (.node (.node (.leaf 50503698515862) (.empty)) (.node (.leaf 37980604750033) (.empty))) (.node
  (.node (.leaf 68710692050013) (.empty)) (.node (.leaf 22553305256527) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 2183515420279407) (.leaf 12707056330206)) (.node
  (.leaf 44353051686977) (.empty))) (.node (.node (.leaf 35802884424876) (.empty)) (.node (.leaf
  25918994714806) (.empty)))) (.node (.node (.node (.leaf 15861810560316) (.leaf 135346742469040))
  (.node (.leaf 35876865859882) (.empty))) (.node (.node (.leaf 254623454907775) (.empty)) (.node
  (.leaf 2779160824315270) (.empty))))) (.node (.node (.node (.node (.leaf 267328185148163) (.leaf
  73229607848466)) (.node (.leaf 41678634163672) (.empty))) (.node (.node (.leaf 74157511931569)
  (.empty)) (.node (.leaf 96577671082505) (.empty)))) (.node (.node (.node (.leaf 27437491680029)
  (.empty)) (.node (.leaf 29882295438325) (.empty))) (.node (.node (.leaf 32520945077394)
  (.empty)) (.node (.leaf 54755351268869) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  158136678225678) (.leaf 113469661126155)) (.node (.leaf 18975593906966) (.empty))) (.node (.node
  (.leaf 501056712981632) (.empty)) (.node (.leaf 273556555091446) (.empty)))) (.node (.node
  (.node (.leaf 14668757634920) (.leaf 438374280791540)) (.node (.leaf 15050844558981) (.empty)))
  (.node (.node (.leaf 48490935191780) (.empty)) (.node (.leaf 1489095032416912) (.empty)))))
  (.node (.node (.node (.node (.leaf 175671692481003) (.leaf 111326196754470)) (.node (.leaf
  127772282193354) (.empty))) (.node (.node (.leaf 85746166066862) (.empty)) (.node (.leaf
  123748433435063) (.empty)))) (.node (.node (.node (.leaf 19821966489661) (.empty)) (.node (.leaf
  23838900618094) (.empty))) (.node (.node (.leaf 21561109096913) (.empty)) (.node (.leaf
  40404333328104) (.empty)))))))))

/-- Certificate definition `mergedSub11_2`. -/
def mergedSub11_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 321406321427923) (.leaf
  31936710207536)) (.node (.leaf 28959999113968) (.empty))) (.node (.node (.leaf 15749031483406)
  (.empty)) (.node (.leaf 182115741310895) (.empty)))) (.node (.node (.node (.leaf 39525280618793)
  (.leaf 183353258179200)) (.node (.leaf 37076834318169) (.empty))) (.node (.node (.leaf
  37765098074147) (.empty)) (.node (.leaf 35159319379184) (.empty))))) (.node (.node (.node (.node
  (.leaf 40800315131159) (.leaf 50311440635372)) (.node (.leaf 71313510519114) (.empty))) (.node
  (.node (.leaf 39142377051341) (.empty)) (.node (.leaf 59623828979874) (.empty)))) (.node (.node
  (.node (.leaf 31550000520086) (.leaf 264112975348481)) (.node (.leaf 75651639325557) (.empty)))
  (.node (.node (.leaf 102844055811099) (.empty)) (.node (.leaf 286910475623411) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 75146229333166) (.leaf 33200818922984)) (.node (.leaf
  197152744986194) (.empty))) (.node (.node (.leaf 44773097752391) (.empty)) (.node (.leaf
  44737665344484) (.empty)))) (.node (.node (.node (.leaf 33094738076289) (.leaf 638867248686718))
  (.node (.leaf 61256551502149) (.empty))) (.node (.node (.leaf 172002199583749) (.empty)) (.node
  (.leaf 36620800402722) (.empty))))) (.node (.node (.node (.node (.leaf 35319192564596) (.leaf
  58595890768249)) (.node (.leaf 13451212105444) (.empty))) (.node (.node (.leaf 18738192625620)
  (.empty)) (.node (.leaf 184349861476840) (.empty)))) (.node (.node (.node (.leaf 10360476540344)
  (.empty)) (.node (.leaf 80203056878056) (.empty))) (.node (.node (.leaf 40954756041117)
  (.empty)) (.node (.leaf 66246403459464) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 68333176955344) (.leaf 11068531089632)) (.node (.leaf 20453198808692) (.empty))) (.node
  (.node (.leaf 10843109807110524) (.empty)) (.node (.leaf 19652152904154) (.empty)))) (.node
  (.node (.node (.leaf 28931274016940) (.leaf 1901747221931819)) (.node (.leaf 10431052937906)
  (.empty))) (.node (.node (.leaf 143437898095542) (.empty)) (.node (.leaf 159529126641828)
  (.empty))))) (.node (.node (.node (.node (.leaf 52120505180290) (.leaf 127889887563918)) (.node
  (.leaf 78769167711373) (.empty))) (.node (.node (.leaf 155691936845937) (.empty)) (.node (.leaf
  214748333693729) (.empty)))) (.node (.node (.node (.leaf 31499897941258) (.empty)) (.node (.leaf
  31933695561235) (.empty))) (.node (.node (.leaf 74559619236842) (.empty)) (.node (.leaf
  38630297836000) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 98996217760589) (.leaf
  57162346260761)) (.node (.leaf 85147017020096) (.empty))) (.node (.node (.leaf 335067327105081)
  (.empty)) (.node (.leaf 132646922488203) (.empty)))) (.node (.node (.node (.leaf 23523633357693)
  (.leaf 1134883212756372)) (.node (.leaf 17130401151328) (.empty))) (.node (.node (.leaf
  20870209712476) (.empty)) (.node (.leaf 177183541648860) (.empty))))) (.node (.node (.node
  (.node (.leaf 14607452494889) (.leaf 1578346131122020)) (.node (.leaf 20818346458888) (.empty)))
  (.node (.node (.leaf 279789281751012) (.empty)) (.node (.leaf 126761656717271) (.empty))))
  (.node (.node (.node (.leaf 37689571444151) (.empty)) (.node (.leaf 13383423985064) (.empty)))
  (.node (.node (.leaf 52580498682276) (.empty)) (.node (.leaf 63649508696880) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 109864360111310) (.leaf 33185620486438))
  (.node (.leaf 254055472163666) (.empty))) (.node (.node (.leaf 50627592124944) (.empty)) (.node
  (.leaf 46372513847178) (.empty)))) (.node (.node (.node (.leaf 97073634287004) (.leaf
  37698163078710)) (.node (.leaf 12424622540066) (.empty))) (.node (.node (.leaf 37933550885979)
  (.empty)) (.node (.leaf 18480354240116) (.empty))))) (.node (.node (.node (.node (.leaf
  19546981582508) (.leaf 408112035849766)) (.node (.leaf 10187312619333) (.empty))) (.node (.node
  (.leaf 54542646371578) (.empty)) (.node (.leaf 168684052462634) (.empty)))) (.node (.node (.node
  (.leaf 25953068011494) (.leaf 1506100186972111)) (.node (.leaf 64040293339760) (.empty))) (.node
  (.node (.leaf 46599547860811) (.empty)) (.node (.leaf 92185183533451) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 51502075536885) (.leaf 116754786066049)) (.node (.leaf
  103266903232182) (.empty))) (.node (.node (.leaf 29248094179295) (.empty)) (.node (.leaf
  166486814837952) (.empty)))) (.node (.node (.node (.leaf 10568741853676) (.leaf
  125759346392395)) (.node (.leaf 42075753152029) (.empty))) (.node (.node (.leaf 180777451346281)
  (.empty)) (.node (.leaf 25911417572145) (.empty))))) (.node (.node (.node (.node (.leaf
  38717767141408) (.leaf 226461934201125)) (.node (.leaf 42217695158208) (.empty))) (.node (.node
  (.leaf 81171033307958) (.empty)) (.node (.leaf 17077801705519) (.empty)))) (.node (.node (.node
  (.leaf 24322209760152) (.empty)) (.node (.leaf 24852317522347) (.empty))) (.node (.node (.leaf
  122213845603229) (.empty)) (.node (.leaf 116179381059418) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 104415977504172) (.leaf 115564275974487)) (.node (.leaf
  95348135399651) (.empty))) (.node (.node (.leaf 51087375417686) (.empty)) (.node (.leaf
  33861949883639) (.empty)))) (.node (.node (.node (.leaf 28889684712340) (.leaf 52784577115083))
  (.node (.leaf 19812562814590) (.empty))) (.node (.node (.leaf 879862395212538) (.empty)) (.node
  (.leaf 993479971162553) (.empty))))) (.node (.node (.node (.node (.leaf 229066137130202) (.leaf
  125756851163072)) (.node (.leaf 6573811740823) (.empty))) (.node (.node (.leaf 39848872734963)
  (.empty)) (.node (.leaf 42756665109341) (.empty)))) (.node (.node (.node (.leaf 13591230579121)
  (.empty)) (.node (.leaf 128005365106962) (.empty))) (.node (.node (.leaf 9626163924880)
  (.empty)) (.node (.leaf 113906204049698) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  129255752976047) (.leaf 24637318712018)) (.node (.leaf 19445067729947) (.empty))) (.node (.node
  (.leaf 39204117776293) (.empty)) (.node (.leaf 105439117380070) (.empty)))) (.node (.node (.node
  (.leaf 53440170555073) (.leaf 226680043997640)) (.node (.leaf 115227184423684) (.empty))) (.node
  (.node (.leaf 74402501089747) (.empty)) (.node (.leaf 1478494159499430) (.empty))))) (.node
  (.node (.node (.node (.leaf 582561601189050) (.leaf 58684941168774)) (.node (.leaf
  26506972991278) (.empty))) (.node (.node (.leaf 88137922944530) (.empty)) (.node (.leaf
  30440811709542) (.empty)))) (.node (.node (.node (.leaf 18123751599384) (.empty)) (.node (.leaf
  16905900144702) (.empty))) (.node (.node (.leaf 58283608721541) (.empty)) (.node (.leaf
  104506014652137) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  189137388316695) (.leaf 162927725369640)) (.node (.leaf 127902072740550) (.empty))) (.node
  (.node (.leaf 27312509442040) (.empty)) (.node (.leaf 134166347376610) (.empty)))) (.node (.node
  (.node (.leaf 114166584317352) (.leaf 65301297766324)) (.node (.leaf 23791879810396) (.empty)))
  (.node (.node (.leaf 55354273303254) (.empty)) (.node (.leaf 106695665914511) (.empty)))))
  (.node (.node (.node (.node (.leaf 19329501475540) (.leaf 7240685450730876)) (.node (.leaf
  9278093991657) (.empty))) (.node (.node (.leaf 14757565868696) (.empty)) (.node (.leaf
  36531979039929) (.empty)))) (.node (.node (.node (.leaf 449544774113355) (.leaf
  408972754788289)) (.node (.leaf 13281245625946) (.empty))) (.node (.node (.leaf 138306704789946)
  (.empty)) (.node (.leaf 82242163776628) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  50827512414168) (.leaf 194677556497593)) (.node (.leaf 52419447607038) (.empty))) (.node (.node
  (.leaf 76294469303596) (.empty)) (.node (.leaf 211785674297692) (.empty)))) (.node (.node (.node
  (.leaf 94505828910016) (.leaf 212435201927602)) (.node (.leaf 15822475304407) (.empty))) (.node
  (.node (.leaf 204996727591537) (.empty)) (.node (.leaf 19863867326742) (.empty))))) (.node
  (.node (.node (.node (.leaf 127675266527556) (.leaf 272164987734340)) (.node (.leaf
  9376510083443) (.empty))) (.node (.node (.leaf 56585030815424) (.empty)) (.node (.leaf
  71212645356248) (.empty)))) (.node (.node (.node (.leaf 162097965461779) (.empty)) (.node (.leaf
  27625891407799) (.empty))) (.node (.node (.leaf 83173827976974) (.empty)) (.node (.leaf
  147088810942490) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  113444969963630) (.leaf 26767312304098)) (.node (.leaf 32332341389107) (.empty))) (.node (.node
  (.leaf 78789076395191) (.empty)) (.node (.leaf 153399647654605) (.empty)))) (.node (.node (.node
  (.leaf 26205464311153) (.leaf 99279145946866)) (.node (.leaf 65797078343475) (.empty))) (.node
  (.node (.leaf 609015033722501) (.empty)) (.node (.leaf 112081662746397) (.empty))))) (.node
  (.node (.node (.node (.leaf 40904944249206) (.leaf 71381301749542)) (.node (.leaf
  105107752475436) (.empty))) (.node (.node (.leaf 31006577204112) (.empty)) (.node (.leaf
  46894803883576) (.empty)))) (.node (.node (.node (.leaf 38269845026186) (.empty)) (.node (.leaf
  62986521811680) (.empty))) (.node (.node (.leaf 26439236493912) (.empty)) (.node (.leaf
  27544531839360) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 31399094504602) (.leaf
  29947735228425)) (.node (.leaf 21585065476143) (.empty))) (.node (.node (.leaf 53046992937985)
  (.empty)) (.node (.leaf 432326008221761) (.empty)))) (.node (.node (.node (.leaf
  113510643557332) (.leaf 212380788260203)) (.node (.leaf 77605780219880) (.empty))) (.node (.node
  (.leaf 38257647738059) (.empty)) (.node (.leaf 128997571794844) (.empty))))) (.node (.node
  (.node (.node (.leaf 13121743638076) (.leaf 75677372989638)) (.node (.leaf 63032868964282)
  (.empty))) (.node (.node (.leaf 101000077955211) (.empty)) (.node (.leaf 60159638787884)
  (.empty)))) (.node (.node (.node (.leaf 27124275892414) (.empty)) (.node (.leaf 19784423850340)
  (.empty))) (.node (.node (.leaf 127476154924190) (.empty)) (.node (.leaf 18219960691987)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 229926399257876) (.leaf
  42317845161509)) (.node (.leaf 95645858752569) (.empty))) (.node (.node (.leaf 101473581599691)
  (.empty)) (.node (.leaf 19588671813701) (.empty)))) (.node (.node (.node (.leaf 117173347323667)
  (.leaf 79407564754680)) (.node (.leaf 46196064419373) (.empty))) (.node (.node (.leaf
  155880010519576) (.empty)) (.node (.leaf 61274604384695) (.empty))))) (.node (.node (.node
  (.node (.leaf 46695693419440) (.leaf 132623057815256)) (.node (.leaf 23784137567598) (.empty)))
  (.node (.node (.leaf 40557801043569) (.empty)) (.node (.leaf 431060578077034) (.empty)))) (.node
  (.node (.node (.leaf 17941352173048) (.leaf 1888645943158320)) (.node (.leaf 19297086680251)
  (.empty))) (.node (.node (.leaf 13774122247541) (.empty)) (.node (.leaf 28971342370918)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 575200269998747) (.leaf 23835681587563))
  (.node (.leaf 63856167559404) (.empty))) (.node (.node (.leaf 123827694168760) (.empty)) (.node
  (.leaf 244318391412170) (.empty)))) (.node (.node (.node (.leaf 18293582072001) (.leaf
  113845186416061)) (.node (.leaf 44531793143934) (.empty))) (.node (.node (.leaf 28444322706621)
  (.empty)) (.node (.leaf 158131488563842) (.empty))))) (.node (.node (.node (.node (.leaf
  15260426469435) (.leaf 141343722735838)) (.node (.leaf 17486655183119) (.empty))) (.node (.node
  (.leaf 194652370922637) (.empty)) (.node (.leaf 163739431172931) (.empty)))) (.node (.node
  (.node (.leaf 32113514950163) (.empty)) (.node (.leaf 57122059764315) (.empty))) (.node (.node
  (.leaf 11907212331804) (.empty)) (.node (.leaf 93040342203587) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 92068368037579) (.leaf 27327595927931)) (.node (.leaf
  52671032727681) (.empty))) (.node (.node (.leaf 39005915651957) (.empty)) (.node (.leaf
  36200896502767) (.empty)))) (.node (.node (.node (.leaf 28649622670500) (.leaf 108211320103683))
  (.node (.leaf 80220599649480) (.empty))) (.node (.node (.leaf 2093231961262727) (.empty)) (.node
  (.leaf 76989741170323) (.empty))))) (.node (.node (.node (.node (.leaf 191495415313340) (.leaf
  49778477014176)) (.node (.leaf 11066299178215) (.empty))) (.node (.node (.leaf 114953108523722)
  (.empty)) (.node (.leaf 89573008499629) (.empty)))) (.node (.node (.node (.leaf 10582866408238)
  (.empty)) (.node (.leaf 32586121773000) (.empty))) (.node (.node (.leaf 20902880212767)
  (.empty)) (.node (.leaf 50132247264126) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  60309438709236) (.leaf 39128886712949)) (.node (.leaf 18246020858411) (.empty))) (.node (.node
  (.leaf 204585659725510) (.empty)) (.node (.leaf 179504913744155) (.empty)))) (.node (.node
  (.node (.leaf 25401379213184) (.leaf 209433947992474)) (.node (.leaf 22345293335706) (.empty)))
  (.node (.node (.leaf 890659143021837) (.empty)) (.node (.leaf 482535058239906) (.empty)))))
  (.node (.node (.node (.node (.leaf 149625136969543) (.leaf 80074873485720)) (.node (.leaf
  113333203010708) (.empty))) (.node (.node (.leaf 186360433897859) (.empty)) (.node (.leaf
  13395645366231) (.empty)))) (.node (.node (.node (.leaf 35295116818656) (.empty)) (.node (.leaf
  10550400401244) (.empty))) (.node (.node (.leaf 27245992198176) (.empty)) (.node (.leaf
  36724109168957) (.empty)))))))))

/-- Certificate definition `mergedSub11_3`. -/
def mergedSub11_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1268451065652454) (.leaf
  15542411057695)) (.node (.leaf 53207057198788) (.empty))) (.node (.node (.leaf 40652944588314)
  (.empty)) (.node (.leaf 17746939651793) (.empty)))) (.node (.node (.node (.leaf 59576622609465)
  (.leaf 136644906488625)) (.node (.leaf 34526191190703) (.empty))) (.node (.node (.leaf
  26325065137806) (.empty)) (.node (.leaf 135579925417075) (.empty))))) (.node (.node (.node
  (.node (.leaf 89608338106426) (.leaf 90133134410878)) (.node (.leaf 40005924915614) (.empty)))
  (.node (.node (.leaf 119313677719084) (.empty)) (.node (.leaf 310869461348345) (.empty))))
  (.node (.node (.node (.leaf 15884034548361) (.leaf 621465320757655)) (.node (.leaf
  12912519678434) (.empty))) (.node (.node (.leaf 61678298991033) (.empty)) (.node (.leaf
  69750362552508) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 757206816578170) (.leaf
  36350894625821)) (.node (.leaf 126445009367872) (.empty))) (.node (.node (.leaf 48306772932706)
  (.empty)) (.node (.leaf 60687320905078) (.empty)))) (.node (.node (.node (.leaf 11532875703740)
  (.leaf 327736679806276)) (.node (.leaf 14552115002791) (.empty))) (.node (.node (.leaf
  69362964998436) (.empty)) (.node (.leaf 406843449031400) (.empty))))) (.node (.node (.node
  (.node (.leaf 33132662730780) (.leaf 154157704221783)) (.node (.leaf 26643822440042) (.empty)))
  (.node (.node (.leaf 85923307827618) (.empty)) (.node (.leaf 169413466025860) (.empty)))) (.node
  (.node (.node (.leaf 104951584975559) (.empty)) (.node (.leaf 38200726246817) (.empty))) (.node
  (.node (.leaf 42853607488020) (.empty)) (.node (.leaf 54141166217801) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 70009660399490) (.leaf 86111943079682)) (.node (.leaf
  174430847693307) (.empty))) (.node (.node (.leaf 132110372773323) (.empty)) (.node (.leaf
  81218412344574) (.empty)))) (.node (.node (.node (.leaf 42968954763659) (.leaf 49464191640342))
  (.node (.leaf 10594136629365) (.empty))) (.node (.node (.leaf 113676842285078) (.empty)) (.node
  (.leaf 70345821424919) (.empty))))) (.node (.node (.node (.node (.leaf 33079808867709) (.leaf
  215442896140164)) (.node (.leaf 10537203609869) (.empty))) (.node (.node (.leaf 16157709448868)
  (.empty)) (.node (.leaf 88730031589590) (.empty)))) (.node (.node (.node (.leaf 56799848151534)
  (.empty)) (.node (.leaf 52465141710215) (.empty))) (.node (.node (.leaf 103414641414801)
  (.empty)) (.node (.leaf 19601117547336) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  41312849163870) (.leaf 34192536347592)) (.node (.leaf 28273036766084) (.empty))) (.node (.node
  (.leaf 60802497898168) (.empty)) (.node (.leaf 360301577520469) (.empty)))) (.node (.node (.node
  (.leaf 49758418734183) (.leaf 122626572569230)) (.node (.leaf 16598973661290) (.empty))) (.node
  (.node (.leaf 441823532331641) (.empty)) (.node (.leaf 54400345781502) (.empty))))) (.node
  (.node (.node (.node (.leaf 11502507636861) (.leaf 1003179375065245)) (.node (.leaf
  29474695965734) (.empty))) (.node (.node (.leaf 81777027064911) (.empty)) (.node (.leaf
  65408221018457) (.empty)))) (.node (.node (.node (.leaf 64583791007871) (.empty)) (.node (.leaf
  39310164265283) (.empty))) (.node (.node (.leaf 116944755079582) (.empty)) (.node (.leaf
  95628105864389) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  145088683949591) (.leaf 16146904924243)) (.node (.leaf 55619905390245) (.empty))) (.node (.node
  (.leaf 26718309045496) (.empty)) (.node (.leaf 105431201377286) (.empty)))) (.node (.node (.node
  (.leaf 93819952546908) (.leaf 45395855060609)) (.node (.leaf 101428249815270) (.empty))) (.node
  (.node (.leaf 650082070060660) (.empty)) (.node (.leaf 47816873435815) (.empty))))) (.node
  (.node (.node (.node (.leaf 90100532288233) (.leaf 86472949165190)) (.node (.leaf
  49367014708888) (.empty))) (.node (.node (.leaf 20274372161664) (.empty)) (.node (.leaf
  96970664750591) (.empty)))) (.node (.node (.node (.leaf 22418484426866) (.leaf
  1235472366562920)) (.node (.leaf 160671522142406) (.empty))) (.node (.node (.leaf
  36890114504244) (.empty)) (.node (.leaf 322473943989508) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 37208977867869) (.leaf 15385192427052)) (.node (.leaf 20823475322676)
  (.empty))) (.node (.node (.leaf 18491566279326) (.empty)) (.node (.leaf 46612036362125)
  (.empty)))) (.node (.node (.node (.leaf 20278353506291) (.leaf 229495508116339)) (.node (.leaf
  6848747308317356) (.empty))) (.node (.node (.leaf 60639863769698) (.empty)) (.node (.leaf
  54957612968493) (.empty))))) (.node (.node (.node (.node (.leaf 95960592914318) (.leaf
  84364052334551)) (.node (.leaf 11926558193103) (.empty))) (.node (.node (.leaf 195360151346411)
  (.empty)) (.node (.leaf 47278608608592) (.empty)))) (.node (.node (.node (.leaf 15423665073488)
  (.empty)) (.node (.leaf 16859733199711) (.empty))) (.node (.node (.leaf 34267781092491)
  (.empty)) (.node (.leaf 226924143666026) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 60348526399074) (.leaf 78398737461866)) (.node (.leaf 76112042801854) (.empty)))
  (.node (.node (.leaf 700604581904543) (.empty)) (.node (.leaf 38793035056826) (.empty)))) (.node
  (.node (.node (.leaf 22328045921297) (.leaf 129553290585793)) (.node (.leaf 39335241150008)
  (.empty))) (.node (.node (.leaf 685501145218664) (.empty)) (.node (.leaf 55818342395593)
  (.empty))))) (.node (.node (.node (.node (.leaf 413170471421468) (.leaf 193688574316922)) (.node
  (.leaf 8609509459801) (.empty))) (.node (.node (.leaf 16837934341125) (.empty)) (.node (.leaf
  59855349701619) (.empty)))) (.node (.node (.node (.leaf 56583209062328) (.empty)) (.node (.leaf
  41395672863269) (.empty))) (.node (.node (.leaf 25973483899946) (.empty)) (.node (.leaf
  81012307010813) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 44348867894631) (.leaf
  605696137104664)) (.node (.leaf 20453829840087) (.empty))) (.node (.node (.leaf 138345841339476)
  (.empty)) (.node (.leaf 147279594754434) (.empty)))) (.node (.node (.node (.leaf 45414406109289)
  (.leaf 176272093833299)) (.node (.leaf 42512126689143) (.empty))) (.node (.node (.leaf
  53076590030944) (.empty)) (.node (.leaf 430438742244430) (.empty))))) (.node (.node (.node
  (.node (.leaf 39955100295615) (.leaf 283629449792872)) (.node (.leaf 35052110195439) (.empty)))
  (.node (.node (.leaf 150578038454669) (.empty)) (.node (.leaf 36868870267917) (.empty)))) (.node
  (.node (.node (.leaf 73708744955752) (.empty)) (.node (.leaf 13237848635278) (.empty))) (.node
  (.node (.leaf 38930832897661) (.empty)) (.node (.leaf 15980064279783) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 97608536731846) (.leaf 35206469680763))
  (.node (.leaf 63245474838845) (.empty))) (.node (.node (.leaf 82391829960155) (.empty)) (.node
  (.leaf 43971385041080) (.empty)))) (.node (.node (.node (.leaf 267564983713834) (.leaf
  81630673777855)) (.node (.leaf 30674479464211) (.empty))) (.node (.node (.leaf 186489438480533)
  (.empty)) (.node (.leaf 103247918809791) (.empty))))) (.node (.node (.node (.node (.leaf
  53507727239275) (.leaf 164172589062930)) (.node (.leaf 11430866060939) (.empty))) (.node (.node
  (.leaf 88261380969114) (.empty)) (.node (.leaf 38787920169106) (.empty)))) (.node (.node (.node
  (.leaf 14576811773509) (.leaf 1274424715979017)) (.node (.leaf 8848638648492) (.empty))) (.node
  (.node (.leaf 620893895129572) (.empty)) (.node (.leaf 259960261393266) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 76374328982094) (.leaf 169731652999524)) (.node (.leaf
  63809332536208) (.empty))) (.node (.node (.leaf 33349300669259) (.empty)) (.node (.leaf
  40573053442271) (.empty)))) (.node (.node (.node (.leaf 75593773743475) (.leaf 737257362936712))
  (.node (.leaf 76886612767966) (.empty))) (.node (.node (.leaf 167584858788870) (.empty)) (.node
  (.leaf 56438789260929) (.empty))))) (.node (.node (.node (.node (.leaf 47899329124366) (.leaf
  233333723148141)) (.node (.leaf 20450557099236) (.empty))) (.node (.node (.leaf 300109853037150)
  (.empty)) (.node (.leaf 24039584973064) (.empty)))) (.node (.node (.node (.leaf 17216364159241)
  (.empty)) (.node (.leaf 13592160145961) (.empty))) (.node (.node (.leaf 22270061244274)
  (.empty)) (.node (.leaf 58100066301810) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 80866511323206) (.leaf 237546739725503)) (.node (.leaf 119219101144037) (.empty))) (.node
  (.node (.leaf 47525148107405) (.empty)) (.node (.leaf 159325253317218) (.empty)))) (.node (.node
  (.node (.leaf 96477319629359) (.leaf 55923003353923)) (.node (.leaf 9569819550036) (.empty)))
  (.node (.node (.leaf 160538550029618) (.empty)) (.node (.leaf 32110949053800) (.empty)))))
  (.node (.node (.node (.node (.leaf 41385479757636) (.leaf 108894812482228)) (.node (.leaf
  6849994626548) (.empty))) (.node (.node (.leaf 48978456768390) (.empty)) (.node (.leaf
  187580205598515) (.empty)))) (.node (.node (.node (.leaf 21242428865834) (.empty)) (.node (.leaf
  91924693850680) (.empty))) (.node (.node (.leaf 29641268466537) (.empty)) (.node (.leaf
  41088639896128) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 24639621882516) (.leaf
  133767414651350)) (.node (.leaf 35063584604853) (.empty))) (.node (.node (.leaf 21542347629828)
  (.empty)) (.node (.leaf 899984952796582) (.empty)))) (.node (.node (.node (.leaf
  125832002982058) (.leaf 129181049006131)) (.node (.leaf 31014184848997) (.empty))) (.node (.node
  (.leaf 59163552570347) (.empty)) (.node (.leaf 136570414595652) (.empty))))) (.node (.node
  (.node (.node (.leaf 18747451892523) (.leaf 124041587593374)) (.node (.leaf 17416567335757)
  (.empty))) (.node (.node (.leaf 107804482908984) (.empty)) (.node (.leaf 27227182922614)
  (.empty)))) (.node (.node (.node (.leaf 24053889978262) (.empty)) (.node (.leaf 512610226856902)
  (.empty))) (.node (.node (.leaf 53976389333393) (.empty)) (.node (.leaf 13443072370721)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 110590216543056) (.leaf
  66121344907455)) (.node (.leaf 22170701518480) (.empty))) (.node (.node (.leaf 54029627698183)
  (.empty)) (.node (.leaf 22710239564336) (.empty)))) (.node (.node (.node (.leaf 96596670931264)
  (.leaf 44857573028528)) (.node (.leaf 6657573736002) (.empty))) (.node (.node (.leaf
  536448442737877) (.empty)) (.node (.leaf 781803827274999) (.empty))))) (.node (.node (.node
  (.node (.leaf 38741154591974) (.leaf 194294648179383)) (.node (.leaf 23032051743926) (.empty)))
  (.node (.node (.leaf 36489533136856) (.empty)) (.node (.leaf 107923519815620) (.empty)))) (.node
  (.node (.node (.leaf 29708164077312) (.empty)) (.node (.leaf 41246772126972) (.empty))) (.node
  (.node (.leaf 72960990081333) (.empty)) (.node (.leaf 137125205810981) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 40248844133150) (.leaf 28281414749406)) (.node (.leaf
  17510147524246) (.empty))) (.node (.node (.leaf 177395383670218) (.empty)) (.node (.leaf
  176860184721448) (.empty)))) (.node (.node (.node (.leaf 131448405327462) (.leaf
  1163251776164516)) (.node (.leaf 87644018063937) (.empty))) (.node (.node (.leaf 60411805439287)
  (.empty)) (.node (.leaf 144384629862020) (.empty))))) (.node (.node (.node (.node (.leaf
  298604602516286) (.leaf 150715691369629)) (.node (.leaf 10036741368932) (.empty))) (.node (.node
  (.leaf 93608445772271) (.empty)) (.node (.leaf 30075022193196) (.empty)))) (.node (.node (.node
  (.leaf 30712262859053) (.empty)) (.node (.leaf 28538684829701) (.empty))) (.node (.node (.leaf
  16549248886246) (.empty)) (.node (.leaf 302699518932386) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 187360217820880) (.leaf 14837914920245)) (.node (.leaf
  452900128129206) (.empty))) (.node (.node (.leaf 224462941600896) (.empty)) (.node (.leaf
  68392416698548) (.empty)))) (.node (.node (.node (.leaf 23118839809738) (.leaf 311705628808417))
  (.node (.leaf 25524174765526) (.empty))) (.node (.node (.leaf 188149609614237) (.empty)) (.node
  (.leaf 57340631693043) (.empty))))) (.node (.node (.node (.node (.leaf 33716271646172) (.leaf
  66526464061772)) (.node (.leaf 356542205668758) (.empty))) (.node (.node (.leaf 14013443321162)
  (.empty)) (.node (.leaf 80812555365595) (.empty)))) (.node (.node (.node (.leaf 17583932061214)
  (.empty)) (.node (.leaf 21838415141186) (.empty))) (.node (.node (.leaf 18732187345168)
  (.empty)) (.node (.leaf 60464152166204) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  32067337377740) (.leaf 32787250824521)) (.node (.leaf 88165360280869) (.empty))) (.node (.node
  (.leaf 365794213667272) (.empty)) (.node (.leaf 231980103853325) (.empty)))) (.node (.node
  (.node (.leaf 27900753004332) (.leaf 1106080870369611)) (.node (.leaf 11273383389165) (.empty)))
  (.node (.node (.leaf 30314463359587) (.empty)) (.node (.leaf 89679621812031) (.empty))))) (.node
  (.node (.node (.node (.leaf 30510772809211) (.leaf 109241106113748)) (.node (.leaf
  53187338547196) (.empty))) (.node (.node (.leaf 64486902502969) (.empty)) (.node (.leaf
  40218276467850) (.empty)))) (.node (.node (.node (.leaf 29551624478372) (.empty)) (.node (.leaf
  11273223027239) (.empty))) (.node (.node (.leaf 113961212653015) (.empty)) (.node (.leaf
  52528473288921) (.empty)))))))))

/-- Certificate definition `mergedSub11_4`. -/
def mergedSub11_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 618227684120421) (.leaf
  68437329757574)) (.node (.leaf 215573234813214) (.empty))) (.node (.node (.leaf 28274562096470)
  (.empty)) (.node (.leaf 32182893160774) (.empty)))) (.node (.node (.node (.leaf 18961227791724)
  (.leaf 130877195253510)) (.node (.leaf 44968186659964) (.empty))) (.node (.node (.leaf
  97418566176500) (.empty)) (.node (.leaf 25261178191621) (.empty))))) (.node (.node (.node (.node
  (.leaf 21809301240057) (.leaf 178463413203532)) (.node (.leaf 97991109907636) (.empty))) (.node
  (.node (.leaf 47691819471272) (.empty)) (.node (.leaf 39299892252202) (.empty)))) (.node (.node
  (.node (.leaf 44316567714704) (.leaf 305295014815038)) (.node (.leaf 11731169379546) (.empty)))
  (.node (.node (.leaf 188993891071850) (.empty)) (.node (.leaf 128874572357717) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 67602458143025) (.leaf 44989161696005)) (.node (.leaf
  130087177111080) (.empty))) (.node (.node (.leaf 138066857480430) (.empty)) (.node (.leaf
  63466599088393) (.empty)))) (.node (.node (.node (.leaf 46843226949620) (.leaf
  1148451865129179)) (.node (.leaf 52445993203692) (.empty))) (.node (.node (.leaf 89000686553254)
  (.empty)) (.node (.leaf 39365390462078) (.empty))))) (.node (.node (.node (.node (.leaf
  24349343532184) (.leaf 57723542694085)) (.node (.leaf 15630133517063) (.empty))) (.node (.node
  (.leaf 16141733306607) (.empty)) (.node (.leaf 80953830422421) (.empty)))) (.node (.node (.node
  (.leaf 26062459720780) (.empty)) (.node (.leaf 34501018043843) (.empty))) (.node (.node (.leaf
  176221103732937) (.empty)) (.node (.leaf 34999051007305) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 206286275052072) (.leaf 10144785881696)) (.node (.leaf
  16793954650480) (.empty))) (.node (.node (.leaf 275797513015407) (.empty)) (.node (.leaf
  30544604640695) (.empty)))) (.node (.node (.node (.leaf 28570737655046) (.leaf 199255386507742))
  (.node (.leaf 25810941656815) (.empty))) (.node (.node (.leaf 86907145964949) (.empty)) (.node
  (.leaf 656431231110657) (.empty))))) (.node (.node (.node (.node (.leaf 306503164044859) (.leaf
  168930135327718)) (.node (.leaf 36855452565568) (.empty))) (.node (.node (.leaf 40755803132325)
  (.empty)) (.node (.leaf 74235950037290) (.empty)))) (.node (.node (.node (.leaf 17610561034052)
  (.empty)) (.node (.leaf 16547984764920) (.empty))) (.node (.node (.leaf 52288371900707)
  (.empty)) (.node (.leaf 68461083015844) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  249299606340184) (.leaf 109518614869095)) (.node (.leaf 19800116361453) (.empty))) (.node (.node
  (.leaf 198192434224548) (.empty)) (.node (.leaf 196792215758172) (.empty)))) (.node (.node
  (.node (.leaf 20759072370023) (.leaf 784154780384582)) (.node (.leaf 26787248985151) (.empty)))
  (.node (.node (.leaf 28568024865366) (.empty)) (.node (.leaf 354637176928384) (.empty)))))
  (.node (.node (.node (.node (.leaf 22851556121311) (.leaf 111035490034309)) (.node (.leaf
  14656655912297) (.empty))) (.node (.node (.leaf 118183857730314) (.empty)) (.node (.leaf
  1262381826922702) (.empty)))) (.node (.node (.node (.leaf 16885201721985) (.empty)) (.node
  (.leaf 17457017241200) (.empty))) (.node (.node (.leaf 45500835135255) (.empty)) (.node (.leaf
  28411752444900) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  196348836814694) (.leaf 107342922203466)) (.node (.leaf 55878332453109) (.empty))) (.node (.node
  (.leaf 115467246884293) (.empty)) (.node (.leaf 17811384656292) (.empty)))) (.node (.node (.node
  (.leaf 252356942427546) (.leaf 133451392683791)) (.node (.leaf 13863556586939) (.empty))) (.node
  (.node (.leaf 32206412087364) (.empty)) (.node (.leaf 28278249826765) (.empty))))) (.node (.node
  (.node (.node (.leaf 17178640224284) (.leaf 986566756320394)) (.node (.leaf 22990776584417)
  (.empty))) (.node (.node (.leaf 67229706322302) (.empty)) (.node (.leaf 115614697322227)
  (.empty)))) (.node (.node (.node (.leaf 19151426422746) (.leaf 595260903052748)) (.node (.leaf
  19717867264887) (.empty))) (.node (.node (.leaf 62502219192810) (.empty)) (.node (.leaf
  105192901700808) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 129730019516482) (.leaf
  36139511484286)) (.node (.leaf 51334523344024) (.empty))) (.node (.node (.leaf 210576654517639)
  (.empty)) (.node (.leaf 101208261635464) (.empty)))) (.node (.node (.node (.leaf 16638388427110)
  (.leaf 135680940121370)) (.node (.leaf 34851852203406) (.empty))) (.node (.node (.leaf
  461806506937526) (.empty)) (.node (.leaf 54338258155817) (.empty))))) (.node (.node (.node
  (.node (.leaf 56795059914968) (.leaf 1874024251968218)) (.node (.leaf 16450305807735) (.empty)))
  (.node (.node (.leaf 49749247065740) (.empty)) (.node (.leaf 33971974027410) (.empty)))) (.node
  (.node (.node (.leaf 128440921788384) (.empty)) (.node (.leaf 12957146122864) (.empty))) (.node
  (.node (.leaf 20056520579674) (.empty)) (.node (.leaf 70386696282220) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 65643662274035) (.leaf 57349175193639)) (.node (.leaf
  133369393143224) (.empty))) (.node (.node (.leaf 105755618537706) (.empty)) (.node (.leaf
  58300381199473) (.empty)))) (.node (.node (.node (.leaf 73308331615362) (.leaf 47370266101262))
  (.node (.leaf 71715861257690) (.empty))) (.node (.node (.leaf 2520760781041307) (.empty)) (.node
  (.leaf 70935793957103) (.empty))))) (.node (.node (.node (.node (.leaf 76773760020325) (.leaf
  83923070671583)) (.node (.leaf 11443407378862) (.empty))) (.node (.node (.leaf 16284703981188)
  (.empty)) (.node (.leaf 42746499734988) (.empty)))) (.node (.node (.node (.leaf 8810821342534)
  (.empty)) (.node (.leaf 2348175151495162) (.empty))) (.node (.node (.leaf 11404990578291)
  (.empty)) (.node (.leaf 41385214095156) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  36072752537095) (.leaf 21326026958363)) (.node (.leaf 12311384796004) (.empty))) (.node (.node
  (.leaf 25809639950109) (.empty)) (.node (.leaf 124896632964519) (.empty)))) (.node (.node (.node
  (.leaf 33605079622055) (.leaf 66330181643220)) (.node (.leaf 202893248731240) (.empty))) (.node
  (.node (.leaf 348207379862886) (.empty)) (.node (.leaf 570068079171198) (.empty))))) (.node
  (.node (.node (.node (.leaf 73247349301498) (.leaf 95756065098862)) (.node (.leaf
  45937825002834) (.empty))) (.node (.node (.leaf 115571726864813) (.empty)) (.node (.leaf
  20697474125187) (.empty)))) (.node (.node (.node (.leaf 13702487968937) (.empty)) (.node (.leaf
  34122079302990) (.empty))) (.node (.node (.leaf 77964259279524) (.empty)) (.node (.leaf
  32134091854181) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  450920924714754) (.leaf 22972346129120)) (.node (.leaf 99644420582280) (.empty))) (.node (.node
  (.leaf 37532650907482) (.empty)) (.node (.leaf 192616521856246) (.empty)))) (.node (.node (.node
  (.leaf 141679846437408) (.leaf 39524179622521)) (.node (.leaf 30011947092406) (.empty))) (.node
  (.node (.leaf 27477659478056) (.empty)) (.node (.leaf 71109259681539) (.empty))))) (.node (.node
  (.node (.node (.leaf 17940694562569) (.leaf 530389800924368)) (.node (.leaf 21616219240398)
  (.empty))) (.node (.node (.leaf 21491866104547) (.empty)) (.node (.leaf 265367543515570)
  (.empty)))) (.node (.node (.node (.leaf 63476691276402) (.leaf 319671466040974)) (.node (.leaf
  33820133816658) (.empty))) (.node (.node (.leaf 66926826571038) (.empty)) (.node (.leaf
  81377739442633) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 44360471143884) (.leaf
  47282988921888)) (.node (.leaf 94118535399530) (.empty))) (.node (.node (.leaf 30398910428610)
  (.empty)) (.node (.leaf 1373568069048912) (.empty)))) (.node (.node (.node (.leaf
  11543695125238) (.leaf 138191872623168)) (.node (.leaf 11375056033810) (.empty))) (.node (.node
  (.leaf 86434292758332) (.empty)) (.node (.leaf 21867431381101) (.empty))))) (.node (.node (.node
  (.node (.leaf 81584951805098) (.leaf 361789322630936)) (.node (.leaf 16426484287778) (.empty)))
  (.node (.node (.leaf 45162608755092) (.empty)) (.node (.leaf 67459490452515) (.empty)))) (.node
  (.node (.node (.leaf 108519123047499) (.empty)) (.node (.leaf 19194326303432) (.empty))) (.node
  (.node (.leaf 105014920421078) (.empty)) (.node (.leaf 66333297195297) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 65643798124951) (.leaf 29043296968430)) (.node (.leaf
  57574380135574) (.empty))) (.node (.node (.leaf 202423048410249) (.empty)) (.node (.leaf
  86117789585948) (.empty)))) (.node (.node (.node (.leaf 27061771966337) (.leaf 92414519514456))
  (.node (.leaf 15550488692879) (.empty))) (.node (.node (.leaf 884728984514911) (.empty)) (.node
  (.leaf 90677664312613) (.empty))))) (.node (.node (.node (.node (.leaf 50954975499509) (.leaf
  153611387219040)) (.node (.leaf 27457852369371) (.empty))) (.node (.node (.leaf 141034529176650)
  (.empty)) (.node (.leaf 47053214848083) (.empty)))) (.node (.node (.node (.leaf 64753602079642)
  (.empty)) (.node (.leaf 25189084845326) (.empty))) (.node (.node (.leaf 16085780654926)
  (.empty)) (.node (.leaf 51028274938752) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  53811509202544) (.leaf 38875423607755)) (.node (.leaf 12099346448510) (.empty))) (.node (.node
  (.leaf 112948861978215) (.empty)) (.node (.leaf 831730440266985) (.empty)))) (.node (.node
  (.node (.leaf 59946063132115) (.leaf 1236824181662785)) (.node (.leaf 35074758477050) (.empty)))
  (.node (.node (.leaf 70805969529842) (.empty)) (.node (.leaf 86497235833098) (.empty))))) (.node
  (.node (.node (.node (.leaf 45215859676721) (.leaf 124877663686414)) (.node (.leaf
  33746223281548) (.empty))) (.node (.node (.leaf 215483690134884) (.empty)) (.node (.leaf
  18019810007929) (.empty)))) (.node (.node (.node (.leaf 18193065034323) (.empty)) (.node (.leaf
  28966411556238) (.empty))) (.node (.node (.leaf 119481575776183) (.empty)) (.node (.leaf
  39437771872660) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  96537770699455) (.leaf 17468367491197)) (.node (.leaf 31876017877167) (.empty))) (.node (.node
  (.leaf 53840512197741) (.empty)) (.node (.leaf 18283491375357) (.empty)))) (.node (.node (.node
  (.leaf 75803715434713) (.leaf 99596811945541)) (.node (.leaf 95335577506279) (.empty))) (.node
  (.node (.leaf 137064789534383) (.empty)) (.node (.leaf 188252356154112) (.empty))))) (.node
  (.node (.node (.node (.leaf 23517465456789) (.leaf 70406742711882)) (.node (.leaf
  115444062181200) (.empty))) (.node (.node (.leaf 87711967319818) (.empty)) (.node (.leaf
  83846922775345) (.empty)))) (.node (.node (.node (.leaf 17646009257366) (.leaf
  4320990827223247)) (.node (.leaf 15489526218327) (.empty))) (.node (.node (.leaf 21191174895667)
  (.empty)) (.node (.leaf 49435706995361) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  118203186294785) (.leaf 14273723373872)) (.node (.leaf 317426032728631) (.empty))) (.node (.node
  (.leaf 57029505612875) (.empty)) (.node (.leaf 80542766852295) (.empty)))) (.node (.node (.node
  (.leaf 38563180218150) (.leaf 295493725956120)) (.node (.leaf 182072311293309) (.empty))) (.node
  (.node (.leaf 40215962408476) (.empty)) (.node (.leaf 52311394685045) (.empty))))) (.node (.node
  (.node (.node (.leaf 14783994076584) (.leaf 162818547787727)) (.node (.leaf 37268170353858)
  (.empty))) (.node (.node (.leaf 486211629638288) (.empty)) (.node (.leaf 77518597047483)
  (.empty)))) (.node (.node (.node (.leaf 9317978737818) (.empty)) (.node (.leaf 32233012701723)
  (.empty))) (.node (.node (.leaf 21629199360000) (.empty)) (.node (.leaf 83774733722628)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 49032744762217) (.leaf
  465685739849051)) (.node (.leaf 32507116434528) (.empty))) (.node (.node (.leaf 49083541735550)
  (.empty)) (.node (.leaf 36385699824932) (.empty)))) (.node (.node (.node (.leaf 160514037030494)
  (.leaf 82201452750589)) (.node (.leaf 34925031837262) (.empty))) (.node (.node (.leaf
  397791124916802) (.empty)) (.node (.leaf 169919395132104) (.empty))))) (.node (.node (.node
  (.node (.leaf 91275490875850) (.leaf 71785608967700)) (.node (.leaf 16427766092403) (.empty)))
  (.node (.node (.leaf 61682717689437) (.empty)) (.node (.leaf 147388961103206) (.empty)))) (.node
  (.node (.node (.leaf 10840577342121) (.empty)) (.node (.leaf 56589396665996) (.empty))) (.node
  (.node (.leaf 65462665982857) (.empty)) (.node (.leaf 121028743120522) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 190501841310573) (.leaf 53207526566096)) (.node (.leaf
  13112690005365) (.empty))) (.node (.node (.leaf 53782601381822) (.empty)) (.node (.leaf
  82051340543315) (.empty)))) (.node (.node (.node (.leaf 74155699891765) (.leaf 105986502904048))
  (.node (.leaf 46348919934800) (.empty))) (.node (.node (.leaf 200961322320363) (.empty)) (.node
  (.leaf 2820860382463537) (.empty))))) (.node (.node (.node (.node (.leaf 311433667272702) (.leaf
  72864491122251)) (.node (.leaf 62384098649798) (.empty))) (.node (.node (.leaf 108702895380849)
  (.empty)) (.node (.leaf 13866607080921) (.empty)))) (.node (.node (.node (.leaf 65178001948999)
  (.empty)) (.node (.leaf 36305393121480) (.empty))) (.node (.node (.leaf 14620914075578)
  (.empty)) (.node (.leaf 82889322121591) (.empty)))))))))

/-- Certificate definition `mergedSub11_5`. -/
def mergedSub11_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 244972180416942) (.leaf
  10577151663719)) (.node (.leaf 37926483417852) (.empty))) (.node (.node (.leaf 17959454077083)
  (.empty)) (.node (.leaf 20420459211171) (.empty)))) (.node (.node (.node (.leaf 24814776475830)
  (.leaf 74038945791559)) (.node (.leaf 228152355606598) (.empty))) (.node (.node (.leaf
  49716610210942) (.empty)) (.node (.leaf 32127062477624) (.empty))))) (.node (.node (.node (.node
  (.leaf 42346161731716) (.leaf 170503460859701)) (.node (.leaf 20731718918995) (.empty))) (.node
  (.node (.leaf 83671488724169) (.empty)) (.node (.leaf 262199743719246) (.empty)))) (.node (.node
  (.node (.leaf 13497640677505) (.leaf 1514891536019771)) (.node (.leaf 12665859539386) (.empty)))
  (.node (.node (.leaf 147385317889563) (.empty)) (.node (.leaf 131354584909644) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 169955186265464) (.leaf 24381390343452)) (.node (.leaf
  489149180241205) (.empty))) (.node (.node (.leaf 20910892626480) (.empty)) (.node (.leaf
  38139992640794) (.empty)))) (.node (.node (.node (.leaf 13243851319292) (.leaf 592976659544621))
  (.node (.leaf 72644013376970) (.empty))) (.node (.node (.leaf 112003252878776) (.empty)) (.node
  (.leaf 99584730735263) (.empty))))) (.node (.node (.node (.node (.leaf 84148693166664) (.leaf
  89880416194362)) (.node (.leaf 63310699860458) (.empty))) (.node (.node (.leaf 54344879700983)
  (.empty)) (.node (.leaf 133611375545245) (.empty)))) (.node (.node (.node (.leaf 26321020233618)
  (.empty)) (.node (.leaf 62239288373904) (.empty))) (.node (.node (.leaf 49125926517472)
  (.empty)) (.node (.leaf 28189632767209) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 58970511341472) (.leaf 333404602639202)) (.node (.leaf 57123942455378) (.empty))) (.node
  (.node (.leaf 321695354878352) (.empty)) (.node (.leaf 45430870131317) (.empty)))) (.node (.node
  (.node (.leaf 107570295977601) (.leaf 114439249942406)) (.node (.leaf 23504631390240) (.empty)))
  (.node (.node (.leaf 72016018952597) (.empty)) (.node (.leaf 107714327209421) (.empty)))))
  (.node (.node (.node (.node (.leaf 20710897235472) (.leaf 261710081318987)) (.node (.leaf
  9044041485533) (.empty))) (.node (.node (.leaf 17174180179079) (.empty)) (.node (.leaf
  223518870016536) (.empty)))) (.node (.node (.node (.leaf 87959402887612) (.empty)) (.node (.leaf
  15875274224149) (.empty))) (.node (.node (.leaf 47785125902932) (.empty)) (.node (.leaf
  35887612917857) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 61197034629785) (.leaf
  123896392056078)) (.node (.leaf 16033867257212) (.empty))) (.node (.node (.leaf 50480290822460)
  (.empty)) (.node (.leaf 666634471048008) (.empty)))) (.node (.node (.node (.leaf
  157030933732177) (.leaf 107244761711901)) (.node (.leaf 13978417806878) (.empty))) (.node (.node
  (.leaf 55377123619161) (.empty)) (.node (.leaf 101917540613962) (.empty))))) (.node (.node
  (.node (.node (.leaf 21278027281876) (.leaf 2266942799435629)) (.node (.leaf 18346039094184)
  (.empty))) (.node (.node (.leaf 69444232374450) (.empty)) (.node (.leaf 29895074802355)
  (.empty)))) (.node (.node (.node (.leaf 608077351926314) (.empty)) (.node (.leaf 24306371161444)
  (.empty))) (.node (.node (.leaf 46802950126223) (.empty)) (.node (.leaf 29811111815683)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 131400454235223) (.leaf
  33725456928340)) (.node (.leaf 28008987745065) (.empty))) (.node (.node (.leaf 33482686751039)
  (.empty)) (.node (.leaf 35134611945916) (.empty)))) (.node (.node (.node (.leaf 81021824354150)
  (.leaf 26715466481594)) (.node (.leaf 9989514266487) (.empty))) (.node (.node (.leaf
  4068256773903868) (.empty)) (.node (.leaf 22544760746564) (.empty))))) (.node (.node (.node
  (.node (.leaf 22067562450698) (.leaf 171472427926710)) (.node (.leaf 24301891047004) (.empty)))
  (.node (.node (.leaf 32196312215989) (.empty)) (.node (.leaf 80326007435033) (.empty)))) (.node
  (.node (.node (.leaf 30416538538384) (.leaf 1817234178585509)) (.node (.leaf 95547770316166)
  (.empty))) (.node (.node (.leaf 207042368038257) (.empty)) (.node (.leaf 235921158223257)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 31651459908617) (.leaf 29047943762884))
  (.node (.leaf 19967651857769) (.empty))) (.node (.node (.leaf 26648965064947) (.empty)) (.node
  (.leaf 79090874899194) (.empty)))) (.node (.node (.node (.leaf 54107192878735) (.leaf
  697266340827025)) (.node (.leaf 413288225722261) (.empty))) (.node (.node (.leaf
  192229279456755) (.empty)) (.node (.leaf 28687269201321) (.empty))))) (.node (.node (.node
  (.node (.leaf 55421505053065) (.leaf 105843780010026)) (.node (.leaf 12803679814556) (.empty)))
  (.node (.node (.leaf 73289165641720) (.empty)) (.node (.leaf 21603916716232) (.empty)))) (.node
  (.node (.node (.leaf 9179658597033) (.empty)) (.node (.leaf 25309856979071) (.empty))) (.node
  (.node (.leaf 67832551113192) (.empty)) (.node (.leaf 200824226540518) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 215437179516256) (.leaf 34150006458391)) (.node (.leaf
  139526696415766) (.empty))) (.node (.node (.leaf 124650947505435) (.empty)) (.node (.leaf
  62398535877518) (.empty)))) (.node (.node (.node (.leaf 34506880249439) (.leaf 76179227837748))
  (.node (.leaf 18315493720569) (.empty))) (.node (.node (.leaf 506627249031376) (.empty)) (.node
  (.leaf 136448180260281) (.empty))))) (.node (.node (.node (.node (.leaf 305006534981364) (.leaf
  104847243036866)) (.node (.leaf 32056759660776) (.empty))) (.node (.node (.leaf 10036570416921)
  (.empty)) (.node (.leaf 131025433032814) (.empty)))) (.node (.node (.node (.leaf 11786323205582)
  (.empty)) (.node (.leaf 29354366823387) (.empty))) (.node (.node (.leaf 13473169178273)
  (.empty)) (.node (.leaf 75161047413333) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  35546493987132) (.leaf 82765442981612)) (.node (.leaf 27620523042632) (.empty))) (.node (.node
  (.leaf 110370219052000) (.empty)) (.node (.leaf 699214427780402) (.empty)))) (.node (.node
  (.node (.leaf 40522349984476) (.leaf 81368169083904)) (.node (.leaf 68813948043354) (.empty)))
  (.node (.node (.leaf 48858889706436) (.empty)) (.node (.leaf 150146178558421) (.empty)))))
  (.node (.node (.node (.node (.leaf 51272559558234) (.leaf 78597122794782)) (.node (.leaf
  30891423735112) (.empty))) (.node (.node (.leaf 73263775482601) (.empty)) (.node (.leaf
  439016496036852) (.empty)))) (.node (.node (.node (.leaf 30209040491591) (.empty)) (.node (.leaf
  28923567482346) (.empty))) (.node (.node (.leaf 18968006805666) (.empty)) (.node (.leaf
  24278749892396) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  197242875469830) (.leaf 29369746507716)) (.node (.leaf 54384987096444) (.empty))) (.node (.node
  (.leaf 56165688810389) (.empty)) (.node (.leaf 193345143142034) (.empty)))) (.node (.node (.node
  (.leaf 203288148855436) (.leaf 64020043983942)) (.node (.leaf 44699218571010) (.empty))) (.node
  (.node (.leaf 85304404590264) (.empty)) (.node (.leaf 31944921512208) (.empty))))) (.node (.node
  (.node (.node (.leaf 245437675836321) (.leaf 213816811111209)) (.node (.leaf 7330558206329)
  (.empty))) (.node (.node (.leaf 18950919086848) (.empty)) (.node (.leaf 32864015666791)
  (.empty)))) (.node (.node (.node (.leaf 24377098440452) (.leaf 372052390572887)) (.node (.leaf
  20835229890289) (.empty))) (.node (.node (.leaf 164303805023296) (.empty)) (.node (.leaf
  1340310962051516) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 36931256204048) (.leaf
  176770380241368)) (.node (.leaf 32574903646664) (.empty))) (.node (.node (.leaf 34466256469125)
  (.empty)) (.node (.leaf 46793182349994) (.empty)))) (.node (.node (.node (.leaf 106832555724140)
  (.leaf 155987143275900)) (.node (.leaf 122608664479795) (.empty))) (.node (.node (.leaf
  273253430828955) (.empty)) (.node (.leaf 113777460928365) (.empty))))) (.node (.node (.node
  (.node (.leaf 244397628378331) (.leaf 150011591792039)) (.node (.leaf 12036962574305) (.empty)))
  (.node (.node (.leaf 50567850994074) (.empty)) (.node (.leaf 60631950647771) (.empty)))) (.node
  (.node (.node (.leaf 14320632174490) (.empty)) (.node (.leaf 28389263071253) (.empty))) (.node
  (.node (.leaf 32881133362515) (.empty)) (.node (.leaf 333112014449086) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 44509388091674) (.leaf 50819832903747)) (.node (.leaf
  250755854599634) (.empty))) (.node (.node (.leaf 154240537203745) (.empty)) (.node (.leaf
  97962169080932) (.empty)))) (.node (.node (.node (.leaf 44265048712217) (.leaf 76833215519820))
  (.node (.leaf 9037688035070) (.empty))) (.node (.node (.leaf 221237068685668) (.empty)) (.node
  (.leaf 43898015681954) (.empty))))) (.node (.node (.node (.node (.leaf 28577805579631) (.leaf
  83561704770676)) (.node (.leaf 10611754419645) (.empty))) (.node (.node (.leaf 19949471767061)
  (.empty)) (.node (.leaf 70925561297233) (.empty)))) (.node (.node (.node (.leaf 39007487927126)
  (.empty)) (.node (.leaf 38621883019494) (.empty))) (.node (.node (.leaf 91507499934651)
  (.empty)) (.node (.leaf 42867566637306) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  14867546489152) (.leaf 56230616428889)) (.node (.leaf 154959084317821) (.empty))) (.node (.node
  (.leaf 25635350065939) (.empty)) (.node (.leaf 300724743641174) (.empty)))) (.node (.node (.node
  (.leaf 73173838885552) (.leaf 73300526103590)) (.node (.leaf 38704861642205) (.empty))) (.node
  (.node (.leaf 102636222676412) (.empty)) (.node (.leaf 94073837306014) (.empty))))) (.node
  (.node (.node (.node (.leaf 35298351048687) (.leaf 347359874677402)) (.node (.leaf
  31653944179899) (.empty))) (.node (.node (.leaf 179886717004326) (.empty)) (.node (.leaf
  14974483640996) (.empty)))) (.node (.node (.node (.leaf 37344473084258) (.empty)) (.node (.leaf
  75780798148426) (.empty))) (.node (.node (.leaf 122280651063504) (.empty)) (.node (.leaf
  11801244557986) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  124936509652386) (.leaf 35693392521091)) (.node (.leaf 40274562513514) (.empty))) (.node (.node
  (.leaf 72132710292689) (.empty)) (.node (.leaf 103624567049559) (.empty)))) (.node (.node (.node
  (.leaf 45664058307739) (.leaf 36995315056714)) (.node (.leaf 11292996355557) (.empty))) (.node
  (.node (.leaf 128980800967396) (.empty)) (.node (.leaf 340735672950570) (.empty))))) (.node
  (.node (.node (.node (.leaf 18927276067897) (.leaf 83718306207712)) (.node (.leaf
  32121488987808) (.empty))) (.node (.node (.leaf 88898745523732) (.empty)) (.node (.leaf
  58092203102450) (.empty)))) (.node (.node (.node (.leaf 19102149014226) (.empty)) (.node (.leaf
  226136006955544) (.empty))) (.node (.node (.leaf 36804894127305) (.empty)) (.node (.leaf
  30508690130126) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 82585712913957) (.leaf
  92801031939534)) (.node (.leaf 16697581837976) (.empty))) (.node (.node (.leaf 111106624867654)
  (.empty)) (.node (.leaf 171531663830473) (.empty)))) (.node (.node (.node (.leaf 29821100425740)
  (.leaf 270629214377076)) (.node (.leaf 111825516137906) (.empty))) (.node (.node (.leaf
  43034806904606) (.empty)) (.node (.leaf 205059889355108) (.empty))))) (.node (.node (.node
  (.node (.leaf 36007080570845) (.leaf 145550132236746)) (.node (.leaf 18982181773920) (.empty)))
  (.node (.node (.leaf 98625283756316) (.empty)) (.node (.leaf 24902663948820) (.empty)))) (.node
  (.node (.node (.leaf 13188691208940) (.empty)) (.node (.leaf 68061580527247) (.empty))) (.node
  (.node (.leaf 33401120967926) (.empty)) (.node (.leaf 77056814519564) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 282909060470170) (.leaf 11814824744915)) (.node (.leaf
  107291922155515) (.empty))) (.node (.node (.leaf 391278028696729) (.empty)) (.node (.leaf
  48180228432382) (.empty)))) (.node (.node (.node (.leaf 28317892758967) (.leaf 470027993340375))
  (.node (.leaf 16462245886890) (.empty))) (.node (.node (.leaf 698149783289043) (.empty)) (.node
  (.leaf 241463650157224) (.empty))))) (.node (.node (.node (.node (.leaf 84722643151026) (.leaf
  123851315814825)) (.node (.leaf 48470310223956) (.empty))) (.node (.node (.leaf 125659783394785)
  (.empty)) (.node (.leaf 98919625938991) (.empty)))) (.node (.node (.node (.leaf 47835545530258)
  (.empty)) (.node (.leaf 17071594110495) (.empty))) (.node (.node (.leaf 39867892087750)
  (.empty)) (.node (.leaf 68505947137248) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  56211368810181) (.leaf 54318716661639)) (.node (.leaf 32799178915529) (.empty))) (.node (.node
  (.leaf 5404793112015375) (.empty)) (.node (.leaf 84737200116546) (.empty)))) (.node (.node
  (.node (.leaf 15463950106998) (.leaf 3213492942630575)) (.node (.leaf 7699334131724) (.empty)))
  (.node (.node (.leaf 32088459214576) (.empty)) (.node (.leaf 113163752448481) (.empty)))))
  (.node (.node (.node (.node (.leaf 72883925648072) (.leaf 316445473568436)) (.node (.leaf
  112568688494567) (.empty))) (.node (.node (.leaf 63212694524509) (.empty)) (.node (.leaf
  75324519406969) (.empty)))) (.node (.node (.node (.leaf 19109177474894) (.empty)) (.node (.leaf
  19381721652069) (.empty))) (.node (.node (.leaf 48875672945892) (.empty)) (.node (.leaf
  77202618019060) (.empty)))))))))

/-- Certificate definition `mergedSub11_6`. -/
def mergedSub11_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 243706908617195) (.leaf
  148655036179830)) (.node (.leaf 28905899279211) (.empty))) (.node (.node (.leaf 31337690388824)
  (.empty)) (.node (.leaf 43884125488692) (.empty)))) (.node (.node (.node (.leaf 116623279105495)
  (.leaf 308445770333706)) (.node (.leaf 15496907870338) (.empty))) (.node (.node (.leaf
  71295419577288) (.empty)) (.node (.leaf 21826879545750) (.empty))))) (.node (.node (.node (.node
  (.leaf 51073705572181) (.leaf 124232822548564)) (.node (.leaf 40992461933796) (.empty))) (.node
  (.node (.leaf 42349821437373) (.empty)) (.node (.leaf 107269564394756) (.empty)))) (.node (.node
  (.node (.leaf 26227802802429) (.leaf 288568733405096)) (.node (.leaf 18339366708677) (.empty)))
  (.node (.node (.leaf 81613526647474) (.empty)) (.node (.leaf 598941405257299) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 104932661035122) (.leaf 68202320559092)) (.node (.leaf
  389700967200861) (.empty))) (.node (.node (.leaf 57322663191592) (.empty)) (.node (.leaf
  25827671995210) (.empty)))) (.node (.node (.node (.leaf 218987818679495) (.leaf
  475386010786085)) (.node (.leaf 28361696258601) (.empty))) (.node (.node (.leaf 113690132674503)
  (.empty)) (.node (.leaf 66091956288552) (.empty))))) (.node (.node (.node (.node (.leaf
  214041147768265) (.leaf 44585872076859)) (.node (.leaf 20047747217851) (.empty))) (.node (.node
  (.leaf 40517815200040) (.empty)) (.node (.leaf 169139103108113) (.empty)))) (.node (.node (.node
  (.leaf 16946745173367) (.empty)) (.node (.leaf 43192098754235) (.empty))) (.node (.node (.leaf
  12220430733830) (.empty)) (.node (.leaf 136313913033422) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 92245601205939) (.leaf 16196146794506)) (.node (.leaf
  151740039903410) (.empty))) (.node (.node (.leaf 838486938738545) (.empty)) (.node (.leaf
  48228773558340) (.empty)))) (.node (.node (.node (.leaf 22518886914010) (.leaf 245704381000408))
  (.node (.leaf 27252117070244) (.empty))) (.node (.node (.leaf 128825137924191) (.empty)) (.node
  (.leaf 76090698917348) (.empty))))) (.node (.node (.node (.node (.leaf 39598672092228) (.leaf
  151457648577751)) (.node (.leaf 115076075022323) (.empty))) (.node (.node (.leaf 24176902129958)
  (.empty)) (.node (.leaf 164635518389806) (.empty)))) (.node (.node (.node (.leaf 18604770591690)
  (.empty)) (.node (.leaf 40625074228917) (.empty))) (.node (.node (.leaf 54417236640027)
  (.empty)) (.node (.leaf 19681088584941) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  37373344878360) (.leaf 22343580898374)) (.node (.leaf 572513585316136) (.empty))) (.node (.node
  (.leaf 75865789048370) (.empty)) (.node (.leaf 247725236354614) (.empty)))) (.node (.node (.node
  (.leaf 16451647468532) (.leaf 119584863502147)) (.node (.leaf 12620945483614) (.empty))) (.node
  (.node (.leaf 22886299127240) (.empty)) (.node (.leaf 71067771129661) (.empty))))) (.node (.node
  (.node (.node (.leaf 29225084362392) (.leaf 1120537864055824)) (.node (.leaf 14566724351484)
  (.empty))) (.node (.node (.leaf 116483354597282) (.empty)) (.node (.leaf 161352679228755)
  (.empty)))) (.node (.node (.node (.leaf 61956260598784) (.empty)) (.node (.leaf 23542099720054)
  (.empty))) (.node (.node (.leaf 48793309594262) (.empty)) (.node (.leaf 50693539446147)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 250991730820725) (.leaf
  71669941345503)) (.node (.leaf 48615427879433) (.empty))) (.node (.node (.leaf 29419710088594)
  (.empty)) (.node (.leaf 240808991801247) (.empty)))) (.node (.node (.node (.leaf
  196354141395746) (.leaf 35597143989216)) (.node (.leaf 10191688914431) (.empty))) (.node (.node
  (.leaf 62695473987217) (.empty)) (.node (.leaf 28089440248345) (.empty))))) (.node (.node (.node
  (.node (.leaf 23492431588451) (.leaf 183051110022846)) (.node (.leaf 9689601019449) (.empty)))
  (.node (.node (.leaf 22474786295712) (.empty)) (.node (.leaf 56066552135404) (.empty)))) (.node
  (.node (.node (.leaf 31066271355098) (.leaf 978230949270218)) (.node (.leaf 147256512356768)
  (.empty))) (.node (.node (.leaf 138006373924991) (.empty)) (.node (.leaf 72988086037500)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 51138650329241) (.leaf 51102661798578))
  (.node (.leaf 35414621321976) (.empty))) (.node (.node (.leaf 17287513470378) (.empty)) (.node
  (.leaf 840019257905731) (.empty)))) (.node (.node (.node (.leaf 25878269858432) (.leaf
  215684873697185)) (.node (.leaf 148001969002683) (.empty))) (.node (.node (.leaf 58814331451247)
  (.empty)) (.node (.leaf 36406850426277) (.empty))))) (.node (.node (.node (.node (.leaf
  149854721436404) (.leaf 63655970330845)) (.node (.leaf 22696482122544) (.empty))) (.node (.node
  (.leaf 72780311269363) (.empty)) (.node (.leaf 30903311319884) (.empty)))) (.node (.node (.node
  (.leaf 29999694965534) (.empty)) (.node (.leaf 51006888344580) (.empty))) (.node (.node (.leaf
  57877638069077) (.empty)) (.node (.leaf 262528552906322) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 61617719395442) (.leaf 34631811117754)) (.node (.leaf
  43188875641450) (.empty))) (.node (.node (.leaf 69715574404606) (.empty)) (.node (.leaf
  24491590237372) (.empty)))) (.node (.node (.node (.leaf 15631512697085) (.leaf 185035871454505))
  (.node (.leaf 41980624453454) (.empty))) (.node (.node (.leaf 6232303375383428) (.empty)) (.node
  (.leaf 221750270355361) (.empty))))) (.node (.node (.node (.node (.leaf 155922588235273) (.leaf
  149279447826998)) (.node (.leaf 22584072506324) (.empty))) (.node (.node (.leaf 90338116909150)
  (.empty)) (.node (.leaf 22818161649070) (.empty)))) (.node (.node (.node (.leaf 12353812056514)
  (.empty)) (.node (.leaf 71734972515339) (.empty))) (.node (.node (.leaf 9935796083133) (.empty))
  (.node (.leaf 64952121768500) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  41311361893168) (.leaf 30393059910011)) (.node (.leaf 19551950038191) (.empty))) (.node (.node
  (.leaf 806210747509960) (.empty)) (.node (.leaf 64422397689443) (.empty)))) (.node (.node (.node
  (.leaf 31076097648045) (.leaf 1432720235565856)) (.node (.leaf 47635734095072) (.empty))) (.node
  (.node (.leaf 159277309636718) (.empty)) (.node (.leaf 264152167283897) (.empty))))) (.node
  (.node (.node (.node (.leaf 171525567826059) (.leaf 59569849010753)) (.node (.leaf
  46684679395140) (.empty))) (.node (.node (.leaf 202761320736212) (.empty)) (.node (.leaf
  97149542743251) (.empty)))) (.node (.node (.node (.leaf 32682678452806) (.empty)) (.node (.leaf
  25783648741061) (.empty))) (.node (.node (.leaf 94775854418549) (.empty)) (.node (.leaf
  55588207483606) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  103937892507427) (.leaf 41005386192016)) (.node (.leaf 44604694956132) (.empty))) (.node (.node
  (.leaf 34106437941154) (.empty)) (.node (.leaf 66810274275868) (.empty)))) (.node (.node (.node
  (.leaf 108915118177844) (.leaf 45090936687450)) (.node (.leaf 11794729589970) (.empty))) (.node
  (.node (.leaf 97186386850904) (.empty)) (.node (.leaf 74617648190835) (.empty))))) (.node (.node
  (.node (.node (.leaf 35428799179021) (.leaf 875584519572291)) (.node (.leaf 14331595869340)
  (.empty))) (.node (.node (.leaf 13452949836618) (.empty)) (.node (.leaf 29836816433729)
  (.empty)))) (.node (.node (.node (.leaf 53762757213674) (.leaf 293779059891999)) (.node (.leaf
  32678091042780) (.empty))) (.node (.node (.leaf 546017311579546) (.empty)) (.node (.leaf
  48155642843945) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 40286354873984) (.leaf
  115083162256654)) (.node (.leaf 80735753729959) (.empty))) (.node (.node (.leaf 121736501905924)
  (.empty)) (.node (.leaf 47847002787981) (.empty)))) (.node (.node (.node (.leaf 60304771406185)
  (.leaf 182765272373129)) (.node (.leaf 25100690056619) (.empty))) (.node (.node (.leaf
  446742254880794) (.empty)) (.node (.leaf 27178746969156) (.empty))))) (.node (.node (.node
  (.node (.leaf 40208890868943) (.leaf 111894349973978)) (.node (.leaf 12293540436692) (.empty)))
  (.node (.node (.leaf 27336629664459) (.empty)) (.node (.leaf 63514103655713) (.empty)))) (.node
  (.node (.node (.leaf 14047975356966) (.empty)) (.node (.leaf 19559987958494) (.empty))) (.node
  (.node (.leaf 804509838025221) (.empty)) (.node (.leaf 67756640187397) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 198183899224687) (.leaf 32350058885827)) (.node (.leaf
  21081233234913) (.empty))) (.node (.node (.leaf 291403698191812) (.empty)) (.node (.leaf
  166638428109530) (.empty)))) (.node (.node (.node (.leaf 25700112672773) (.leaf
  151421881252598)) (.node (.leaf 9694127119670) (.empty))) (.node (.node (.leaf 246743508329996)
  (.empty)) (.node (.leaf 202864524355776) (.empty))))) (.node (.node (.node (.node (.leaf
  63564656636997) (.leaf 124747654737233)) (.node (.leaf 19019720866635) (.empty))) (.node (.node
  (.leaf 64246124577050) (.empty)) (.node (.leaf 361298039219589) (.empty)))) (.node (.node (.node
  (.leaf 24684836285398) (.empty)) (.node (.leaf 64527960943893) (.empty))) (.node (.node (.leaf
  18876427905418) (.empty)) (.node (.leaf 70487920211989) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 117841234583558) (.leaf 90204608013419)) (.node (.leaf 30222862339766)
  (.empty))) (.node (.node (.leaf 71148543848077) (.empty)) (.node (.leaf 275085818273021)
  (.empty)))) (.node (.node (.node (.leaf 201847599563003) (.leaf 262596959911031)) (.node (.leaf
  72529559076958) (.empty))) (.node (.node (.leaf 40419515500095) (.empty)) (.node (.leaf
  66713140819226) (.empty))))) (.node (.node (.node (.node (.leaf 27439276670788) (.leaf
  195161175080666)) (.node (.leaf 27481962376069) (.empty))) (.node (.node (.leaf 51808099192163)
  (.empty)) (.node (.leaf 255042654000673) (.empty)))) (.node (.node (.node (.leaf 25489457212665)
  (.empty)) (.node (.leaf 23166940902278) (.empty))) (.node (.node (.leaf 55101921189196)
  (.empty)) (.node (.leaf 15518324544780) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 165968208832927) (.leaf 50776564506109)) (.node (.leaf 65257489517274)
  (.empty))) (.node (.node (.leaf 259893225967000) (.empty)) (.node (.leaf 43044192735082)
  (.empty)))) (.node (.node (.node (.leaf 54764018114352) (.leaf 63504942658356)) (.node (.leaf
  14243341405568) (.empty))) (.node (.node (.leaf 176086517984305) (.empty)) (.node (.leaf
  80721008109091) (.empty))))) (.node (.node (.node (.node (.leaf 24563701054394) (.leaf
  332477904380258)) (.node (.leaf 9295413309467) (.empty))) (.node (.node (.leaf 128664622126946)
  (.empty)) (.node (.leaf 94251609514088) (.empty)))) (.node (.node (.node (.leaf 54080207096765)
  (.leaf 5143330361051588)) (.node (.leaf 21062916393391) (.empty))) (.node (.node (.leaf
  20911403080080) (.empty)) (.node (.leaf 24536829934594) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 245731624250904) (.leaf 193981481099902)) (.node (.leaf 42283309578414)
  (.empty))) (.node (.node (.leaf 41463379143142) (.empty)) (.node (.leaf 125504113926778)
  (.empty)))) (.node (.node (.node (.leaf 19626900555783) (.leaf 175432304520678)) (.node (.leaf
  37571960667253) (.empty))) (.node (.node (.leaf 60257817946059) (.empty)) (.node (.leaf
  406385527361751) (.empty))))) (.node (.node (.node (.node (.leaf 17115457570428) (.leaf
  687346108669176)) (.node (.leaf 9325426369033) (.empty))) (.node (.node (.leaf 125703263224184)
  (.empty)) (.node (.leaf 27916699655026) (.empty)))) (.node (.node (.node (.leaf 232426171224054)
  (.empty)) (.node (.leaf 22481761168890) (.empty))) (.node (.node (.leaf 23801789022873)
  (.empty)) (.node (.leaf 52144765429358) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 144470481391828) (.leaf 18035769986195)) (.node (.leaf 61580732139848) (.empty))) (.node
  (.node (.leaf 32106205201639) (.empty)) (.node (.leaf 23533393452843) (.empty)))) (.node (.node
  (.node (.leaf 8729241826937) (.leaf 70028332350981)) (.node (.leaf 143396351978289) (.empty)))
  (.node (.node (.leaf 769590569083556) (.empty)) (.node (.leaf 363946618312486) (.empty)))))
  (.node (.node (.node (.node (.leaf 94829235569550) (.leaf 37670867020187)) (.node (.leaf
  23073892720744) (.empty))) (.node (.node (.leaf 34564419011091) (.empty)) (.node (.leaf
  122649102773628) (.empty)))) (.node (.node (.node (.leaf 18740841210537) (.empty)) (.node (.leaf
  56518608811808) (.empty))) (.node (.node (.leaf 14087240020399) (.empty)) (.node (.leaf
  66839590866501) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 103332097084650) (.leaf
  89005072164991)) (.node (.leaf 32622424152815) (.empty))) (.node (.node (.leaf 97271954421553)
  (.empty)) (.node (.leaf 249279697840079) (.empty)))) (.node (.node (.node (.leaf 23870498969677)
  (.leaf 413541596163045)) (.node (.leaf 81094922142639) (.empty))) (.node (.node (.leaf
  68750884272970) (.empty)) (.node (.leaf 1152690686222506) (.empty))))) (.node (.node (.node
  (.node (.leaf 62495464382641) (.leaf 50064456040948)) (.node (.leaf 1305026300013340) (.empty)))
  (.node (.node (.leaf 67258439206934) (.empty)) (.node (.leaf 15781480818113) (.empty)))) (.node
  (.node (.node (.leaf 23317141536734) (.empty)) (.node (.leaf 18685050189339) (.empty))) (.node
  (.node (.leaf 27023993621046) (.empty)) (.node (.leaf 15183966064892) (.empty)))))))))

/-- Certificate definition `mergedSub11_7`. -/
def mergedSub11_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 484469824593462) (.leaf
  16415854575518)) (.node (.leaf 129524822197606) (.empty))) (.node (.node (.leaf 67085867719766)
  (.empty)) (.node (.leaf 15613891743235) (.empty)))) (.node (.node (.node (.leaf 157284967032490)
  (.leaf 221359010514628)) (.node (.leaf 10548417920579) (.empty))) (.node (.node (.leaf
  47695741013088) (.empty)) (.node (.leaf 62501782292354) (.empty))))) (.node (.node (.node (.node
  (.leaf 29318921184070) (.leaf 199953162822669)) (.node (.leaf 22019835059333) (.empty))) (.node
  (.node (.leaf 450795174692356) (.empty)) (.node (.leaf 103090705612147) (.empty)))) (.node
  (.node (.node (.leaf 30738654002147) (.leaf 2068917485608783)) (.node (.leaf 27998452627672)
  (.empty))) (.node (.node (.leaf 93133290819189) (.empty)) (.node (.leaf 43735573369446)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 94833094244616) (.leaf 33066606887545))
  (.node (.leaf 221875680971804) (.empty))) (.node (.node (.leaf 173943495919816) (.empty)) (.node
  (.leaf 35549091653364) (.empty)))) (.node (.node (.node (.leaf 10086246443762) (.leaf
  882135726608493)) (.node (.leaf 12541432803666) (.empty))) (.node (.node (.leaf 127816731457976)
  (.empty)) (.node (.leaf 53688654777651) (.empty))))) (.node (.node (.node (.node (.leaf
  29891472671700) (.leaf 3824080164078108)) (.node (.leaf 16808440859076) (.empty))) (.node (.node
  (.leaf 28208397936653) (.empty)) (.node (.leaf 66301074298669) (.empty)))) (.node (.node (.node
  (.leaf 202490211585884) (.empty)) (.node (.leaf 23975559573252) (.empty))) (.node (.node (.leaf
  19877266531621) (.empty)) (.node (.leaf 41717861520300) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 103963987490433) (.leaf 58530462583356)) (.node (.leaf
  140886590577766) (.empty))) (.node (.node (.leaf 214038400443588) (.empty)) (.node (.leaf
  44952360817748) (.empty)))) (.node (.node (.node (.leaf 89421003708320) (.leaf 42091544717973))
  (.node (.leaf 10545881105542) (.empty))) (.node (.node (.leaf 202178920016619) (.empty)) (.node
  (.leaf 171892304895772) (.empty))))) (.node (.node (.node (.node (.leaf 34999055409575) (.leaf
  86806913680655)) (.node (.leaf 12323702995050) (.empty))) (.node (.node (.leaf 10814139651882)
  (.empty)) (.node (.leaf 63696683430399) (.empty)))) (.node (.node (.node (.leaf 33573029282153)
  (.empty)) (.node (.leaf 375700947864842) (.empty))) (.node (.node (.leaf 24008799792806)
  (.empty)) (.node (.leaf 36374682352010) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  23115034890586) (.leaf 14898319579567)) (.node (.leaf 17595511200092) (.empty))) (.node (.node
  (.leaf 40133154498189) (.empty)) (.node (.leaf 1544798969645093) (.empty)))) (.node (.node
  (.node (.leaf 105754169408140) (.leaf 131896808857814)) (.node (.leaf 84211288843752) (.empty)))
  (.node (.node (.leaf 107403058609565) (.empty)) (.node (.leaf 85210169238770) (.empty)))))
  (.node (.node (.node (.node (.leaf 38197237780520) (.leaf 223432049268020)) (.node (.leaf
  48310068370067) (.empty))) (.node (.node (.leaf 42475729007851) (.empty)) (.node (.leaf
  74749727638001) (.empty)))) (.node (.node (.node (.leaf 41136877373176) (.empty)) (.node (.leaf
  93816967505490) (.empty))) (.node (.node (.leaf 97852400304871) (.empty)) (.node (.leaf
  58103199038062) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  107650203160506) (.leaf 25431059799859)) (.node (.leaf 45902235459525) (.empty))) (.node (.node
  (.leaf 46802391443868) (.empty)) (.node (.leaf 44332828587631) (.empty)))) (.node (.node (.node
  (.leaf 87859211461600) (.leaf 65295507091824)) (.node (.leaf 60763079528283) (.empty))) (.node
  (.node (.leaf 413607330406728) (.empty)) (.node (.leaf 286322563840706) (.empty))))) (.node
  (.node (.node (.node (.leaf 735487652617964) (.leaf 106601179890870)) (.node (.leaf
  17181447230955) (.empty))) (.node (.node (.leaf 42376611242135) (.empty)) (.node (.leaf
  48670239008938) (.empty)))) (.node (.node (.node (.leaf 11973478866522) (.leaf
  1356663418034813)) (.node (.leaf 14403939171733) (.empty))) (.node (.node (.leaf 17077063303298)
  (.empty)) (.node (.leaf 2081513241513378) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 490123278104529) (.leaf 21684836726066)) (.node (.leaf 36800985946583) (.empty))) (.node
  (.node (.leaf 35018706595166) (.empty)) (.node (.leaf 45076486776802) (.empty)))) (.node (.node
  (.node (.leaf 60338391459800) (.leaf 664036283103110)) (.node (.leaf 486445011181808) (.empty)))
  (.node (.node (.leaf 31436694745267) (.empty)) (.node (.leaf 170820524038077) (.empty)))))
  (.node (.node (.node (.node (.leaf 144989341057030) (.leaf 55420787908536)) (.node (.leaf
  18195631562821) (.empty))) (.node (.node (.leaf 180722049135338) (.empty)) (.node (.leaf
  91120080451513) (.empty)))) (.node (.node (.node (.leaf 19253477581200) (.empty)) (.node (.leaf
  18403615981062) (.empty))) (.node (.node (.leaf 15525314984973) (.empty)) (.node (.leaf
  79298010483582) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 62541813674186)
  (.leaf 68472914383583)) (.node (.leaf 359904652750606) (.empty))) (.node (.node (.leaf
  137794252169540) (.empty)) (.node (.leaf 53726644944669) (.empty)))) (.node (.node (.node (.leaf
  10432896729229) (.leaf 119499441034789)) (.node (.leaf 64388888788281) (.empty))) (.node (.node
  (.leaf 235516841418720) (.empty)) (.node (.leaf 50200279004501) (.empty))))) (.node (.node
  (.node (.node (.leaf 220850146799408) (.leaf 72835896828398)) (.node (.leaf 19223453439055)
  (.empty))) (.node (.node (.leaf 26404030203168) (.empty)) (.node (.leaf 29131886173487)
  (.empty)))) (.node (.node (.node (.leaf 14887583494585) (.empty)) (.node (.leaf 36961881941934)
  (.empty))) (.node (.node (.leaf 301190282653013) (.empty)) (.node (.leaf 40008340477484)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 71867919384272) (.leaf 99456021509807))
  (.node (.leaf 32139057776956) (.empty))) (.node (.node (.leaf 56620431433422) (.empty)) (.node
  (.leaf 266363890750357) (.empty)))) (.node (.node (.node (.leaf 29739208519207) (.leaf
  193528028703886)) (.node (.leaf 20215513443249) (.empty))) (.node (.node (.leaf 124936145785724)
  (.empty)) (.node (.leaf 305023307139504) (.empty))))) (.node (.node (.node (.node (.leaf
  36825370381554) (.leaf 68557574387748)) (.node (.leaf 24896938819373) (.empty))) (.node (.node
  (.leaf 135247440925054) (.empty)) (.node (.leaf 18947649315008) (.empty)))) (.node (.node (.node
  (.leaf 42124119744626) (.empty)) (.node (.leaf 48786077557261) (.empty))) (.node (.node (.leaf
  84541240421714) (.empty)) (.node (.leaf 9474154581661) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 173869736420822) (.leaf 91345642738098)) (.node (.leaf
  34610324034511) (.empty))) (.node (.node (.leaf 34867465949853) (.empty)) (.node (.leaf
  62879582263951) (.empty)))) (.node (.node (.node (.leaf 108178478268039) (.leaf 47980604079687))
  (.node (.leaf 177710323605758) (.empty))) (.node (.node (.leaf 39843066052544) (.empty)) (.node
  (.leaf 51080990846172) (.empty))))) (.node (.node (.node (.node (.leaf 42910961864922) (.leaf
  174593187680696)) (.node (.leaf 53910365704040) (.empty))) (.node (.node (.leaf 47535454331745)
  (.empty)) (.node (.leaf 69329561183294) (.empty)))) (.node (.node (.node (.leaf 12050392469712)
  (.leaf 550254537332725)) (.node (.leaf 15252759524298) (.empty))) (.node (.node (.leaf
  256364807633051) (.empty)) (.node (.leaf 65332633805451) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 62292142190066) (.leaf 105913602847839)) (.node (.leaf 66782328802483)
  (.empty))) (.node (.node (.leaf 101606187565074) (.empty)) (.node (.leaf 40495339368908)
  (.empty)))) (.node (.node (.node (.leaf 21203654554490) (.leaf 189924795327711)) (.node (.leaf
  87303100268041) (.empty))) (.node (.node (.leaf 227143610402289) (.empty)) (.node (.leaf
  39730670231718) (.empty))))) (.node (.node (.node (.node (.leaf 18960151229976) (.leaf
  96844600499078)) (.node (.leaf 48782190798612) (.empty))) (.node (.node (.leaf 74686992706735)
  (.empty)) (.node (.leaf 48197793218418) (.empty)))) (.node (.node (.node (.leaf 17836194875133)
  (.empty)) (.node (.leaf 25936700552349) (.empty))) (.node (.node (.leaf 18303489537438)
  (.empty)) (.node (.leaf 61754446936418) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 47897620086890) (.leaf 3084628474248894)) (.node (.leaf 43951912327589) (.empty))) (.node
  (.node (.leaf 76480735512222) (.empty)) (.node (.leaf 58943234815499) (.empty)))) (.node (.node
  (.node (.leaf 553196527252790) (.leaf 34398093600351)) (.node (.leaf 6610296475339) (.empty)))
  (.node (.node (.leaf 200156365591772) (.empty)) (.node (.leaf 33780671109380) (.empty)))))
  (.node (.node (.node (.node (.leaf 69729768974953) (.leaf 76212260152707)) (.node (.leaf
  11740098131026) (.empty))) (.node (.node (.leaf 71849422064464) (.empty)) (.node (.leaf
  77913250492414) (.empty)))) (.node (.node (.node (.leaf 63757577891264) (.empty)) (.node (.leaf
  170434391483781) (.empty))) (.node (.node (.leaf 54793349646035) (.empty)) (.node (.leaf
  39224520112098) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 26515518082390) (.leaf
  234844198039682)) (.node (.leaf 25350886130821) (.empty))) (.node (.node (.leaf 17478070906193)
  (.empty)) (.node (.leaf 225356428558822) (.empty)))) (.node (.node (.node (.leaf
  178923480549366) (.leaf 158467022431568)) (.node (.leaf 20608077306224) (.empty))) (.node (.node
  (.leaf 251152515515070) (.empty)) (.node (.leaf 535394163288529) (.empty))))) (.node (.node
  (.node (.node (.leaf 33935585054387) (.leaf 330266787712805)) (.node (.leaf 13692370311512)
  (.empty))) (.node (.node (.leaf 133165262656589) (.empty)) (.node (.leaf 59736624562095)
  (.empty)))) (.node (.node (.node (.leaf 39838641695294) (.empty)) (.node (.leaf 70956223094457)
  (.empty))) (.node (.node (.leaf 65722407441342) (.empty)) (.node (.leaf 118355820352444)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 53527749128644) (.leaf
  14531860861357)) (.node (.leaf 18835167698650) (.empty))) (.node (.node (.leaf 67471831047582)
  (.empty)) (.node (.leaf 14892872947564) (.empty)))) (.node (.node (.node (.leaf 32401065980042)
  (.leaf 86080019318120)) (.node (.leaf 15701335543982) (.empty))) (.node (.node (.leaf
  2751448823018903) (.empty)) (.node (.leaf 198085051156872) (.empty))))) (.node (.node (.node
  (.node (.leaf 47490395340794) (.leaf 239705308237857)) (.node (.leaf 96263284853094) (.empty)))
  (.node (.node (.leaf 30056550974954) (.empty)) (.node (.leaf 92471432648818) (.empty)))) (.node
  (.node (.node (.leaf 23034804325346) (.empty)) (.node (.leaf 58893103207216) (.empty))) (.node
  (.node (.leaf 23138723855757) (.empty)) (.node (.leaf 61503623937056) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 23884775317744) (.leaf 28995838083066)) (.node (.leaf
  20393239260430) (.empty))) (.node (.node (.leaf 301724632462830) (.empty)) (.node (.leaf
  85535398053285) (.empty)))) (.node (.node (.node (.leaf 19364424977924) (.leaf
  1588173772482043)) (.node (.leaf 159485116714200) (.empty))) (.node (.node (.leaf
  120670945388712) (.empty)) (.node (.leaf 225512104288799) (.empty))))) (.node (.node (.node
  (.node (.leaf 44911999854723) (.leaf 122450206686748)) (.node (.leaf 21419515551628) (.empty)))
  (.node (.node (.leaf 625617807352100) (.empty)) (.node (.leaf 44962026717081) (.empty)))) (.node
  (.node (.node (.leaf 26454657850868) (.empty)) (.node (.leaf 16712619801332) (.empty))) (.node
  (.node (.leaf 41423058900486) (.empty)) (.node (.leaf 52021516053196) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 131486764324116) (.leaf 17348409897819)) (.node (.leaf
  146537302640987) (.empty))) (.node (.node (.leaf 87205544338690) (.empty)) (.node (.leaf
  309308043565453) (.empty)))) (.node (.node (.node (.leaf 11115465255982) (.leaf
  159607496612729)) (.node (.leaf 29127805735502) (.empty))) (.node (.node (.leaf 128205587021832)
  (.empty)) (.node (.leaf 97243383606129) (.empty))))) (.node (.node (.node (.node (.leaf
  48983923449938) (.leaf 110155551204735)) (.node (.leaf 50188383694773) (.empty))) (.node (.node
  (.leaf 12221618769837) (.empty)) (.node (.leaf 179711297048380) (.empty)))) (.node (.node (.node
  (.leaf 47681401366446) (.empty)) (.node (.leaf 39167501122145) (.empty))) (.node (.node (.leaf
  10265212712308) (.empty)) (.node (.leaf 98972482440031) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 53440570523344) (.leaf 104294469009663)) (.node (.leaf 55564818653429)
  (.empty))) (.node (.node (.leaf 78070621790382) (.empty)) (.node (.leaf 481077386600067)
  (.empty)))) (.node (.node (.node (.leaf 36008074247560) (.leaf 451683179962747)) (.node (.leaf
  10755689277193) (.empty))) (.node (.node (.leaf 41462347970006) (.empty)) (.node (.leaf
  113646716179070) (.empty))))) (.node (.node (.node (.node (.leaf 38183411797823) (.leaf
  189854407634144)) (.node (.leaf 24255217610574) (.empty))) (.node (.node (.leaf 66606605422976)
  (.empty)) (.node (.leaf 123738516588120) (.empty)))) (.node (.node (.node (.leaf 21385360624678)
  (.empty)) (.node (.leaf 17720991228992) (.empty))) (.node (.node (.leaf 43848189859217)
  (.empty)) (.node (.leaf 20332200133824) (.empty)))))))))

/-- Certificate definition `mergedTree11`. -/
def mergedTree11 : NatTree :=
  .node
    (.node (.node mergedSub11_0 mergedSub11_1) (.node mergedSub11_2 mergedSub11_3))
    (.node (.node mergedSub11_4 mergedSub11_5) (.node mergedSub11_6 mergedSub11_7))

theorem mergedTree11_def :
    mergedTree11 =
      .node
        (.node (.node mergedSub11_0 mergedSub11_1) (.node mergedSub11_2 mergedSub11_3))
        (.node (.node mergedSub11_4 mergedSub11_5) (.node mergedSub11_6 mergedSub11_7)) := rfl

end Papers.arxiv_2110_07264
