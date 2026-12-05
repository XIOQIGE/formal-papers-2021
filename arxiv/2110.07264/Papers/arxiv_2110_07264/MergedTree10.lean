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
# Merged incoming-weight quadrant 10 for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `mergedSub10_0`. -/
def mergedSub10_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2893301315308087) (.leaf
  23766828281318)) (.node (.leaf 28856962910575) (.empty))) (.node (.node (.leaf 19835412923692)
  (.empty)) (.node (.leaf 14725906282962) (.empty)))) (.node (.node (.node (.leaf 129431950187671)
  (.leaf 71265962159229)) (.node (.leaf 82172413040360) (.empty))) (.node (.node (.leaf
  122085645820394) (.empty)) (.node (.leaf 134376284833635) (.empty))))) (.node (.node (.node
  (.node (.leaf 134525412139604) (.leaf 49482076479023)) (.node (.leaf 36124395716315) (.empty)))
  (.node (.node (.leaf 124376283967745) (.empty)) (.node (.leaf 51695873117624) (.empty)))) (.node
  (.node (.node (.leaf 58212551011197) (.leaf 1353814193728353)) (.node (.leaf 25406856362235)
  (.empty))) (.node (.node (.leaf 36029639518157) (.empty)) (.node (.leaf 1147202539483948)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 78404926959484) (.leaf 24412624664547))
  (.node (.leaf 159615814302548) (.empty))) (.node (.node (.leaf 205018966357414) (.empty)) (.node
  (.leaf 63781059920718) (.empty)))) (.node (.node (.node (.leaf 14284752772596) (.leaf
  328594913576293)) (.node (.leaf 65753382180757) (.empty))) (.node (.node (.leaf 192718736500532)
  (.empty)) (.node (.leaf 155339664928140) (.empty))))) (.node (.node (.node (.node (.leaf
  627152423643062) (.leaf 57778853841927)) (.node (.leaf 28603261764382) (.empty))) (.node (.node
  (.leaf 26746094123441) (.empty)) (.node (.leaf 223068453945371) (.empty)))) (.node (.node (.node
  (.leaf 15049351886696) (.empty)) (.node (.leaf 25987192646023) (.empty))) (.node (.node (.leaf
  9516932685235) (.empty)) (.node (.leaf 612757591784342) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 60734845646486) (.leaf 11192542263852)) (.node (.leaf
  130277781527636) (.empty))) (.node (.node (.leaf 236978804536436) (.empty)) (.node (.leaf
  55612920176329) (.empty)))) (.node (.node (.node (.leaf 17832696662138) (.leaf 76203498518348))
  (.node (.leaf 7507003380942) (.empty))) (.node (.node (.leaf 149433268803990) (.empty)) (.node
  (.leaf 181133478578778) (.empty))))) (.node (.node (.node (.node (.leaf 33700309898687) (.leaf
  341308347500893)) (.node (.leaf 168459340138965) (.empty))) (.node (.node (.leaf 22716011422227)
  (.empty)) (.node (.leaf 174397548607050) (.empty)))) (.node (.node (.node (.leaf 20021527025184)
  (.empty)) (.node (.leaf 19167386786988) (.empty))) (.node (.node (.leaf 25896036455937)
  (.empty)) (.node (.leaf 22373722760415) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  25144298769872) (.leaf 106892032236183)) (.node (.leaf 59784823579953) (.empty))) (.node (.node
  (.leaf 185952072161531) (.empty)) (.node (.leaf 262032441041280) (.empty)))) (.node (.node
  (.node (.leaf 13641953227749) (.leaf 869252619860551)) (.node (.leaf 99997385774883) (.empty)))
  (.node (.node (.leaf 44086248113098) (.empty)) (.node (.leaf 113053734799950) (.empty)))))
  (.node (.node (.node (.node (.leaf 41485619295480) (.leaf 236565865083775)) (.node (.leaf
  24784704664131) (.empty))) (.node (.node (.leaf 120851344718579) (.empty)) (.node (.leaf
  46501494267438) (.empty)))) (.node (.node (.node (.leaf 25646857674561) (.empty)) (.node (.leaf
  21120903425658) (.empty))) (.node (.node (.leaf 368232786024089) (.empty)) (.node (.leaf
  15577236158548) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  73905602915505) (.leaf 93257383911196)) (.node (.leaf 27964590174262) (.empty))) (.node (.node
  (.leaf 40383627820809) (.empty)) (.node (.leaf 281922444459300) (.empty)))) (.node (.node (.node
  (.leaf 769422793346028) (.leaf 27939229983635)) (.node (.leaf 46945866602233) (.empty))) (.node
  (.node (.leaf 33343026171753) (.empty)) (.node (.leaf 74268622472089) (.empty))))) (.node (.node
  (.node (.node (.leaf 26634398405366) (.leaf 144264705163344)) (.node (.leaf 16369413231144)
  (.empty))) (.node (.node (.leaf 18952274229335) (.empty)) (.node (.leaf 100360862956841)
  (.empty)))) (.node (.node (.node (.leaf 22101267142190) (.leaf 233577732490040)) (.node (.leaf
  92706604500292) (.empty))) (.node (.node (.leaf 172347154491054) (.empty)) (.node (.leaf
  123104966484032) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 71450767899731) (.leaf
  144971079769418)) (.node (.leaf 42596342626227) (.empty))) (.node (.node (.leaf 56174047447598)
  (.empty)) (.node (.leaf 60312567944680) (.empty)))) (.node (.node (.node (.leaf 79026720922096)
  (.leaf 174444358142367)) (.node (.leaf 61438455166833) (.empty))) (.node (.node (.leaf
  358072622682321) (.empty)) (.node (.leaf 46414855158567) (.empty))))) (.node (.node (.node
  (.node (.leaf 23141627608282) (.leaf 77144533553748)) (.node (.leaf 10039444857533) (.empty)))
  (.node (.node (.leaf 18380376290332) (.empty)) (.node (.leaf 17109878705160) (.empty)))) (.node
  (.node (.node (.leaf 20293621992324) (.empty)) (.node (.leaf 506510977098090) (.empty))) (.node
  (.node (.leaf 35417987933409) (.empty)) (.node (.leaf 103158604887660) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 84436951755859) (.leaf 102826301596646)) (.node (.leaf
  93652466329198) (.empty))) (.node (.node (.leaf 470472092137131) (.empty)) (.node (.leaf
  42136374667741) (.empty)))) (.node (.node (.node (.leaf 89327649842485) (.leaf 183123386475167))
  (.node (.leaf 7606629214386) (.empty))) (.node (.node (.leaf 244508389792154) (.empty)) (.node
  (.leaf 89597454965213) (.empty))))) (.node (.node (.node (.node (.leaf 49353455533232) (.leaf
  96805531489356)) (.node (.leaf 12335139617263) (.empty))) (.node (.node (.leaf 330886585000833)
  (.empty)) (.node (.leaf 62110863821440) (.empty)))) (.node (.node (.node (.leaf 23673847273496)
  (.empty)) (.node (.leaf 137465302501111) (.empty))) (.node (.node (.leaf 23198415192230)
  (.empty)) (.node (.leaf 27656398383609) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  74520524870047) (.leaf 30208027730960)) (.node (.leaf 37518950361361) (.empty))) (.node (.node
  (.leaf 111897447086066) (.empty)) (.node (.leaf 111339202660292) (.empty)))) (.node (.node
  (.node (.leaf 30850369332864) (.leaf 504523337374106)) (.node (.leaf 23590910511487) (.empty)))
  (.node (.node (.leaf 109851306222751) (.empty)) (.node (.leaf 386560937465884) (.empty)))))
  (.node (.node (.node (.node (.leaf 29537642129181) (.leaf 658081643998748)) (.node (.leaf
  24131531416809) (.empty))) (.node (.node (.leaf 163668694273513) (.empty)) (.node (.leaf
  40945414242720) (.empty)))) (.node (.node (.node (.leaf 36554571331544) (.empty)) (.node (.leaf
  47660245828894) (.empty))) (.node (.node (.leaf 41450674322780) (.empty)) (.node (.leaf
  27726537466532) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  152367704086420) (.leaf 44608792601966)) (.node (.leaf 210531463725561) (.empty))) (.node (.node
  (.leaf 22834682845430) (.empty)) (.node (.leaf 14808748294064) (.empty)))) (.node (.node (.node
  (.leaf 257126117585166) (.leaf 36730505586798)) (.node (.leaf 14917544009264) (.empty))) (.node
  (.node (.leaf 133486782033334) (.empty)) (.node (.leaf 22541875693729) (.empty))))) (.node
  (.node (.node (.node (.leaf 23151253611660) (.leaf 183422709836748)) (.node (.leaf
  22652275258812) (.empty))) (.node (.node (.leaf 51830228937068) (.empty)) (.node (.leaf
  58149690563155) (.empty)))) (.node (.node (.node (.leaf 26564155716404) (.leaf
  1562905844842193)) (.node (.leaf 29972430424356) (.empty))) (.node (.node (.leaf
  470981805530635) (.empty)) (.node (.leaf 116890647636878) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 25345979404734) (.leaf 25377227950750)) (.node (.leaf 62959907265458)
  (.empty))) (.node (.node (.leaf 25069443654992) (.empty)) (.node (.leaf 31187850678404)
  (.empty)))) (.node (.node (.node (.leaf 21027305432291) (.leaf 421117646812787)) (.node (.leaf
  22847764036213) (.empty))) (.node (.node (.leaf 2277305849137216) (.empty)) (.node (.leaf
  33042660600113) (.empty))))) (.node (.node (.node (.node (.leaf 89933191391625) (.leaf
  493664093524605)) (.node (.leaf 19289297018832) (.empty))) (.node (.node (.leaf 25121272124078)
  (.empty)) (.node (.leaf 43684785825156) (.empty)))) (.node (.node (.node (.leaf 115274254798391)
  (.empty)) (.node (.leaf 33729891808099) (.empty))) (.node (.node (.leaf 26231578061401)
  (.empty)) (.node (.leaf 75401135147702) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 497642604092197) (.leaf 46460011589033)) (.node (.leaf 62096209606634) (.empty))) (.node
  (.node (.leaf 203326403691256) (.empty)) (.node (.leaf 74006406192600) (.empty)))) (.node (.node
  (.node (.leaf 39926703826913) (.leaf 80069327327383)) (.node (.leaf 8200026625327) (.empty)))
  (.node (.node (.leaf 133527365429793) (.empty)) (.node (.leaf 244762997773623) (.empty)))))
  (.node (.node (.node (.node (.leaf 52537412453945) (.leaf 517067054276007)) (.node (.leaf
  38873859182164) (.empty))) (.node (.node (.leaf 11656746810816) (.empty)) (.node (.leaf
  395971448521644) (.empty)))) (.node (.node (.node (.leaf 58876794949906) (.empty)) (.node (.leaf
  29553751804382) (.empty))) (.node (.node (.leaf 10977088016659) (.empty)) (.node (.leaf
  16668116702713) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 27788405433392) (.leaf
  19485723808305)) (.node (.leaf 18914529570518) (.empty))) (.node (.node (.leaf 60562275091199)
  (.empty)) (.node (.leaf 17723752440976768) (.empty)))) (.node (.node (.node (.leaf
  30898309694199) (.leaf 142657381855941)) (.node (.leaf 24599391321211) (.empty))) (.node (.node
  (.leaf 57980969543052) (.empty)) (.node (.leaf 97920139246948) (.empty))))) (.node (.node (.node
  (.node (.leaf 16117030734484) (.leaf 844883981452061)) (.node (.leaf 29798925868566) (.empty)))
  (.node (.node (.leaf 48553443302334) (.empty)) (.node (.leaf 209744933690188) (.empty)))) (.node
  (.node (.node (.leaf 63573285444123) (.empty)) (.node (.leaf 38298718993042) (.empty))) (.node
  (.node (.leaf 60346458170932) (.empty)) (.node (.leaf 89328939343176) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 71643198851003) (.leaf 115435915401682)) (.node
  (.leaf 82850843530866) (.empty))) (.node (.node (.leaf 73350655187065) (.empty)) (.node (.leaf
  38201859283781) (.empty)))) (.node (.node (.node (.leaf 122694118494100) (.leaf
  104952898938976)) (.node (.leaf 16143013069118) (.empty))) (.node (.node (.leaf 284626728413169)
  (.empty)) (.node (.leaf 105605965084296) (.empty))))) (.node (.node (.node (.node (.leaf
  37360136655674) (.leaf 351044869352590)) (.node (.leaf 15063893883475) (.empty))) (.node (.node
  (.leaf 21784890108405) (.empty)) (.node (.leaf 39904180995370) (.empty)))) (.node (.node (.node
  (.leaf 58284290348158) (.leaf 823759475544760)) (.node (.leaf 11756872426544) (.empty))) (.node
  (.node (.leaf 69376413642173) (.empty)) (.node (.leaf 148418183305928) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 107314445520755) (.leaf 256369502302671)) (.node (.leaf
  31723842284097) (.empty))) (.node (.node (.leaf 43237291148145) (.empty)) (.node (.leaf
  105668711648476) (.empty)))) (.node (.node (.node (.leaf 236475749966185) (.leaf
  190889295826356)) (.node (.leaf 70456330473380) (.empty))) (.node (.node (.leaf 37421049525752)
  (.empty)) (.node (.leaf 32060252612902) (.empty))))) (.node (.node (.node (.node (.leaf
  23944065086928) (.leaf 73262612497492)) (.node (.leaf 9909236519755) (.empty))) (.node (.node
  (.leaf 266255665856005) (.empty)) (.node (.leaf 60984845625380) (.empty)))) (.node (.node (.node
  (.leaf 63298732596380) (.empty)) (.node (.leaf 30000899460879) (.empty))) (.node (.node (.leaf
  38716932560849) (.empty)) (.node (.leaf 53757108326048) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 88987691173899) (.leaf 48668617263750)) (.node (.leaf
  55451010285756) (.empty))) (.node (.node (.leaf 63442720492036) (.empty)) (.node (.leaf
  30721326442575) (.empty)))) (.node (.node (.node (.leaf 9053066680392) (.leaf 84976104036070))
  (.node (.leaf 395234323842409) (.empty))) (.node (.node (.leaf 190476551421546) (.empty)) (.node
  (.leaf 73504491010970) (.empty))))) (.node (.node (.node (.node (.leaf 272119644764871) (.leaf
  47342923808064)) (.node (.leaf 52716493537619) (.empty))) (.node (.node (.leaf 62678354427625)
  (.empty)) (.node (.leaf 46187517924766) (.empty)))) (.node (.node (.node (.leaf 14117364765026)
  (.empty)) (.node (.leaf 52372323676656) (.empty))) (.node (.node (.leaf 65084276122732)
  (.empty)) (.node (.leaf 50386633858067) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  106221683554375) (.leaf 104445058146625)) (.node (.leaf 34896285078323) (.empty))) (.node (.node
  (.leaf 87948389463511) (.empty)) (.node (.leaf 73579812614879) (.empty)))) (.node (.node (.node
  (.leaf 16845721028780) (.leaf 172750259375308)) (.node (.leaf 23177843071596) (.empty))) (.node
  (.node (.leaf 101473751663678) (.empty)) (.node (.leaf 498682737518609) (.empty))))) (.node
  (.node (.node (.node (.leaf 32264405449137) (.leaf 46224989055183)) (.node (.leaf
  143602534221102) (.empty))) (.node (.node (.leaf 301781297502719) (.empty)) (.node (.leaf
  49025774058686) (.empty)))) (.node (.node (.node (.leaf 28353862987751) (.empty)) (.node (.leaf
  17242102166792) (.empty))) (.node (.node (.leaf 13265758468703) (.empty)) (.node (.leaf
  10311044454320) (.empty)))))))))

/-- Certificate definition `mergedSub10_1`. -/
def mergedSub10_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 433721755431216) (.leaf
  20887574737074)) (.node (.leaf 54948861128585) (.empty))) (.node (.node (.leaf 649300277277424)
  (.empty)) (.node (.leaf 23641133925092) (.empty)))) (.node (.node (.node (.leaf 19085489758412)
  (.leaf 2069725741820569)) (.node (.leaf 12859548269541) (.empty))) (.node (.node (.leaf
  25241310253292) (.empty)) (.node (.leaf 16964354643215) (.empty))))) (.node (.node (.node (.node
  (.leaf 33573024576862) (.leaf 484906196600582)) (.node (.leaf 53345006294544) (.empty))) (.node
  (.node (.leaf 61602005494166) (.empty)) (.node (.leaf 289656959308386) (.empty)))) (.node (.node
  (.node (.leaf 18012571785484) (.leaf 364772247038160)) (.node (.leaf 19848669590132) (.empty)))
  (.node (.node (.leaf 92037938161178) (.empty)) (.node (.leaf 128889131411606) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 85524408874250) (.leaf 93247893085150)) (.node (.leaf
  561905085486825) (.empty))) (.node (.node (.leaf 204687720847030) (.empty)) (.node (.leaf
  55718208011067) (.empty)))) (.node (.node (.node (.leaf 36987292452096) (.leaf 540097977644190))
  (.node (.leaf 16095849846688) (.empty))) (.node (.node (.leaf 120198685830556) (.empty)) (.node
  (.leaf 52418329458678) (.empty))))) (.node (.node (.node (.node (.leaf 62577977887975) (.leaf
  270342494197323)) (.node (.leaf 15799593766283) (.empty))) (.node (.node (.leaf 59753797454065)
  (.empty)) (.node (.leaf 390051474886508) (.empty)))) (.node (.node (.node (.leaf
  140819490478180) (.empty)) (.node (.leaf 29339326054431) (.empty))) (.node (.node (.leaf
  21004565866058) (.empty)) (.node (.leaf 23379459535797) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 43063855243274) (.leaf 15422036645647)) (.node (.leaf
  41903248684582) (.empty))) (.node (.node (.leaf 538413113429513) (.empty)) (.node (.leaf
  59190140215877) (.empty)))) (.node (.node (.node (.leaf 39510832341698) (.leaf 44754379463514))
  (.node (.leaf 163249488570845) (.empty))) (.node (.node (.leaf 123126771715144) (.empty)) (.node
  (.leaf 85568479431970) (.empty))))) (.node (.node (.node (.node (.leaf 58932561268457) (.leaf
  78081471696826)) (.node (.leaf 14043381666011) (.empty))) (.node (.node (.leaf 14010151452350)
  (.empty)) (.node (.leaf 247682804131564) (.empty)))) (.node (.node (.node (.leaf 23561174645118)
  (.empty)) (.node (.leaf 138383643821615) (.empty))) (.node (.node (.leaf 36848811629278)
  (.empty)) (.node (.leaf 46893351594997) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  68739818634191) (.leaf 21521913974161)) (.node (.leaf 27689196632597) (.empty))) (.node (.node
  (.leaf 39221125804206) (.empty)) (.node (.leaf 136755964612030) (.empty)))) (.node (.node (.node
  (.leaf 19754830930462) (.leaf 91242325105898)) (.node (.leaf 76641943805996) (.empty))) (.node
  (.node (.leaf 64313380818604) (.empty)) (.node (.leaf 369330991708902) (.empty))))) (.node
  (.node (.node (.node (.leaf 27197188040988) (.leaf 249920582999002)) (.node (.leaf
  21122804302357) (.empty))) (.node (.node (.leaf 102306230453693) (.empty)) (.node (.leaf
  47839444750414) (.empty)))) (.node (.node (.node (.leaf 47499347128407) (.empty)) (.node (.leaf
  35714994926715) (.empty))) (.node (.node (.leaf 33380923831314) (.empty)) (.node (.leaf
  87795637687769) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  1526514401219961) (.leaf 21304841198626)) (.node (.leaf 13689566415064) (.empty))) (.node (.node
  (.leaf 38653029740601) (.empty)) (.node (.leaf 29603801673635) (.empty)))) (.node (.node (.node
  (.leaf 211322854363690) (.leaf 53800380977930)) (.node (.leaf 19795594197878) (.empty))) (.node
  (.node (.leaf 61493943415457) (.empty)) (.node (.leaf 360520905989147) (.empty))))) (.node
  (.node (.node (.node (.leaf 72500807221094) (.leaf 289684546589998)) (.node (.leaf
  25413058082650) (.empty))) (.node (.node (.leaf 69106641384213) (.empty)) (.node (.leaf
  46418194185322) (.empty)))) (.node (.node (.node (.leaf 27440090894913) (.leaf
  1442171353533420)) (.node (.leaf 90235552712692) (.empty))) (.node (.node (.leaf 68880774453054)
  (.empty)) (.node (.leaf 104916720698113) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  419792895195028) (.leaf 71497924100540)) (.node (.leaf 26923101057640) (.empty))) (.node (.node
  (.leaf 61914583035688) (.empty)) (.node (.leaf 158416323248066) (.empty)))) (.node (.node (.node
  (.leaf 13267427338377) (.leaf 262904793547049)) (.node (.leaf 137124251912666) (.empty))) (.node
  (.node (.leaf 59963122604988) (.empty)) (.node (.leaf 155570377963770) (.empty))))) (.node
  (.node (.node (.node (.leaf 243771957571932) (.leaf 90565163079936)) (.node (.leaf
  25694431278615) (.empty))) (.node (.node (.leaf 145383534485285) (.empty)) (.node (.leaf
  101056304142456) (.empty)))) (.node (.node (.node (.leaf 11449755017048) (.empty)) (.node (.leaf
  16499111763064) (.empty))) (.node (.node (.leaf 18649968080184) (.empty)) (.node (.leaf
  453483601392778) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 37865775499760)
  (.leaf 45232941530392)) (.node (.leaf 52165263826462) (.empty))) (.node (.node (.leaf
  57433960535355) (.empty)) (.node (.leaf 39778945737952) (.empty)))) (.node (.node (.node (.leaf
  57757463386999) (.leaf 53927746264837)) (.node (.leaf 11353548268301) (.empty))) (.node (.node
  (.leaf 5750850935383771) (.empty)) (.node (.leaf 91117540209482) (.empty))))) (.node (.node
  (.node (.node (.leaf 94636122971042) (.leaf 92782318095636)) (.node (.leaf 10107124326629)
  (.empty))) (.node (.node (.leaf 11317340448242) (.empty)) (.node (.leaf 25612230493752)
  (.empty)))) (.node (.node (.node (.leaf 27514559816602) (.empty)) (.node (.leaf 116473835325925)
  (.empty))) (.node (.node (.leaf 78894658581289) (.empty)) (.node (.leaf 41380098400478)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 39321640131763) (.leaf 105009081549672))
  (.node (.leaf 29073311313964) (.empty))) (.node (.node (.leaf 130475900703068) (.empty)) (.node
  (.leaf 66950318010082) (.empty)))) (.node (.node (.node (.leaf 58162722010806) (.leaf
  105873854319330)) (.node (.leaf 104513640820806) (.empty))) (.node (.node (.leaf
  168254764920239) (.empty)) (.node (.leaf 99740766564596) (.empty))))) (.node (.node (.node
  (.node (.leaf 76704356269606) (.leaf 44922881476490)) (.node (.leaf 25047878078646) (.empty)))
  (.node (.node (.leaf 207422836517226) (.empty)) (.node (.leaf 65577385390515) (.empty)))) (.node
  (.node (.node (.leaf 21994980712421) (.empty)) (.node (.leaf 27089177592694) (.empty))) (.node
  (.node (.leaf 572597319953368) (.empty)) (.node (.leaf 31045792684284) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 216959217359660) (.leaf 50310530809407))
  (.node (.leaf 33683095535992) (.empty))) (.node (.node (.leaf 47129295263972) (.empty)) (.node
  (.leaf 149970455049019) (.empty)))) (.node (.node (.node (.leaf 57105425278166) (.leaf
  85851963985910)) (.node (.leaf 15014124703005) (.empty))) (.node (.node (.leaf 65576361741240)
  (.empty)) (.node (.leaf 113124893198458) (.empty))))) (.node (.node (.node (.node (.leaf
  31041998060369) (.leaf 382538642861623)) (.node (.leaf 198891548989557) (.empty))) (.node (.node
  (.leaf 29315450506523) (.empty)) (.node (.leaf 63530070636221) (.empty)))) (.node (.node (.node
  (.leaf 11422734675955) (.leaf 219087950485582)) (.node (.leaf 11046727861248) (.empty))) (.node
  (.node (.leaf 96317189840509) (.empty)) (.node (.leaf 43599796139550) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 70090464847500) (.leaf 46043395327102)) (.node (.leaf
  240159979568970) (.empty))) (.node (.node (.leaf 82126992770292) (.empty)) (.node (.leaf
  91503312478712) (.empty)))) (.node (.node (.node (.leaf 18944101812067) (.leaf 381759107836773))
  (.node (.leaf 37939112074830) (.empty))) (.node (.node (.leaf 157659831844289) (.empty)) (.node
  (.leaf 22952748094528) (.empty))))) (.node (.node (.node (.node (.leaf 34454054776542) (.leaf
  267737539286811)) (.node (.leaf 45209916452166) (.empty))) (.node (.node (.leaf 22758057760205)
  (.empty)) (.node (.leaf 130877473294944) (.empty)))) (.node (.node (.node (.leaf 11079784325857)
  (.empty)) (.node (.leaf 17370886216323) (.empty))) (.node (.node (.leaf 110290623537300)
  (.empty)) (.node (.leaf 44664251217080) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 36228974240605) (.leaf 101338011147113)) (.node (.leaf 22972966486914) (.empty))) (.node
  (.node (.leaf 89364836442829) (.empty)) (.node (.leaf 97175115990957) (.empty)))) (.node (.node
  (.node (.leaf 193845145841708) (.leaf 115457254825589)) (.node (.leaf 6416321089248) (.empty)))
  (.node (.node (.leaf 915322533861886) (.empty)) (.node (.leaf 74090912568156) (.empty)))))
  (.node (.node (.node (.node (.leaf 77902738335804) (.leaf 139436603376597)) (.node (.leaf
  15641342743317) (.empty))) (.node (.node (.leaf 15814250410253) (.empty)) (.node (.leaf
  71315969670298) (.empty)))) (.node (.node (.node (.leaf 28438861459812) (.empty)) (.node (.leaf
  58955334561933) (.empty))) (.node (.node (.leaf 30668056705640) (.empty)) (.node (.leaf
  330939250154117) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 29145558028332) (.leaf
  156038862628384)) (.node (.leaf 20575556164275) (.empty))) (.node (.node (.leaf 36548671591821)
  (.empty)) (.node (.leaf 193731707519886) (.empty)))) (.node (.node (.node (.leaf
  1617431219543743) (.leaf 96123425393406)) (.node (.leaf 39480068310537) (.empty))) (.node (.node
  (.leaf 57166674711688) (.empty)) (.node (.leaf 78212300658797) (.empty))))) (.node (.node (.node
  (.node (.leaf 118331107377009) (.leaf 95025086752172)) (.node (.leaf 19722827263608) (.empty)))
  (.node (.node (.leaf 79734415367658) (.empty)) (.node (.leaf 20641633012806) (.empty)))) (.node
  (.node (.node (.leaf 36904650191306) (.empty)) (.node (.leaf 72269021654883) (.empty))) (.node
  (.node (.leaf 71062149902491) (.empty)) (.node (.leaf 109145347898729) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 85180921082257) (.leaf 31545327220525)) (.node
  (.leaf 98327434232959) (.empty))) (.node (.node (.leaf 87025109310355) (.empty)) (.node (.leaf
  24679367728433) (.empty)))) (.node (.node (.node (.leaf 36147225962540) (.leaf 47929069740175))
  (.node (.leaf 45031435695316) (.empty))) (.node (.node (.leaf 493564109535242) (.empty)) (.node
  (.leaf 251902385870909) (.empty))))) (.node (.node (.node (.node (.leaf 27717057064825) (.leaf
  60191413597589)) (.node (.leaf 11762902915686) (.empty))) (.node (.node (.leaf 926478326985113)
  (.empty)) (.node (.leaf 25031567099229) (.empty)))) (.node (.node (.node (.leaf 14681553152273)
  (.empty)) (.node (.leaf 24359504389366) (.empty))) (.node (.node (.leaf 25117790362068)
  (.empty)) (.node (.leaf 48970992351416) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  110499933190080) (.leaf 62482125892991)) (.node (.leaf 30691460530571) (.empty))) (.node (.node
  (.leaf 54809306632561) (.empty)) (.node (.leaf 60173528455086) (.empty)))) (.node (.node (.node
  (.leaf 15414627200867) (.leaf 1771055538542580)) (.node (.leaf 71253723714946) (.empty))) (.node
  (.node (.leaf 88947558216274) (.empty)) (.node (.leaf 474124238168129) (.empty))))) (.node
  (.node (.node (.node (.leaf 50326986601809) (.leaf 508000598389418)) (.node (.leaf
  43939960607738) (.empty))) (.node (.node (.leaf 726082061196320) (.empty)) (.node (.leaf
  23432541535605) (.empty)))) (.node (.node (.node (.leaf 16724602224984) (.empty)) (.node (.leaf
  25751288433441) (.empty))) (.node (.node (.leaf 10884492159341) (.empty)) (.node (.leaf
  41263069470561) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 245768955085343)
  (.leaf 34796524993403)) (.node (.leaf 196663273122732) (.empty))) (.node (.node (.leaf
  29514668404486) (.empty)) (.node (.leaf 127310047237837) (.empty)))) (.node (.node (.node (.leaf
  13155366772288) (.leaf 85999724896152)) (.node (.leaf 18819661533848) (.empty))) (.node (.node
  (.leaf 220073257970210) (.empty)) (.node (.leaf 121182555272073) (.empty))))) (.node (.node
  (.node (.node (.leaf 101239236056474) (.leaf 63994482568208)) (.node (.leaf 20022058283386)
  (.empty))) (.node (.node (.leaf 21210767457388) (.empty)) (.node (.leaf 153622433087261)
  (.empty)))) (.node (.node (.node (.leaf 22850637152570) (.empty)) (.node (.leaf 46016252911611)
  (.empty))) (.node (.node (.leaf 57855573829756) (.empty)) (.node (.leaf 36761785120737)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 32976599938316) (.leaf 79369896331883))
  (.node (.leaf 22488616799215) (.empty))) (.node (.node (.leaf 74435755008374) (.empty)) (.node
  (.leaf 1016269218289877) (.empty)))) (.node (.node (.node (.leaf 33457112409418) (.leaf
  306470184109244)) (.node (.leaf 18535696183364) (.empty))) (.node (.node (.leaf 44555754842163)
  (.empty)) (.node (.leaf 376818702393901) (.empty))))) (.node (.node (.node (.node (.leaf
  118274271687320) (.leaf 60432746954847)) (.node (.leaf 159358105441122) (.empty))) (.node (.node
  (.leaf 47351997569255) (.empty)) (.node (.leaf 20624076098280) (.empty)))) (.node (.node (.node
  (.leaf 34203683895299) (.empty)) (.node (.leaf 76331462879176) (.empty))) (.node (.node (.leaf
  52426063055397) (.empty)) (.node (.leaf 27568480810832) (.empty)))))))))

/-- Certificate definition `mergedSub10_2`. -/
def mergedSub10_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1244919845070902) (.leaf
  38477575121091)) (.node (.leaf 37465665555844) (.empty))) (.node (.node (.leaf 18182554931737)
  (.empty)) (.node (.leaf 38989727983044) (.empty)))) (.node (.node (.node (.leaf 21105384271933)
  (.leaf 245316183347675)) (.node (.leaf 120874114712696) (.empty))) (.node (.node (.leaf
  61433309190855) (.empty)) (.node (.leaf 87073618172802) (.empty))))) (.node (.node (.node (.node
  (.leaf 34573291055720) (.leaf 41829496992947)) (.node (.leaf 531008066273800) (.empty))) (.node
  (.node (.leaf 59911718868577) (.empty)) (.node (.leaf 47605586532936) (.empty)))) (.node (.node
  (.node (.leaf 22615505626016) (.leaf 575880358445517)) (.node (.leaf 14160238116451) (.empty)))
  (.node (.node (.leaf 56266907615443) (.empty)) (.node (.leaf 146805048243662) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 77272861530347) (.leaf 18553040867311)) (.node (.leaf
  215482480871480) (.empty))) (.node (.node (.leaf 79318906042792) (.empty)) (.node (.leaf
  35857034383240) (.empty)))) (.node (.node (.node (.leaf 31735583222590) (.leaf
  1182690030516991)) (.node (.leaf 78647290219865) (.empty))) (.node (.node (.leaf 66513573049019)
  (.empty)) (.node (.leaf 71163931458956) (.empty))))) (.node (.node (.node (.node (.leaf
  25641689036466) (.leaf 48265360713993)) (.node (.leaf 74318089316387) (.empty))) (.node (.node
  (.leaf 52735299250556) (.empty)) (.node (.leaf 538107097486545) (.empty)))) (.node (.node (.node
  (.leaf 10947488584010) (.empty)) (.node (.leaf 15240379133355) (.empty))) (.node (.node (.leaf
  14999041248033) (.empty)) (.node (.leaf 38377260709070) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 63639698043610) (.leaf 63544610449580)) (.node (.leaf
  15560345528183) (.empty))) (.node (.node (.leaf 515113736564079) (.empty)) (.node (.leaf
  96144976970327) (.empty)))) (.node (.node (.node (.leaf 102779327319511) (.leaf 83905963580828))
  (.node (.leaf 9834455142366) (.empty))) (.node (.node (.leaf 125011270425981) (.empty)) (.node
  (.leaf 88349805436590) (.empty))))) (.node (.node (.node (.node (.leaf 84465004631985) (.leaf
  205994557486074)) (.node (.leaf 21723380441206) (.empty))) (.node (.node (.leaf 55249929749738)
  (.empty)) (.node (.leaf 64940566900020) (.empty)))) (.node (.node (.node (.leaf 75174473571740)
  (.empty)) (.node (.leaf 54894255505663) (.empty))) (.node (.node (.leaf 49884054498373)
  (.empty)) (.node (.leaf 59818600225374) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  32464118363322) (.leaf 527245312077738)) (.node (.leaf 15965812879804) (.empty))) (.node (.node
  (.leaf 53465923578060) (.empty)) (.node (.leaf 144620803935034) (.empty)))) (.node (.node (.node
  (.leaf 291693819637615) (.leaf 303354615496329)) (.node (.leaf 16563164163900) (.empty))) (.node
  (.node (.leaf 45427994343990) (.empty)) (.node (.leaf 213707330738780) (.empty))))) (.node
  (.node (.node (.node (.leaf 18932104449845) (.leaf 136470473456806)) (.node (.leaf
  11003538690056) (.empty))) (.node (.node (.leaf 195710925034240) (.empty)) (.node (.leaf
  199500403502320) (.empty)))) (.node (.node (.node (.leaf 24038130039740) (.empty)) (.node (.leaf
  29852730881190) (.empty))) (.node (.node (.leaf 66252692614444) (.empty)) (.node (.leaf
  210758030249442) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  125617555408084) (.leaf 66163396409278)) (.node (.leaf 21064578592679) (.empty))) (.node (.node
  (.leaf 21909832497512) (.empty)) (.node (.leaf 18858131285071) (.empty)))) (.node (.node (.node
  (.leaf 600228704684846) (.leaf 54858560457531)) (.node (.leaf 41981841577019) (.empty))) (.node
  (.node (.leaf 204214307813115) (.empty)) (.node (.leaf 19588628916912) (.empty))))) (.node
  (.node (.node (.node (.leaf 36120063085112) (.leaf 188776671948413)) (.node (.leaf
  7792867741795) (.empty))) (.node (.node (.leaf 81575741550544) (.empty)) (.node (.leaf
  116420882471792) (.empty)))) (.node (.node (.node (.leaf 15509268088644) (.leaf
  8035460627470932)) (.node (.leaf 34623883336825) (.empty))) (.node (.node (.leaf 69256668916229)
  (.empty)) (.node (.leaf 108321727276255) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  60688113473140) (.leaf 27671959435205)) (.node (.leaf 30536693246781) (.empty))) (.node (.node
  (.leaf 35580509287295) (.empty)) (.node (.leaf 74778842419989) (.empty)))) (.node (.node (.node
  (.leaf 13130093705936) (.leaf 154097634258103)) (.node (.leaf 55659229486798) (.empty))) (.node
  (.node (.leaf 3260290306247790) (.empty)) (.node (.leaf 41552130029592) (.empty))))) (.node
  (.node (.node (.node (.leaf 158944636756756) (.leaf 107745955277413)) (.node (.leaf
  25490178776116) (.empty))) (.node (.node (.leaf 220146835145940) (.empty)) (.node (.leaf
  19593872673834) (.empty)))) (.node (.node (.node (.leaf 28760135364331) (.empty)) (.node (.leaf
  15269078951510) (.empty))) (.node (.node (.leaf 26669539768652) (.empty)) (.node (.leaf
  253703939890726) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 98552470795026)
  (.leaf 104243713722703)) (.node (.leaf 95072251095718) (.empty))) (.node (.node (.leaf
  180105165624680) (.empty)) (.node (.leaf 140075049142799) (.empty)))) (.node (.node (.node
  (.leaf 25363641432967) (.leaf 40228965367742)) (.node (.leaf 25166600278043) (.empty))) (.node
  (.node (.leaf 532750560612306) (.empty)) (.node (.leaf 108164434915769) (.empty))))) (.node
  (.node (.node (.node (.leaf 39351509762432) (.leaf 147510592521604)) (.node (.leaf
  9705642407581) (.empty))) (.node (.node (.leaf 15339093767568) (.empty)) (.node (.leaf
  143576427325363) (.empty)))) (.node (.node (.node (.leaf 39446169795626) (.empty)) (.node (.leaf
  231869579916369) (.empty))) (.node (.node (.leaf 8865142502605) (.empty)) (.node (.leaf
  36015291057984) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 43938378815793) (.leaf
  47285915070082)) (.node (.leaf 26829023738044) (.empty))) (.node (.node (.leaf 24652447306614)
  (.empty)) (.node (.leaf 1494960528399427) (.empty)))) (.node (.node (.node (.leaf
  37908188111569) (.leaf 60341743831497)) (.node (.leaf 31756616804052) (.empty))) (.node (.node
  (.leaf 58490440422194) (.empty)) (.node (.leaf 166569769904507) (.empty))))) (.node (.node
  (.node (.node (.leaf 98863053371660) (.leaf 142852603783880)) (.node (.leaf 32535270636312)
  (.empty))) (.node (.node (.leaf 59766153048108) (.empty)) (.node (.leaf 26188442044633)
  (.empty)))) (.node (.node (.node (.leaf 31299995001555) (.empty)) (.node (.leaf 23449816200714)
  (.empty))) (.node (.node (.leaf 81600553809240) (.empty)) (.node (.leaf 64128183046748)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 305712310543891)
  (.leaf 28700599422120)) (.node (.leaf 93196215276004) (.empty))) (.node (.node (.leaf
  18655428913193) (.empty)) (.node (.leaf 50765881051620) (.empty)))) (.node (.node (.node (.leaf
  180018498465730) (.leaf 46653405638280)) (.node (.leaf 22821051672325) (.empty))) (.node (.node
  (.leaf 46991493805828) (.empty)) (.node (.leaf 462062157048076) (.empty))))) (.node (.node
  (.node (.node (.leaf 95346260145129) (.leaf 760783333764380)) (.node (.leaf 11331360349601)
  (.empty))) (.node (.node (.leaf 41565865470969) (.empty)) (.node (.leaf 48481177032738)
  (.empty)))) (.node (.node (.node (.leaf 23405502007453) (.leaf 904233032614993)) (.node (.leaf
  23510678197988) (.empty))) (.node (.node (.leaf 80157841004577) (.empty)) (.node (.leaf
  265233105026189) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 170301197718019) (.leaf
  25378310546154)) (.node (.leaf 67199429653199) (.empty))) (.node (.node (.leaf 52808217406372)
  (.empty)) (.node (.leaf 70726882543570) (.empty)))) (.node (.node (.node (.leaf 15046072428930)
  (.leaf 673683885188719)) (.node (.leaf 31874983316737) (.empty))) (.node (.node (.leaf
  106991370127449) (.empty)) (.node (.leaf 116623728902056) (.empty))))) (.node (.node (.node
  (.node (.leaf 341645452773064) (.leaf 235553368292724)) (.node (.leaf 16019407493418) (.empty)))
  (.node (.node (.leaf 39727888342768) (.empty)) (.node (.leaf 90770260530108) (.empty)))) (.node
  (.node (.node (.leaf 38379703299931) (.empty)) (.node (.leaf 13356028223372) (.empty))) (.node
  (.node (.leaf 78271116928331) (.empty)) (.node (.leaf 107205413360176) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 73331335336831) (.leaf 49492207766035)) (.node (.leaf
  268298821916346) (.empty))) (.node (.node (.leaf 159660870171183) (.empty)) (.node (.leaf
  159320287654386) (.empty)))) (.node (.node (.node (.leaf 22755989721489) (.leaf 75308743800243))
  (.node (.leaf 20835912561455) (.empty))) (.node (.node (.leaf 836880852864866) (.empty)) (.node
  (.leaf 49702976845981) (.empty))))) (.node (.node (.node (.node (.leaf 23356239966150) (.leaf
  340369900868800)) (.node (.leaf 38978914822317) (.empty))) (.node (.node (.leaf 44407448848500)
  (.empty)) (.node (.leaf 40681601872585) (.empty)))) (.node (.node (.node (.leaf 59744506974553)
  (.empty)) (.node (.leaf 50220883357132) (.empty))) (.node (.node (.leaf 112833485552513)
  (.empty)) (.node (.leaf 29941146644411) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  30093212630272) (.leaf 89351060731696)) (.node (.leaf 16829274446412) (.empty))) (.node (.node
  (.leaf 67239169529752) (.empty)) (.node (.leaf 995166667838818) (.empty)))) (.node (.node (.node
  (.leaf 144094908112407) (.leaf 262959363197995)) (.node (.leaf 46257212143099) (.empty))) (.node
  (.node (.leaf 54278146095273) (.empty)) (.node (.leaf 73269543683685) (.empty))))) (.node (.node
  (.node (.node (.leaf 11449196384429) (.leaf 98905359224725)) (.node (.leaf 12726463090320)
  (.empty))) (.node (.node (.leaf 37937829098230) (.empty)) (.node (.leaf 15773007758606)
  (.empty)))) (.node (.node (.node (.leaf 37302206360139) (.empty)) (.node (.leaf 39756940278867)
  (.empty))) (.node (.node (.leaf 3989805931738192) (.empty)) (.node (.leaf 20020667887568)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 80091682139835) (.leaf
  27340309537495)) (.node (.leaf 27284652826800) (.empty))) (.node (.node (.leaf 35450444651130)
  (.empty)) (.node (.leaf 22399557546864) (.empty)))) (.node (.node (.node (.leaf 171236342620070)
  (.leaf 54573983357413)) (.node (.leaf 80391289969438) (.empty))) (.node (.node (.leaf
  310204812635405) (.empty)) (.node (.leaf 45588225981938) (.empty))))) (.node (.node (.node
  (.node (.leaf 40527838101813) (.leaf 81220699937655)) (.node (.leaf 12066597481538) (.empty)))
  (.node (.node (.leaf 38986650947474) (.empty)) (.node (.leaf 34747339936629) (.empty)))) (.node
  (.node (.node (.leaf 14279930889450) (.leaf 2594831338685793)) (.node (.leaf 146707249882259)
  (.empty))) (.node (.node (.leaf 46495926462000) (.empty)) (.node (.leaf 91910739846195)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 334669447312828) (.leaf 15528445704338))
  (.node (.leaf 50590722675901) (.empty))) (.node (.node (.leaf 65442006934944) (.empty)) (.node
  (.leaf 121756790800984) (.empty)))) (.node (.node (.node (.leaf 58950630535158) (.leaf
  120939484707682)) (.node (.leaf 135726358478565) (.empty))) (.node (.node (.leaf 78948245934719)
  (.empty)) (.node (.leaf 95412883137532) (.empty))))) (.node (.node (.node (.node (.leaf
  32551652013824) (.leaf 107022470427017)) (.node (.leaf 20004017607981) (.empty))) (.node (.node
  (.leaf 213216899089681) (.empty)) (.node (.leaf 36530889884610) (.empty)))) (.node (.node (.node
  (.leaf 8592838686084) (.empty)) (.node (.leaf 170270513753764) (.empty))) (.node (.node (.leaf
  15441008771100) (.empty)) (.node (.leaf 69409131344414) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 147500386710105) (.leaf 41334557656954)) (.node (.leaf
  109411943169153) (.empty))) (.node (.node (.leaf 366422520204372) (.empty)) (.node (.leaf
  29328751682601) (.empty)))) (.node (.node (.node (.leaf 12329689603579) (.leaf 397892243726523))
  (.node (.leaf 32432153685405) (.empty))) (.node (.node (.leaf 198125230199627) (.empty)) (.node
  (.leaf 148770078230849) (.empty))))) (.node (.node (.node (.node (.leaf 63332089305499) (.leaf
  186067806904360)) (.node (.leaf 32116936198311) (.empty))) (.node (.node (.leaf 104458272081474)
  (.empty)) (.node (.leaf 230745365766373) (.empty)))) (.node (.node (.node (.leaf 12795939526584)
  (.empty)) (.node (.leaf 20956584944698) (.empty))) (.node (.node (.leaf 17822730228527)
  (.empty)) (.node (.leaf 40844175006811) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  108116872900611) (.leaf 48921902488145)) (.node (.leaf 32688840654488) (.empty))) (.node (.node
  (.leaf 160514121043450) (.empty)) (.node (.leaf 280696771215610) (.empty)))) (.node (.node
  (.node (.leaf 38408675492014) (.leaf 145906741379197)) (.node (.leaf 24300900032157) (.empty)))
  (.node (.node (.leaf 141478464157631) (.empty)) (.node (.leaf 1438096783810171) (.empty)))))
  (.node (.node (.node (.node (.leaf 62174549406759) (.leaf 1171524300653380)) (.node (.leaf
  58931408174012) (.empty))) (.node (.node (.leaf 120746356666529) (.empty)) (.node (.leaf
  28619684088224) (.empty)))) (.node (.node (.node (.leaf 176661383975570) (.empty)) (.node (.leaf
  9603814315105) (.empty))) (.node (.node (.leaf 19415960695478) (.empty)) (.node (.leaf
  12080287674514) (.empty)))))))))

/-- Certificate definition `mergedSub10_3`. -/
def mergedSub10_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 328567964621349) (.leaf
  36305671294062)) (.node (.leaf 138262249913632) (.empty))) (.node (.node (.leaf 22243863540972)
  (.empty)) (.node (.leaf 156952332239942) (.empty)))) (.node (.node (.node (.leaf 40010052430627)
  (.leaf 77195884766402)) (.node (.leaf 16153412061021) (.empty))) (.node (.node (.leaf
  31045708413639) (.empty)) (.node (.leaf 16147911743248) (.empty))))) (.node (.node (.node (.node
  (.leaf 24678548316034) (.leaf 352418246723843)) (.node (.leaf 14541463530894) (.empty))) (.node
  (.node (.leaf 57112957206670) (.empty)) (.node (.leaf 417373938695003) (.empty)))) (.node (.node
  (.node (.leaf 18024888780105) (.leaf 399517440457561)) (.node (.leaf 15227805428938) (.empty)))
  (.node (.node (.leaf 93066935631165) (.empty)) (.node (.leaf 56985215321252) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 53206053377220) (.leaf 82369583432472)) (.node (.leaf
  260481066875396) (.empty))) (.node (.node (.leaf 22508349753140) (.empty)) (.node (.leaf
  122833341287816) (.empty)))) (.node (.node (.node (.leaf 34922051770198) (.leaf
  293594317447691)) (.node (.leaf 20205576402330) (.empty))) (.node (.node (.leaf 76650272167443)
  (.empty)) (.node (.leaf 82814727004491) (.empty))))) (.node (.node (.node (.node (.leaf
  25948798210116) (.leaf 86070914242158)) (.node (.leaf 14809043860310) (.empty))) (.node (.node
  (.leaf 56551002685653) (.empty)) (.node (.leaf 145946819590814) (.empty)))) (.node (.node (.node
  (.leaf 44517504606720) (.empty)) (.node (.leaf 219481336788814) (.empty))) (.node (.node (.leaf
  35889308141875) (.empty)) (.node (.leaf 37305301311706) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 104469260854752) (.leaf 62616741316989)) (.node (.leaf
  99602516097568) (.empty))) (.node (.node (.leaf 188450075628935) (.empty)) (.node (.leaf
  40373991913855) (.empty)))) (.node (.node (.node (.leaf 71545051201218) (.leaf 147407221682463))
  (.node (.leaf 34634818826839) (.empty))) (.node (.node (.leaf 96273468876191) (.empty)) (.node
  (.leaf 237865946373961) (.empty))))) (.node (.node (.node (.node (.leaf 46786468247659) (.leaf
  247640624160069)) (.node (.leaf 21464776901647) (.empty))) (.node (.node (.leaf 202112317843780)
  (.empty)) (.node (.leaf 99331352865638) (.empty)))) (.node (.node (.node (.leaf 18436137635968)
  (.empty)) (.node (.leaf 15051245067436) (.empty))) (.node (.node (.leaf 14569107560631)
  (.empty)) (.node (.leaf 24929484328728) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  50615244463214) (.leaf 16080532210674)) (.node (.leaf 24852236727289) (.empty))) (.node (.node
  (.leaf 307514787925734) (.empty)) (.node (.leaf 353407026216713) (.empty)))) (.node (.node
  (.node (.leaf 58195354548190) (.leaf 930466629080122)) (.node (.leaf 12514200847844) (.empty)))
  (.node (.node (.leaf 87850713858925) (.empty)) (.node (.leaf 215102740173731) (.empty)))))
  (.node (.node (.node (.node (.leaf 17634465581198) (.leaf 1908441426781409)) (.node (.leaf
  35684493438986) (.empty))) (.node (.node (.leaf 230119799018873) (.empty)) (.node (.leaf
  126260361787998) (.empty)))) (.node (.node (.node (.leaf 112131220719993) (.empty)) (.node
  (.leaf 15303771721141) (.empty))) (.node (.node (.leaf 37110745138481) (.empty)) (.node (.leaf
  25132669785977) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  176645228892602) (.leaf 18884109036838)) (.node (.leaf 172869648650895) (.empty))) (.node (.node
  (.leaf 56430077909795) (.empty)) (.node (.leaf 73876764427496) (.empty)))) (.node (.node (.node
  (.leaf 50818483707114) (.leaf 74221632332743)) (.node (.leaf 12633140592476) (.empty))) (.node
  (.node (.leaf 549829320629673) (.empty)) (.node (.leaf 26328807662500) (.empty))))) (.node
  (.node (.node (.node (.leaf 18676251004200) (.leaf 157983379228269)) (.node (.leaf
  108181787183749) (.empty))) (.node (.node (.leaf 24152081375943) (.empty)) (.node (.leaf
  69235608778895) (.empty)))) (.node (.node (.node (.leaf 19590569750520) (.leaf
  1144791760900198)) (.node (.leaf 34643200916411) (.empty))) (.node (.node (.leaf 46485325925092)
  (.empty)) (.node (.leaf 177106848201893) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  29920778621569) (.leaf 17352737325992)) (.node (.leaf 104975919686525) (.empty))) (.node (.node
  (.leaf 70432965611967) (.empty)) (.node (.leaf 120539806308074) (.empty)))) (.node (.node (.node
  (.leaf 18026265922541) (.leaf 486379202813653)) (.node (.leaf 168592257886965) (.empty))) (.node
  (.node (.leaf 30391323517361) (.empty)) (.node (.leaf 34522090393606) (.empty))))) (.node (.node
  (.node (.node (.leaf 31370288552046) (.leaf 97267222231592)) (.node (.leaf 15797353142271)
  (.empty))) (.node (.node (.leaf 65985460394375) (.empty)) (.node (.leaf 37512106414543)
  (.empty)))) (.node (.node (.node (.leaf 27098216324691) (.empty)) (.node (.leaf 11942820068620)
  (.empty))) (.node (.node (.leaf 55177814519632) (.empty)) (.node (.leaf 178498460804433)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 86981070743124) (.leaf
  51500825175692)) (.node (.leaf 81705395969186) (.empty))) (.node (.node (.leaf 170055548279195)
  (.empty)) (.node (.leaf 41617602527310) (.empty)))) (.node (.node (.node (.leaf 98074493961353)
  (.leaf 81546804832850)) (.node (.leaf 53132141094460) (.empty))) (.node (.node (.leaf
  2213411982825516) (.empty)) (.node (.leaf 84674389471475) (.empty))))) (.node (.node (.node
  (.node (.leaf 3943582273730347) (.leaf 37101928781488)) (.node (.leaf 7197009387215) (.empty)))
  (.node (.node (.leaf 12891664337084) (.empty)) (.node (.leaf 22033354371028) (.empty)))) (.node
  (.node (.node (.leaf 13882823446744) (.empty)) (.node (.leaf 57212750980918) (.empty))) (.node
  (.node (.leaf 14258659952773) (.empty)) (.node (.leaf 1836691730568022) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 51382052658512) (.leaf 123218512272229)) (.node (.leaf
  12087220900327) (.empty))) (.node (.node (.leaf 110171961872652) (.empty)) (.node (.leaf
  201789719480043) (.empty)))) (.node (.node (.node (.leaf 57175210794899) (.leaf
  144326065139251)) (.node (.leaf 50440677894674) (.empty))) (.node (.node (.leaf 93909511712127)
  (.empty)) (.node (.leaf 1876804631570147) (.empty))))) (.node (.node (.node (.node (.leaf
  331160480239137) (.leaf 87731485368075)) (.node (.leaf 27351611239565) (.empty))) (.node (.node
  (.leaf 450132938020737) (.empty)) (.node (.leaf 54032054941193) (.empty)))) (.node (.node (.node
  (.leaf 13847182882279) (.empty)) (.node (.leaf 23717327086208) (.empty))) (.node (.node (.leaf
  19889124241693) (.empty)) (.node (.leaf 93186965406805) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 131265052144736) (.leaf 39641671432036)) (.node (.leaf
  46659432612879) (.empty))) (.node (.node (.leaf 350621564210299) (.empty)) (.node (.leaf
  70639266858788) (.empty)))) (.node (.node (.node (.leaf 290915441233028) (.leaf 93461902400260))
  (.node (.leaf 29179638885630) (.empty))) (.node (.node (.leaf 43401888447444) (.empty)) (.node
  (.leaf 25426666608138) (.empty))))) (.node (.node (.node (.node (.leaf 46262777367992) (.leaf
  1181156027917811)) (.node (.leaf 7940101060065) (.empty))) (.node (.node (.leaf 26508656703512)
  (.empty)) (.node (.leaf 95496636409988) (.empty)))) (.node (.node (.node (.leaf 45445352514282)
  (.leaf 171970824839052)) (.node (.leaf 9481221358800) (.empty))) (.node (.node (.leaf
  362252421712281) (.empty)) (.node (.leaf 87440174082225) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 30054190566351) (.leaf 985339656491452)) (.node (.leaf 49373729530398)
  (.empty))) (.node (.node (.leaf 40294335100498) (.empty)) (.node (.leaf 55511371743626)
  (.empty)))) (.node (.node (.node (.leaf 124772831390833) (.leaf 181362829193100)) (.node (.leaf
  53086736884051) (.empty))) (.node (.node (.leaf 115333737794049) (.empty)) (.node (.leaf
  30659472299023) (.empty))))) (.node (.node (.node (.node (.leaf 25392913331060) (.leaf
  413962681102562)) (.node (.leaf 14895657462809) (.empty))) (.node (.node (.leaf 22962796324266)
  (.empty)) (.node (.leaf 39374261796351) (.empty)))) (.node (.node (.node (.leaf 136618146788593)
  (.empty)) (.node (.leaf 16426830066185) (.empty))) (.node (.node (.leaf 74618282318791)
  (.empty)) (.node (.leaf 77440746267710) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 55182357277381) (.leaf 41650577989487)) (.node (.leaf 33964303559041) (.empty))) (.node
  (.node (.leaf 45581536892321) (.empty)) (.node (.leaf 32538628574169) (.empty)))) (.node (.node
  (.node (.leaf 47328791723106) (.leaf 50246736069498)) (.node (.leaf 117528155309948) (.empty)))
  (.node (.node (.leaf 432569068229862) (.empty)) (.node (.leaf 73657533820840) (.empty)))))
  (.node (.node (.node (.node (.leaf 77434976676014) (.leaf 60384882599738)) (.node (.leaf
  8976426837252) (.empty))) (.node (.node (.leaf 72533162857740) (.empty)) (.node (.leaf
  128133073826668) (.empty)))) (.node (.node (.node (.leaf 19927185950848) (.empty)) (.node (.leaf
  55137128709731) (.empty))) (.node (.node (.leaf 53970091260795) (.empty)) (.node (.leaf
  62752813463260) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 56405882760660) (.leaf
  35533392950029)) (.node (.leaf 58377540729490) (.empty))) (.node (.node (.leaf 19221157917019)
  (.empty)) (.node (.leaf 349233234178231) (.empty)))) (.node (.node (.node (.leaf 77092861300032)
  (.leaf 230992991347458)) (.node (.leaf 190973496795030) (.empty))) (.node (.node (.leaf
  91999193934000) (.empty)) (.node (.leaf 128686392248905) (.empty))))) (.node (.node (.node
  (.node (.leaf 67193863225558) (.leaf 111111991170027)) (.node (.leaf 60574755257217) (.empty)))
  (.node (.node (.leaf 263513533117276) (.empty)) (.node (.leaf 22405473785006) (.empty)))) (.node
  (.node (.node (.leaf 14926796994213) (.empty)) (.node (.leaf 133872417170745) (.empty))) (.node
  (.node (.leaf 40625268262766) (.empty)) (.node (.leaf 10796678910760) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 2438948673410532) (.leaf 18573508923517))
  (.node (.leaf 23025566309609) (.empty))) (.node (.node (.leaf 101441619303074) (.empty)) (.node
  (.leaf 26390088562478) (.empty)))) (.node (.node (.node (.leaf 16231622884846) (.leaf
  50809042272593)) (.node (.leaf 8652133331404) (.empty))) (.node (.node (.leaf 102464943495442)
  (.empty)) (.node (.leaf 2520150391704956) (.empty))))) (.node (.node (.node (.node (.leaf
  27198623014484) (.leaf 126715839248448)) (.node (.leaf 91052406786669) (.empty))) (.node (.node
  (.leaf 118963060472016) (.empty)) (.node (.leaf 313688092486296) (.empty)))) (.node (.node
  (.node (.leaf 19677030209165) (.empty)) (.node (.leaf 53706590968568) (.empty))) (.node (.node
  (.leaf 42035444332818) (.empty)) (.node (.leaf 42303097322067) (.empty)))))) (.node (.node
  (.node (.node (.node (.leaf 308420692684524) (.leaf 22193009828222)) (.node (.leaf
  33602318198382) (.empty))) (.node (.node (.leaf 120848728443610) (.empty)) (.node (.leaf
  245073546037878) (.empty)))) (.node (.node (.node (.leaf 39338733851356) (.leaf
  431303154500859)) (.node (.leaf 87850304080644) (.empty))) (.node (.node (.leaf 25080799359654)
  (.empty)) (.node (.leaf 238728194149212) (.empty))))) (.node (.node (.node (.node (.leaf
  51678589331478) (.leaf 519462414624996)) (.node (.leaf 51249165956270) (.empty))) (.node (.node
  (.leaf 82883134272314) (.empty)) (.node (.leaf 174983199059131) (.empty)))) (.node (.node (.node
  (.leaf 25073784481759) (.empty)) (.node (.leaf 12879625000993) (.empty))) (.node (.node (.leaf
  17310106975504) (.empty)) (.node (.leaf 26273034490428) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 146909656595970) (.leaf 26395821932915)) (.node (.leaf
  136081038829837) (.empty))) (.node (.node (.leaf 82405706033964) (.empty)) (.node (.leaf
  42811583545591) (.empty)))) (.node (.node (.node (.leaf 21113395698531) (.leaf 89233081724592))
  (.node (.leaf 19514622828940) (.empty))) (.node (.node (.leaf 871237773249157) (.empty)) (.node
  (.leaf 49405084011129) (.empty))))) (.node (.node (.node (.node (.leaf 41875501940634) (.leaf
  83852444052068)) (.node (.leaf 52932390810323) (.empty))) (.node (.node (.leaf 17976219752010)
  (.empty)) (.node (.leaf 51573097257194) (.empty)))) (.node (.node (.node (.leaf 33701500575627)
  (.empty)) (.node (.leaf 37023488728461) (.empty))) (.node (.node (.leaf 126299249074364)
  (.empty)) (.node (.leaf 83688532496214) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  40493516617022) (.leaf 45562999359675)) (.node (.leaf 15963570600087) (.empty))) (.node (.node
  (.leaf 158165764899861) (.empty)) (.node (.leaf 73136010011181) (.empty)))) (.node (.node (.node
  (.leaf 40963944432648) (.leaf 1672164817153044)) (.node (.leaf 30356676334518) (.empty))) (.node
  (.node (.leaf 179850768259329) (.empty)) (.node (.leaf 86778683730051) (.empty))))) (.node
  (.node (.node (.node (.leaf 55036294305058) (.leaf 111237410021024)) (.node (.leaf
  47713874674321) (.empty))) (.node (.node (.leaf 81385686946606) (.empty)) (.node (.leaf
  23761482054091) (.empty)))) (.node (.node (.node (.leaf 13719442856075) (.empty)) (.node (.leaf
  34580855026120) (.empty))) (.node (.node (.leaf 81395975180169) (.empty)) (.node (.leaf
  48755922281898) (.empty)))))))))

/-- Certificate definition `mergedSub10_4`. -/
def mergedSub10_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 648594119307017) (.leaf
  16101288317784)) (.node (.leaf 43334018762632) (.empty))) (.node (.node (.leaf 32169436772701)
  (.empty)) (.node (.leaf 26394810391822) (.empty)))) (.node (.node (.node (.leaf 25249637060820)
  (.leaf 152405672486459)) (.node (.leaf 38771225281600) (.empty))) (.node (.node (.leaf
  495175173292402) (.empty)) (.node (.leaf 41276272802800) (.empty))))) (.node (.node (.node
  (.node (.leaf 56481438231420) (.leaf 57067510337392)) (.node (.leaf 56419567400144) (.empty)))
  (.node (.node (.leaf 151489648006440) (.empty)) (.node (.leaf 42857904052898) (.empty)))) (.node
  (.node (.node (.leaf 36412382032662) (.leaf 2704516506949596)) (.node (.leaf 7675416386967)
  (.empty))) (.node (.node (.leaf 69140540625942) (.empty)) (.node (.leaf 429507420154448)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 136560541934556) (.leaf 23362836057438))
  (.node (.leaf 92486508897726) (.empty))) (.node (.node (.leaf 244255762030578) (.empty)) (.node
  (.leaf 42734017768120) (.empty)))) (.node (.node (.node (.leaf 14303869945355) (.leaf
  9552521103313222)) (.node (.leaf 31027725288854) (.empty))) (.node (.node (.leaf
  106274593393782) (.empty)) (.node (.leaf 55469606697868) (.empty))))) (.node (.node (.node
  (.node (.leaf 85162980297888) (.leaf 80866313574804)) (.node (.leaf 48188692131969) (.empty)))
  (.node (.node (.leaf 114692517810477) (.empty)) (.node (.leaf 105613257227834) (.empty))))
  (.node (.node (.node (.leaf 12832596631889) (.empty)) (.node (.leaf 24627611273233) (.empty)))
  (.node (.node (.leaf 14153182807129) (.empty)) (.node (.leaf 53845324490792) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 102136230593283) (.leaf 22251453032143)) (.node
  (.leaf 35918758095720) (.empty))) (.node (.node (.leaf 134478753215062) (.empty)) (.node (.leaf
  431969455119774) (.empty)))) (.node (.node (.node (.leaf 20591676130706) (.leaf 40655690890887))
  (.node (.leaf 8560654954399) (.empty))) (.node (.node (.leaf 79077733367833) (.empty)) (.node
  (.leaf 114993026278630) (.empty))))) (.node (.node (.node (.node (.leaf 53597147029286) (.leaf
  194206690405714)) (.node (.leaf 85957481000202) (.empty))) (.node (.node (.leaf 48282471241595)
  (.empty)) (.node (.leaf 56610903046821) (.empty)))) (.node (.node (.node (.leaf 31740679165827)
  (.empty)) (.node (.leaf 21099327826448) (.empty))) (.node (.node (.leaf 79614137064932)
  (.empty)) (.node (.leaf 46563211421155) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  28371648224973) (.leaf 70088564500238)) (.node (.leaf 36305902736509) (.empty))) (.node (.node
  (.leaf 73705906522467) (.empty)) (.node (.leaf 686318828495888) (.empty)))) (.node (.node (.node
  (.leaf 44616117951743) (.leaf 232038089368903)) (.node (.leaf 40050173760871) (.empty))) (.node
  (.node (.leaf 24189582544664) (.empty)) (.node (.leaf 127300993248569) (.empty))))) (.node
  (.node (.node (.node (.leaf 19375272040715) (.leaf 88032593153557)) (.node (.leaf
  12963113653669) (.empty))) (.node (.node (.leaf 79061931987047) (.empty)) (.node (.leaf
  147007625417550) (.empty)))) (.node (.node (.node (.leaf 46585211768001) (.empty)) (.node (.leaf
  63605073243897) (.empty))) (.node (.node (.leaf 96648133772377) (.empty)) (.node (.leaf
  23586156054498) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  76186642023629) (.leaf 924714842971470)) (.node (.leaf 14735754303246) (.empty))) (.node (.node
  (.leaf 22883814886969) (.empty)) (.node (.leaf 22254770882947) (.empty)))) (.node (.node (.node
  (.leaf 10461675150611218) (.leaf 36500586888337)) (.node (.leaf 15661029428607) (.empty)))
  (.node (.node (.leaf 64522861694974) (.empty)) (.node (.leaf 34073839587766) (.empty))))) (.node
  (.node (.node (.node (.leaf 24304002495130) (.leaf 211674656259756)) (.node (.leaf
  13100247951820) (.empty))) (.node (.node (.leaf 41884049461523) (.empty)) (.node (.leaf
  175034420351273) (.empty)))) (.node (.node (.node (.leaf 14496742823475) (.leaf
  406902262290207)) (.node (.leaf 60761732942752) (.empty))) (.node (.node (.leaf 186312777836374)
  (.empty)) (.node (.leaf 298671296497220) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  184978405421208) (.leaf 47614485968587)) (.node (.leaf 24406072360945) (.empty))) (.node (.node
  (.leaf 67938812811530) (.empty)) (.node (.leaf 79504069772898) (.empty)))) (.node (.node (.node
  (.leaf 131562289832964) (.leaf 104224842897132)) (.node (.leaf 64710233941250) (.empty))) (.node
  (.node (.leaf 519307534365978) (.empty)) (.node (.leaf 80459835248788) (.empty))))) (.node
  (.node (.node (.node (.leaf 267242499902278) (.leaf 124721662640075)) (.node (.leaf
  18863657694032) (.empty))) (.node (.node (.leaf 39536916216310) (.empty)) (.node (.leaf
  15595609471454) (.empty)))) (.node (.node (.node (.leaf 58010547933298) (.empty)) (.node (.leaf
  62075361517357) (.empty))) (.node (.node (.leaf 16890008714373) (.empty)) (.node (.leaf
  388722944940072) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 60256381881007)
  (.leaf 45004767856653)) (.node (.leaf 553119434062771) (.empty))) (.node (.node (.leaf
  101134119821910) (.empty)) (.node (.leaf 40275831159665) (.empty)))) (.node (.node (.node (.leaf
  54409526592634) (.leaf 73656014488943)) (.node (.leaf 16220204972261) (.empty))) (.node (.node
  (.leaf 745165987762061) (.empty)) (.node (.leaf 46339764498688) (.empty))))) (.node (.node
  (.node (.node (.leaf 54886179695040) (.leaf 124490411604861)) (.node (.leaf 46927696664787)
  (.empty))) (.node (.node (.leaf 29798964959500) (.empty)) (.node (.leaf 82770460849399)
  (.empty)))) (.node (.node (.node (.leaf 10563928113079) (.empty)) (.node (.leaf 254255377551526)
  (.empty))) (.node (.node (.leaf 14924021580700) (.empty)) (.node (.leaf 29566081278053)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 20247685170175) (.leaf 19503457537520))
  (.node (.leaf 65407784700422) (.empty))) (.node (.node (.leaf 50933858617799) (.empty)) (.node
  (.leaf 407422841646542) (.empty)))) (.node (.node (.node (.leaf 42975297253113) (.leaf
  99801990734787)) (.node (.leaf 24979329572423) (.empty))) (.node (.node (.leaf 119943825224272)
  (.empty)) (.node (.leaf 155465509837528) (.empty))))) (.node (.node (.node (.node (.leaf
  61268954214087) (.leaf 124606053604542)) (.node (.leaf 36705212312131) (.empty))) (.node (.node
  (.leaf 67039509059215) (.empty)) (.node (.leaf 86202400890779) (.empty)))) (.node (.node (.node
  (.leaf 23214721037615) (.empty)) (.node (.leaf 29504082919795) (.empty))) (.node (.node (.leaf
  98060517853983) (.empty)) (.node (.leaf 19792320085147) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 326499902798009) (.leaf 13439532305968)) (.node (.leaf
  149330106130648) (.empty))) (.node (.node (.leaf 19583124603994) (.empty)) (.node (.leaf
  24780678776424) (.empty)))) (.node (.node (.node (.leaf 135406194206689) (.leaf 48431046303583))
  (.node (.leaf 100614343682270) (.empty))) (.node (.node (.leaf 66809385572086) (.empty)) (.node
  (.leaf 48133318695343) (.empty))))) (.node (.node (.node (.node (.leaf 39787256948423) (.leaf
  408693394608839)) (.node (.leaf 26490192358667) (.empty))) (.node (.node (.leaf 20588162286589)
  (.empty)) (.node (.leaf 74404832685356) (.empty)))) (.node (.node (.node (.leaf 12371834861865)
  (.leaf 566478210360013)) (.node (.leaf 200032556555635) (.empty))) (.node (.node (.leaf
  76012255214786) (.empty)) (.node (.leaf 75409965981336) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 38304829967250) (.leaf 25407680190625)) (.node (.leaf 50289879843276)
  (.empty))) (.node (.node (.leaf 29347597102177) (.empty)) (.node (.leaf 63495116600024)
  (.empty)))) (.node (.node (.node (.leaf 8901683260348) (.leaf 172115006781148)) (.node (.leaf
  67869940865671) (.empty))) (.node (.node (.leaf 435410881493582) (.empty)) (.node (.leaf
  61798601758873) (.empty))))) (.node (.node (.node (.node (.leaf 63739390113558) (.leaf
  279363700484674)) (.node (.leaf 24795127348243) (.empty))) (.node (.node (.leaf 78535591739028)
  (.empty)) (.node (.leaf 46532896702647) (.empty)))) (.node (.node (.node (.leaf 27609075412048)
  (.empty)) (.node (.leaf 27408701009394) (.empty))) (.node (.node (.leaf 31662533678816)
  (.empty)) (.node (.leaf 59918544018393) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 105567879688507) (.leaf 42510587495614)) (.node (.leaf 153915577834372) (.empty))) (.node
  (.node (.leaf 600407259408776) (.empty)) (.node (.leaf 110473983164432) (.empty)))) (.node
  (.node (.node (.leaf 35523615226463) (.leaf 61813592056194)) (.node (.leaf 17032711904290)
  (.empty))) (.node (.node (.leaf 194533076748667) (.empty)) (.node (.leaf 101822074092133)
  (.empty))))) (.node (.node (.node (.node (.leaf 29910919704531) (.leaf 3717962033030230)) (.node
  (.leaf 14394888662970) (.empty))) (.node (.node (.leaf 21188339546940) (.empty)) (.node (.leaf
  90332608211177) (.empty)))) (.node (.node (.node (.leaf 439465200921786) (.empty)) (.node (.leaf
  20457568666955) (.empty))) (.node (.node (.leaf 12549716675145) (.empty)) (.node (.leaf
  18231260052208) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 17573813657134) (.leaf
  142530427038367)) (.node (.leaf 26156321716915) (.empty))) (.node (.node (.leaf 162209208780824)
  (.empty)) (.node (.leaf 1253338597242836) (.empty)))) (.node (.node (.node (.leaf
  66921805181130) (.leaf 371503992033547)) (.node (.leaf 19555244566270) (.empty))) (.node (.node
  (.leaf 56309390870292) (.empty)) (.node (.leaf 91719052941408) (.empty))))) (.node (.node (.node
  (.node (.leaf 16849837736336) (.leaf 1143017579644495)) (.node (.leaf 23124369497872) (.empty)))
  (.node (.node (.leaf 35975684366209) (.empty)) (.node (.leaf 31060415298817) (.empty)))) (.node
  (.node (.node (.leaf 100747727897873) (.empty)) (.node (.leaf 22856070453327) (.empty))) (.node
  (.node (.leaf 283591740617502) (.empty)) (.node (.leaf 58416495533946) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 69776053025835) (.leaf 54204777767556)) (.node
  (.leaf 26527183836593) (.empty))) (.node (.node (.leaf 69616035940284) (.empty)) (.node (.leaf
  47104388974452) (.empty)))) (.node (.node (.node (.leaf 110498659977893) (.leaf 83583266553532))
  (.node (.leaf 57927689933732) (.empty))) (.node (.node (.leaf 202253542842330) (.empty)) (.node
  (.leaf 94572640602138) (.empty))))) (.node (.node (.node (.node (.leaf 19471367652589) (.leaf
  94278374987182)) (.node (.leaf 14545141578608) (.empty))) (.node (.node (.leaf 26384673508228)
  (.empty)) (.node (.leaf 23547843888347) (.empty)))) (.node (.node (.node (.leaf 24331171111969)
  (.leaf 4107750465355616)) (.node (.leaf 29455673406436) (.empty))) (.node (.node (.leaf
  276458564585007) (.empty)) (.node (.leaf 48147339958690) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 74251765446013) (.leaf 49990263164557)) (.node (.leaf 74809955529571)
  (.empty))) (.node (.node (.leaf 76290560345986) (.empty)) (.node (.leaf 60302352809344)
  (.empty)))) (.node (.node (.node (.leaf 40422933653260) (.leaf 154227801421716)) (.node (.leaf
  167563764722895) (.empty))) (.node (.node (.leaf 174112042735090) (.empty)) (.node (.leaf
  53729971184259) (.empty))))) (.node (.node (.node (.node (.leaf 13823766349325) (.leaf
  68955527593160)) (.node (.leaf 11974485615445) (.empty))) (.node (.node (.leaf 831409387489501)
  (.empty)) (.node (.leaf 25474332012482) (.empty)))) (.node (.node (.node (.leaf 13446135534440)
  (.empty)) (.node (.leaf 37020351424399) (.empty))) (.node (.node (.leaf 71569048335060)
  (.empty)) (.node (.leaf 167838048696477) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 242736032100282) (.leaf 78520859777461)) (.node (.leaf 33963139118149) (.empty)))
  (.node (.node (.leaf 175059647692904) (.empty)) (.node (.leaf 53650776777704) (.empty)))) (.node
  (.node (.node (.leaf 13088143691770) (.leaf 166400562918000)) (.node (.leaf 72023921926664)
  (.empty))) (.node (.node (.leaf 150491254277648) (.empty)) (.node (.leaf 169483416904292)
  (.empty))))) (.node (.node (.node (.node (.leaf 155307259060531) (.leaf 49865257375185)) (.node
  (.leaf 17434374480718) (.empty))) (.node (.node (.leaf 33536676637197) (.empty)) (.node (.leaf
  914914703503174) (.empty)))) (.node (.node (.node (.leaf 8271742114338) (.empty)) (.node (.leaf
  30378410870462) (.empty))) (.node (.node (.leaf 44285404517226) (.empty)) (.node (.leaf
  106287549621757) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 757905799534017) (.leaf
  44334070205628)) (.node (.leaf 21157336646051) (.empty))) (.node (.node (.leaf 72440309491448)
  (.empty)) (.node (.leaf 99434250617966) (.empty)))) (.node (.node (.node (.leaf 21392417393524)
  (.leaf 324813002361593)) (.node (.leaf 12780925242658) (.empty))) (.node (.node (.leaf
  85836966470414) (.empty)) (.node (.leaf 3207861963457583) (.empty))))) (.node (.node (.node
  (.node (.leaf 48093545916195) (.leaf 162860143898441)) (.node (.leaf 100798412041136) (.empty)))
  (.node (.node (.leaf 71050830448018) (.empty)) (.node (.leaf 110264994270903) (.empty)))) (.node
  (.node (.node (.leaf 39230851447760) (.empty)) (.node (.leaf 15950540691455) (.empty))) (.node
  (.node (.leaf 16453544042276) (.empty)) (.node (.leaf 10537091718280) (.empty)))))))))

/-- Certificate definition `mergedSub10_5`. -/
def mergedSub10_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 225921591453681) (.leaf
  11393907942665)) (.node (.leaf 234711503151514) (.empty))) (.node (.node (.leaf 95687811042227)
  (.empty)) (.node (.leaf 62849457673416) (.empty)))) (.node (.node (.node (.leaf 25644519919258)
  (.leaf 135085782661829)) (.node (.leaf 18387164578022) (.empty))) (.node (.node (.leaf
  22937738129996) (.empty)) (.node (.leaf 14803433917980) (.empty))))) (.node (.node (.node (.node
  (.leaf 18952111085776) (.leaf 147961317446222)) (.node (.leaf 32648302364205) (.empty))) (.node
  (.node (.leaf 65230317707582) (.empty)) (.node (.leaf 113322942721614) (.empty)))) (.node (.node
  (.node (.leaf 25569139209843) (.leaf 586828549025674)) (.node (.leaf 9794893720742) (.empty)))
  (.node (.node (.leaf 211371711213800) (.empty)) (.node (.leaf 87659363882604) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 34071950916423) (.leaf 37241343986516)) (.node (.leaf
  7272200326930238) (.empty))) (.node (.node (.leaf 27616379608854) (.empty)) (.node (.leaf
  40859605143635) (.empty)))) (.node (.node (.node (.leaf 14083835709556) (.leaf 224237750539376))
  (.node (.leaf 20598959887582) (.empty))) (.node (.node (.leaf 129339229148624) (.empty)) (.node
  (.leaf 55094963861656) (.empty))))) (.node (.node (.node (.node (.leaf 49055062389860) (.leaf
  161060859344123)) (.node (.leaf 26748158005486) (.empty))) (.node (.node (.leaf 80820525382021)
  (.empty)) (.node (.leaf 84186307183754) (.empty)))) (.node (.node (.node (.leaf 96307567957914)
  (.empty)) (.node (.leaf 38314217699714) (.empty))) (.node (.node (.leaf 138817480210837)
  (.empty)) (.node (.leaf 32694875548206) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 73803877238612) (.leaf 38443948975323)) (.node (.leaf 32494773513306) (.empty))) (.node
  (.node (.leaf 294854125997879) (.empty)) (.node (.leaf 45046894170265) (.empty)))) (.node (.node
  (.node (.leaf 85125886708467) (.leaf 99893026191181)) (.node (.leaf 24552129732803) (.empty)))
  (.node (.node (.leaf 182106278770769) (.empty)) (.node (.leaf 560285923243528) (.empty)))))
  (.node (.node (.node (.node (.leaf 109689170068698) (.leaf 90221289090241)) (.node (.leaf
  8557261324423) (.empty))) (.node (.node (.leaf 47094603088802) (.empty)) (.node (.leaf
  364286740074338) (.empty)))) (.node (.node (.node (.leaf 15875197120342) (.empty)) (.node (.leaf
  22010866480362) (.empty))) (.node (.node (.leaf 16937400941006) (.empty)) (.node (.leaf
  94418716465856) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 287740719656702) (.leaf
  18073219812749)) (.node (.leaf 13915222426698) (.empty))) (.node (.node (.leaf 39273923463118)
  (.empty)) (.node (.leaf 177229812339411) (.empty)))) (.node (.node (.node (.leaf 46928623202379)
  (.leaf 224270944269361)) (.node (.leaf 25972314113122) (.empty))) (.node (.node (.leaf
  34252416309390) (.empty)) (.node (.leaf 1840747642809746) (.empty))))) (.node (.node (.node
  (.node (.leaf 110938522509452) (.leaf 1256848495898722)) (.node (.leaf 25634789348059)
  (.empty))) (.node (.node (.leaf 127729066550473) (.empty)) (.node (.leaf 39415611120838)
  (.empty)))) (.node (.node (.node (.leaf 82395752915441) (.empty)) (.node (.leaf 28361345342908)
  (.empty))) (.node (.node (.leaf 30595171974897) (.empty)) (.node (.leaf 26742249243840)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 303560574187585) (.leaf
  17471926598087)) (.node (.leaf 23001211978756) (.empty))) (.node (.node (.leaf 113606484434030)
  (.empty)) (.node (.leaf 30124400774980) (.empty)))) (.node (.node (.node (.leaf 61646348663814)
  (.leaf 138365503170952)) (.node (.leaf 8059497080852) (.empty))) (.node (.node (.leaf
  187022421787414) (.empty)) (.node (.leaf 90126413456525) (.empty))))) (.node (.node (.node
  (.node (.leaf 36053821347651) (.leaf 280720989999806)) (.node (.leaf 20556244167520) (.empty)))
  (.node (.node (.leaf 145272120373832) (.empty)) (.node (.leaf 145278187865863) (.empty))))
  (.node (.node (.node (.leaf 50327198781831) (.leaf 2622162061756903)) (.node (.leaf
  23810111517066) (.empty))) (.node (.node (.leaf 76633341475001) (.empty)) (.node (.leaf
  139576998518112) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 78601695418166) (.leaf
  36075284641679)) (.node (.leaf 46231265847594) (.empty))) (.node (.node (.leaf 324265186219962)
  (.empty)) (.node (.leaf 68615798380336) (.empty)))) (.node (.node (.node (.leaf 16113028661296)
  (.leaf 1335206334845929)) (.node (.leaf 65715767409076) (.empty))) (.node (.node (.leaf
  35913240878019) (.empty)) (.node (.leaf 34295630622618) (.empty))))) (.node (.node (.node (.node
  (.leaf 102267855985952) (.leaf 352275754056078)) (.node (.leaf 21403169664710) (.empty))) (.node
  (.node (.leaf 49517979382016) (.empty)) (.node (.leaf 54013678797192) (.empty)))) (.node (.node
  (.node (.leaf 12006768557391) (.empty)) (.node (.leaf 13712319049485) (.empty))) (.node (.node
  (.leaf 45486954338237) (.empty)) (.node (.leaf 313474497636028) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 52261083197959) (.leaf 55571467487529)) (.node (.leaf
  38146132084275) (.empty))) (.node (.node (.leaf 121992241978386) (.empty)) (.node (.leaf
  66443030642102) (.empty)))) (.node (.node (.node (.leaf 27213271533720) (.leaf 42756411853497))
  (.node (.leaf 20883535000484) (.empty))) (.node (.node (.leaf 862350554713026) (.empty)) (.node
  (.leaf 111313120414480) (.empty))))) (.node (.node (.node (.node (.leaf 169592299660124) (.leaf
  62354750663386)) (.node (.leaf 11090091297228) (.empty))) (.node (.node (.leaf 10893652680304)
  (.empty)) (.node (.leaf 20606186337894) (.empty)))) (.node (.node (.node (.leaf 8000129073035)
  (.empty)) (.node (.leaf 169684236283647) (.empty))) (.node (.node (.leaf 34753026416600)
  (.empty)) (.node (.leaf 174449301881666) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  25678907884861) (.leaf 39606470218444)) (.node (.leaf 16006307353159) (.empty))) (.node (.node
  (.leaf 79397668736328) (.empty)) (.node (.leaf 107775304809998) (.empty)))) (.node (.node (.node
  (.leaf 32749250857400) (.leaf 69140446347990)) (.node (.leaf 409451887129726) (.empty))) (.node
  (.node (.leaf 71224690343891) (.empty)) (.node (.leaf 122694896169836) (.empty))))) (.node
  (.node (.node (.node (.leaf 188819099536177) (.leaf 71054226318702)) (.node (.leaf
  43692951894227) (.empty))) (.node (.node (.leaf 94503337745451) (.empty)) (.node (.leaf
  95990876757445) (.empty)))) (.node (.node (.node (.leaf 21817096277403) (.empty)) (.node (.leaf
  84223634960903) (.empty))) (.node (.node (.leaf 30250028530182) (.empty)) (.node (.leaf
  56839092369965) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  413320846768231) (.leaf 22387341977284)) (.node (.leaf 103128817167036) (.empty))) (.node (.node
  (.leaf 70830759992184) (.empty)) (.node (.leaf 334028821378706) (.empty)))) (.node (.node (.node
  (.leaf 67310058550040) (.leaf 50677431697393)) (.node (.leaf 13934325505223) (.empty))) (.node
  (.node (.leaf 30807300856215) (.empty)) (.node (.leaf 35869751010297) (.empty))))) (.node (.node
  (.node (.node (.leaf 78537386677555) (.leaf 809928473965511)) (.node (.leaf 27352852477893)
  (.empty))) (.node (.node (.leaf 14653209063798) (.empty)) (.node (.leaf 226464883217402)
  (.empty)))) (.node (.node (.node (.leaf 21328242275821) (.leaf 181223408774771)) (.node (.leaf
  9812602493248) (.empty))) (.node (.node (.leaf 153349905556630) (.empty)) (.node (.leaf
  78441838086318) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 32434055741217) (.leaf
  108298041999713)) (.node (.leaf 93333388200424) (.empty))) (.node (.node (.leaf 117738144712929)
  (.empty)) (.node (.leaf 135305354607776) (.empty)))) (.node (.node (.node (.leaf 61599482338050)
  (.leaf 110880729128323)) (.node (.leaf 82775009211475) (.empty))) (.node (.node (.leaf
  138476519014962) (.empty)) (.node (.leaf 41573053831280) (.empty))))) (.node (.node (.node
  (.node (.leaf 31880315105250) (.leaf 159339717031260)) (.node (.leaf 15129951291380) (.empty)))
  (.node (.node (.leaf 14917522854710) (.empty)) (.node (.leaf 499311887309200) (.empty)))) (.node
  (.node (.node (.leaf 28317291240537) (.empty)) (.node (.leaf 32756961540906) (.empty))) (.node
  (.node (.leaf 34378458675807) (.empty)) (.node (.leaf 66933574974065) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 54661258025985) (.leaf 83509688658251)) (.node (.leaf
  27265397064512) (.empty))) (.node (.node (.leaf 75405465580926) (.empty)) (.node (.leaf
  62347969028040) (.empty)))) (.node (.node (.node (.leaf 107868937778218) (.leaf
  120535528936632)) (.node (.leaf 21070341410862) (.empty))) (.node (.node (.leaf
  2447112567737781) (.empty)) (.node (.leaf 38317396302915) (.empty))))) (.node (.node (.node
  (.node (.leaf 44486562071910) (.leaf 74292029238108)) (.node (.leaf 8785244133436) (.empty)))
  (.node (.node (.leaf 23433805457898) (.empty)) (.node (.leaf 47047381891616) (.empty)))) (.node
  (.node (.node (.leaf 13546621167835) (.empty)) (.node (.leaf 121059572896236) (.empty))) (.node
  (.node (.leaf 101829762017164) (.empty)) (.node (.leaf 79054787336277) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 16371623375743) (.leaf 121861897016951)) (.node (.leaf
  31092838351836) (.empty))) (.node (.node (.leaf 35930771355442) (.empty)) (.node (.leaf
  324986085507141) (.empty)))) (.node (.node (.node (.leaf 141605052475598) (.leaf
  96089198139154)) (.node (.leaf 91675404810785) (.empty))) (.node (.node (.leaf 156966503685718)
  (.empty)) (.node (.leaf 142739045257670) (.empty))))) (.node (.node (.node (.node (.leaf
  32717616488077) (.leaf 110586534320919)) (.node (.leaf 20905933301534) (.empty))) (.node (.node
  (.leaf 1163783336000172) (.empty)) (.node (.leaf 13923282767636) (.empty)))) (.node (.node
  (.node (.leaf 20797566844528) (.empty)) (.node (.leaf 42550370237458) (.empty))) (.node (.node
  (.leaf 145890752861414) (.empty)) (.node (.leaf 25597664261358) (.empty)))))))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 382048437744480) (.leaf 14431315457909)) (.node (.leaf
  58373714131952) (.empty))) (.node (.node (.leaf 56369631718820) (.empty)) (.node (.leaf
  31049762820580) (.empty)))) (.node (.node (.node (.leaf 22675276939924) (.leaf 67806908105311))
  (.node (.leaf 70318971820991) (.empty))) (.node (.node (.leaf 254428792921409) (.empty)) (.node
  (.leaf 222514045513463) (.empty))))) (.node (.node (.node (.node (.leaf 38970952948088) (.leaf
  92283368266364)) (.node (.leaf 136529543334539) (.empty))) (.node (.node (.leaf 95813137389460)
  (.empty)) (.node (.leaf 46986940272180) (.empty)))) (.node (.node (.node (.leaf 11189097554299)
  (.empty)) (.node (.leaf 76314766917084) (.empty))) (.node (.node (.leaf 52756001891076)
  (.empty)) (.node (.leaf 25705081892446) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  217051518740006) (.leaf 51541196017594)) (.node (.leaf 24466917220546) (.empty))) (.node (.node
  (.leaf 152947680788352) (.empty)) (.node (.leaf 107322113742121) (.empty)))) (.node (.node
  (.node (.leaf 31239852989308) (.leaf 1142376035481300)) (.node (.leaf 72592149295071) (.empty)))
  (.node (.node (.leaf 50085404703738) (.empty)) (.node (.leaf 302405550779060) (.empty)))))
  (.node (.node (.node (.node (.leaf 20457076809494) (.leaf 171991357293634)) (.node (.leaf
  364411375323640) (.empty))) (.node (.node (.leaf 175056057527082) (.empty)) (.node (.leaf
  48589420043404) (.empty)))) (.node (.node (.node (.leaf 10817120707229) (.empty)) (.node (.leaf
  13886259171659) (.empty))) (.node (.node (.leaf 11907371253920) (.empty)) (.node (.leaf
  19266019076734) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 264297191741542)
  (.leaf 74508088359602)) (.node (.leaf 54061160840975) (.empty))) (.node (.node (.leaf
  44789871553654) (.empty)) (.node (.leaf 73139369595909) (.empty)))) (.node (.node (.node (.leaf
  89632281971460) (.leaf 71716073645881)) (.node (.leaf 18944798116405) (.empty))) (.node (.node
  (.leaf 507847950602748) (.empty)) (.node (.leaf 108598590295049) (.empty))))) (.node (.node
  (.node (.node (.leaf 106218619820522) (.leaf 112210523619114)) (.node (.leaf 31370618948244)
  (.empty))) (.node (.node (.leaf 29621025665995) (.empty)) (.node (.leaf 62967870939380)
  (.empty)))) (.node (.node (.node (.leaf 125434237138187) (.empty)) (.node (.leaf 29922877162190)
  (.empty))) (.node (.node (.leaf 27668047135044) (.empty)) (.node (.leaf 84248144819169)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 28073691508472) (.leaf 388238137951662))
  (.node (.leaf 23936997443570) (.empty))) (.node (.node (.leaf 172150962013984) (.empty)) (.node
  (.leaf 183897894170669) (.empty)))) (.node (.node (.node (.leaf 76888849428213) (.leaf
  506338172198186)) (.node (.leaf 8827809714346) (.empty))) (.node (.node (.leaf 85822610261985)
  (.empty)) (.node (.leaf 141176139051348) (.empty))))) (.node (.node (.node (.node (.leaf
  123252771411808) (.leaf 134811389507054)) (.node (.leaf 89049032910144) (.empty))) (.node (.node
  (.leaf 44717615433098) (.empty)) (.node (.leaf 31845225091344) (.empty)))) (.node (.node (.node
  (.leaf 24586134386674) (.empty)) (.node (.leaf 20210074826973) (.empty))) (.node (.node (.leaf
  38773770041243) (.empty)) (.node (.leaf 356779327950492) (.empty)))))))))

/-- Certificate definition `mergedSub10_6`. -/
def mergedSub10_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1623426736297254) (.leaf
  47109452511048)) (.node (.leaf 24968298652805) (.empty))) (.node (.node (.leaf 72694568263152)
  (.empty)) (.node (.leaf 62104209988525) (.empty)))) (.node (.node (.node (.leaf 17714433940348)
  (.leaf 307231451612454)) (.node (.leaf 29604888996738) (.empty))) (.node (.node (.leaf
  40554517419126) (.empty)) (.node (.leaf 148201785339596) (.empty))))) (.node (.node (.node
  (.node (.leaf 58710553274490) (.leaf 97675954252992)) (.node (.leaf 69694041252956) (.empty)))
  (.node (.node (.leaf 71733378650866) (.empty)) (.node (.leaf 510149710291625) (.empty)))) (.node
  (.node (.node (.leaf 21540906077010) (.leaf 239324047413327)) (.node (.leaf 24155565914772)
  (.empty))) (.node (.node (.leaf 45168640754610) (.empty)) (.node (.leaf 397091272731618)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 204164137591278) (.leaf 41327203828492))
  (.node (.leaf 474375341247296) (.empty))) (.node (.node (.leaf 132296982889311) (.empty)) (.node
  (.leaf 35713689508131) (.empty)))) (.node (.node (.node (.leaf 46844288359954) (.leaf
  812946102147598)) (.node (.leaf 37317077724345) (.empty))) (.node (.node (.leaf 96782633066450)
  (.empty)) (.node (.leaf 51597871942378) (.empty))))) (.node (.node (.node (.node (.leaf
  41346185016123) (.leaf 90378500013017)) (.node (.leaf 27254566192073) (.empty))) (.node (.node
  (.leaf 20610921063501) (.empty)) (.node (.leaf 5540516504755486) (.empty)))) (.node (.node
  (.node (.leaf 13356356642292) (.empty)) (.node (.leaf 16166685237074) (.empty))) (.node (.node
  (.leaf 10703517058496) (.empty)) (.node (.leaf 24763359958659) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 51477070478087) (.leaf 30928638061247)) (.node (.leaf
  27042625716072) (.empty))) (.node (.node (.leaf 1032684701409359) (.empty)) (.node (.leaf
  24420630793822) (.empty)))) (.node (.node (.node (.leaf 57322126292055) (.leaf 88710902723178))
  (.node (.leaf 18842960248577) (.empty))) (.node (.node (.leaf 426507219185449) (.empty)) (.node
  (.leaf 90951023556625) (.empty))))) (.node (.node (.node (.node (.leaf 34464716049500) (.leaf
  84654361332497)) (.node (.leaf 29206905723437) (.empty))) (.node (.node (.leaf 30144663197940)
  (.empty)) (.node (.leaf 155744185360645) (.empty)))) (.node (.node (.node (.leaf 21818916653651)
  (.empty)) (.node (.leaf 31821482444081) (.empty))) (.node (.node (.leaf 321508357133165)
  (.empty)) (.node (.leaf 33784704868489) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  34393746979091) (.leaf 39258628995538)) (.node (.leaf 29887183664188) (.empty))) (.node (.node
  (.leaf 41507328295226) (.empty)) (.node (.leaf 168823911978335) (.empty)))) (.node (.node (.node
  (.leaf 71429447079852) (.leaf 153985796173040)) (.node (.leaf 34844344505275) (.empty))) (.node
  (.node (.leaf 122783721449433) (.empty)) (.node (.leaf 89461017742600) (.empty))))) (.node
  (.node (.node (.node (.leaf 52640070740702) (.leaf 355724267535595)) (.node (.leaf
  10090945546873) (.empty))) (.node (.node (.leaf 192438976681080) (.empty)) (.node (.leaf
  120905716486425) (.empty)))) (.node (.node (.node (.leaf 32861563632494) (.empty)) (.node (.leaf
  22985365116020) (.empty))) (.node (.node (.leaf 66925319646233) (.empty)) (.node (.leaf
  43243299896466) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  160907062871140) (.leaf 31753237813739)) (.node (.leaf 20308103055989) (.empty))) (.node (.node
  (.leaf 35537139163435) (.empty)) (.node (.leaf 24033204477511) (.empty)))) (.node (.node (.node
  (.leaf 119753363248728) (.leaf 29691274634816)) (.node (.leaf 91952421036187) (.empty))) (.node
  (.node (.leaf 119957511721278) (.empty)) (.node (.leaf 62248781967242) (.empty))))) (.node
  (.node (.node (.node (.leaf 25937354092598) (.leaf 123068962030934)) (.node (.leaf
  11798569334288) (.empty))) (.node (.node (.leaf 35405520478874) (.empty)) (.node (.leaf
  48101223174446) (.empty)))) (.node (.node (.node (.leaf 17892683412605) (.leaf
  2930793868293288)) (.node (.leaf 113710837020192) (.empty))) (.node (.node (.leaf
  34417511871855) (.empty)) (.node (.leaf 181139562893549) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 178991020523138) (.leaf 61582192744677)) (.node (.leaf 53732978412206)
  (.empty))) (.node (.node (.leaf 18935996580879) (.empty)) (.node (.leaf 125568685038365)
  (.empty)))) (.node (.node (.node (.leaf 11435272320949) (.leaf 330086957462970)) (.node (.leaf
  131953929042585) (.empty))) (.node (.node (.leaf 108791494080405) (.empty)) (.node (.leaf
  70875687791522) (.empty))))) (.node (.node (.node (.node (.leaf 60573889692148) (.leaf
  58561281024415)) (.node (.leaf 117571988994381) (.empty))) (.node (.node (.leaf 62615046730266)
  (.empty)) (.node (.leaf 22049379940177) (.empty)))) (.node (.node (.node (.leaf 19848488396284)
  (.empty)) (.node (.leaf 28464660698098) (.empty))) (.node (.node (.leaf 26920328347114)
  (.empty)) (.node (.leaf 122090204773076) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 71026100668777) (.leaf 104778759394766)) (.node (.leaf 148398671539779) (.empty)))
  (.node (.node (.leaf 64414750230081) (.empty)) (.node (.leaf 61000660277888) (.empty)))) (.node
  (.node (.node (.leaf 20928766770744) (.leaf 77445895798896)) (.node (.leaf 21860372149120)
  (.empty))) (.node (.node (.leaf 3187904165964573) (.empty)) (.node (.leaf 152397125709670)
  (.empty))))) (.node (.node (.node (.node (.leaf 47384124831586) (.leaf 613329069681139)) (.node
  (.leaf 6015970947692) (.empty))) (.node (.node (.leaf 13027016724359) (.empty)) (.node (.leaf
  30433689455107) (.empty)))) (.node (.node (.node (.leaf 186315233983009) (.empty)) (.node (.leaf
  67571136100132) (.empty))) (.node (.node (.leaf 20605909171480) (.empty)) (.node (.leaf
  72800845722977) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 45241277816658) (.leaf
  220235687789229)) (.node (.leaf 15694819196227) (.empty))) (.node (.node (.leaf 58716773044507)
  (.empty)) (.node (.leaf 215547661000285) (.empty)))) (.node (.node (.node (.leaf
  145569478285998) (.leaf 98646850141559)) (.node (.leaf 42740536139890) (.empty))) (.node (.node
  (.leaf 139918737624559) (.empty)) (.node (.leaf 135903037368126) (.empty))))) (.node (.node
  (.node (.node (.leaf 273544977495794) (.leaf 71322478560514)) (.node (.leaf 17158159162897)
  (.empty))) (.node (.node (.leaf 69306907268685) (.empty)) (.node (.leaf 25960625925817)
  (.empty)))) (.node (.node (.node (.leaf 67861514808471) (.empty)) (.node (.leaf 50005651376375)
  (.empty))) (.node (.node (.leaf 145834396320599) (.empty)) (.node (.leaf 93893797223190)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 191269853331129)
  (.leaf 57709413507868)) (.node (.leaf 39096405673169) (.empty))) (.node (.node (.leaf
  41342992081127) (.empty)) (.node (.leaf 38552094347941) (.empty)))) (.node (.node (.node (.leaf
  73892011429288) (.leaf 195418928091233)) (.node (.leaf 41179173449273) (.empty))) (.node (.node
  (.leaf 85886424408088) (.empty)) (.node (.leaf 69996027639699) (.empty))))) (.node (.node (.node
  (.node (.leaf 52829910358112) (.leaf 1542929467633287)) (.node (.leaf 43437719003646) (.empty)))
  (.node (.node (.leaf 85085188848747) (.empty)) (.node (.leaf 27666019049642) (.empty)))) (.node
  (.node (.node (.leaf 22391269630752) (.leaf 1458439899046962)) (.node (.leaf 12631847824623)
  (.empty))) (.node (.node (.leaf 75270402330565) (.empty)) (.node (.leaf 70828439965138)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 44740349926809) (.leaf 32056114149655))
  (.node (.leaf 58046740527388) (.empty))) (.node (.node (.leaf 594688684332368) (.empty)) (.node
  (.leaf 37823745013424) (.empty)))) (.node (.node (.node (.leaf 25020888410304) (.leaf
  2946477332276942)) (.node (.leaf 15314313615513) (.empty))) (.node (.node (.leaf
  246284868447168) (.empty)) (.node (.leaf 43011069812295) (.empty))))) (.node (.node (.node
  (.node (.leaf 87124121255684) (.leaf 164223198505450)) (.node (.leaf 21004086092357) (.empty)))
  (.node (.node (.leaf 186951294211177) (.empty)) (.node (.leaf 93153032774091) (.empty)))) (.node
  (.node (.node (.leaf 17623963031679) (.empty)) (.node (.leaf 14675925842950) (.empty))) (.node
  (.node (.leaf 128614254790369) (.empty)) (.node (.leaf 102700654096154) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 40033708143880) (.leaf 40643955100790)) (.node (.leaf
  25697220661074) (.empty))) (.node (.node (.leaf 63845472652619) (.empty)) (.node (.leaf
  1235493474968453) (.empty)))) (.node (.node (.node (.leaf 49297066714211) (.leaf
  71280755076769)) (.node (.leaf 11694857282388) (.empty))) (.node (.node (.leaf 292848487645801)
  (.empty)) (.node (.leaf 61380503003628) (.empty))))) (.node (.node (.node (.node (.leaf
  41232227746039) (.leaf 82296579430676)) (.node (.leaf 22926866512764) (.empty))) (.node (.node
  (.leaf 36169855441508) (.empty)) (.node (.leaf 60350414189855) (.empty)))) (.node (.node (.node
  (.leaf 50755572896012) (.empty)) (.node (.leaf 171155971178072) (.empty))) (.node (.node (.leaf
  66263962481638) (.empty)) (.node (.leaf 44244875200593) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 36940419037885) (.leaf 52297138473260)) (.node (.leaf 17398270075574)
  (.empty))) (.node (.node (.leaf 29319343584357) (.empty)) (.node (.leaf 468920027772138)
  (.empty)))) (.node (.node (.node (.leaf 160124109002781) (.leaf 177550035130566)) (.node (.leaf
  107985666284380) (.empty))) (.node (.node (.leaf 73594172061931) (.empty)) (.node (.leaf
  50112025009663) (.empty))))) (.node (.node (.node (.node (.leaf 22315913985575) (.leaf
  78871154157364)) (.node (.leaf 12062357013515) (.empty))) (.node (.node (.leaf 56139644312692)
  (.empty)) (.node (.leaf 21941138513938) (.empty)))) (.node (.node (.node (.leaf 21526509282409)
  (.empty)) (.node (.leaf 110510524944262) (.empty))) (.node (.node (.leaf 360201072130170)
  (.empty)) (.node (.leaf 50835347226249) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 193512019203509) (.leaf 62887945903815)) (.node (.leaf 65689319963515)
  (.empty))) (.node (.node (.leaf 52823172135381) (.empty)) (.node (.leaf 14992203941855)
  (.empty)))) (.node (.node (.node (.leaf 623712771632732) (.leaf 50986003791901)) (.node (.leaf
  24566494116971) (.empty))) (.node (.node (.leaf 193012992343103) (.empty)) (.node (.leaf
  89528852900889) (.empty))))) (.node (.node (.node (.node (.leaf 74039913994425) (.leaf
  57477565841004)) (.node (.leaf 9840993151561) (.empty))) (.node (.node (.leaf 79838667213582)
  (.empty)) (.node (.leaf 35824232330545) (.empty)))) (.node (.node (.node (.leaf 26801902757470)
  (.leaf 11694541926967492)) (.node (.leaf 67745096011538) (.empty))) (.node (.node (.leaf
  14577963964490) (.empty)) (.node (.leaf 152731793880373) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 455059279669780) (.leaf 29113332140472)) (.node (.leaf 30785082494248)
  (.empty))) (.node (.node (.leaf 31503945941129) (.empty)) (.node (.leaf 74108430115356)
  (.empty)))) (.node (.node (.node (.leaf 22014225879628) (.leaf 141526864977868)) (.node (.leaf
  60951502068654) (.empty))) (.node (.node (.leaf 45359342131253) (.empty)) (.node (.leaf
  3065069880060744) (.empty))))) (.node (.node (.node (.node (.leaf 121555567546147) (.leaf
  154597577458828)) (.node (.leaf 10907941723113) (.empty))) (.node (.node (.leaf 473065827893445)
  (.empty)) (.node (.leaf 37341060725776) (.empty)))) (.node (.node (.node (.leaf 14832318901729)
  (.empty)) (.node (.leaf 34692858894844) (.empty))) (.node (.node (.leaf 13608574843287)
  (.empty)) (.node (.leaf 250151632226826) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 84402504880446) (.leaf 17135464949090)) (.node (.leaf 742961148553140) (.empty)))
  (.node (.node (.leaf 73382282043744) (.empty)) (.node (.leaf 50858576231523) (.empty)))) (.node
  (.node (.node (.leaf 8032593116739) (.leaf 79667158439386)) (.node (.leaf 23255374055296)
  (.empty))) (.node (.node (.leaf 235864225746098) (.empty)) (.node (.leaf 59707476659920)
  (.empty))))) (.node (.node (.node (.node (.leaf 92815294374689) (.leaf 90488483635968)) (.node
  (.leaf 15473395888976) (.empty))) (.node (.node (.leaf 69975959798936) (.empty)) (.node (.leaf
  124293531316717) (.empty)))) (.node (.node (.node (.leaf 28040585812838) (.empty)) (.node (.leaf
  39816693392445) (.empty))) (.node (.node (.leaf 17878329699886) (.empty)) (.node (.leaf
  34911741997775) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 65181733878405) (.leaf
  152025510432518)) (.node (.leaf 76326000126793) (.empty))) (.node (.node (.leaf 184919792337465)
  (.empty)) (.node (.leaf 178937069631374) (.empty)))) (.node (.node (.node (.leaf 19589932361417)
  (.leaf 181210611300070)) (.node (.leaf 28157365960930) (.empty))) (.node (.node (.leaf
  105452720300991) (.empty)) (.node (.leaf 281350034320060) (.empty))))) (.node (.node (.node
  (.node (.leaf 41209751155583) (.leaf 232776930227823)) (.node (.leaf 207895042823368) (.empty)))
  (.node (.node (.leaf 58123163291351) (.empty)) (.node (.leaf 12315732634676) (.empty)))) (.node
  (.node (.node (.leaf 39374920247893) (.empty)) (.node (.leaf 15792106191445) (.empty))) (.node
  (.node (.leaf 91786024901997) (.empty)) (.node (.leaf 14399564912003) (.empty)))))))))

/-- Certificate definition `mergedSub10_7`. -/
def mergedSub10_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 236004149466155) (.leaf
  190336616428516)) (.node (.leaf 58824432483784) (.empty))) (.node (.node (.leaf 47222942825095)
  (.empty)) (.node (.leaf 36835952843288) (.empty)))) (.node (.node (.node (.leaf 950491085216132)
  (.leaf 43277686701449)) (.node (.leaf 9947696390802) (.empty))) (.node (.node (.leaf
  33429920339177) (.empty)) (.node (.leaf 19242061813646) (.empty))))) (.node (.node (.node (.node
  (.leaf 43764872953893) (.leaf 124674616409481)) (.node (.leaf 20126795042026) (.empty))) (.node
  (.node (.leaf 87388415063728) (.empty)) (.node (.leaf 176457747335238) (.empty)))) (.node (.node
  (.node (.leaf 47306008369180) (.leaf 1322920482963820)) (.node (.leaf 40986025525045) (.empty)))
  (.node (.node (.leaf 202052668546860) (.empty)) (.node (.leaf 58324954909895) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 45555953136196) (.leaf 178162213444691)) (.node (.leaf
  129801078878884) (.empty))) (.node (.node (.leaf 22491267601262) (.empty)) (.node (.leaf
  53657206161710) (.empty)))) (.node (.node (.node (.leaf 81630298981209) (.leaf 326116088663161))
  (.node (.leaf 11123880597629) (.empty))) (.node (.node (.leaf 277609451233126) (.empty)) (.node
  (.leaf 85509805129215) (.empty))))) (.node (.node (.node (.node (.leaf 36452214334548) (.leaf
  257412578583348)) (.node (.leaf 10527123883148) (.empty))) (.node (.node (.leaf 23720104933824)
  (.empty)) (.node (.leaf 53259342773171) (.empty)))) (.node (.node (.node (.leaf 188202820756281)
  (.empty)) (.node (.leaf 45888954826905) (.empty))) (.node (.node (.leaf 82554441076716)
  (.empty)) (.node (.leaf 141257206960008) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 115027145785945) (.leaf 40386974615518)) (.node (.leaf 226236845935955) (.empty)))
  (.node (.node (.leaf 448028163062499) (.empty)) (.node (.leaf 30995913804378) (.empty)))) (.node
  (.node (.node (.leaf 27489911072100) (.leaf 58885008288770)) (.node (.leaf 12508395252516)
  (.empty))) (.node (.node (.leaf 91904224699391) (.empty)) (.node (.leaf 104930876953117)
  (.empty))))) (.node (.node (.node (.node (.leaf 27173337239665) (.leaf 111505197241050)) (.node
  (.leaf 95387710817880) (.empty))) (.node (.node (.leaf 37450975090796) (.empty)) (.node (.leaf
  236327735898620) (.empty)))) (.node (.node (.node (.leaf 36762244653104) (.empty)) (.node (.leaf
  25266291911292) (.empty))) (.node (.node (.leaf 12150818935093) (.empty)) (.node (.leaf
  23261721453915) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 61161794805432) (.leaf
  16143016247915)) (.node (.leaf 55790885830746) (.empty))) (.node (.node (.leaf 143173940684500)
  (.empty)) (.node (.leaf 809051972968766) (.empty)))) (.node (.node (.node (.leaf 52432462443102)
  (.leaf 373518409002354)) (.node (.leaf 23059632049387) (.empty))) (.node (.node (.leaf
  87948437100441) (.empty)) (.node (.leaf 59525932426138) (.empty))))) (.node (.node (.node (.node
  (.leaf 10481112573390) (.leaf 385943327183779)) (.node (.leaf 172729940297041) (.empty))) (.node
  (.node (.leaf 56836608495180) (.empty)) (.node (.leaf 54103542232884) (.empty)))) (.node (.node
  (.node (.leaf 37409354433264) (.empty)) (.node (.leaf 21662565259308) (.empty))) (.node (.node
  (.leaf 106949957815946) (.empty)) (.node (.leaf 62789970123072) (.empty)))))))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 174749833646362) (.leaf 19114127594846)) (.node (.leaf
  39727613887276) (.empty))) (.node (.node (.leaf 47856688550808) (.empty)) (.node (.leaf
  194241915138032) (.empty)))) (.node (.node (.node (.leaf 59355938781726) (.leaf 41152989100942))
  (.node (.leaf 22965486110002) (.empty))) (.node (.node (.leaf 315195994860891) (.empty)) (.node
  (.leaf 60255496334182) (.empty))))) (.node (.node (.node (.node (.leaf 36486395481589) (.leaf
  191140487812179)) (.node (.leaf 34649778357608) (.empty))) (.node (.node (.leaf 23636549179953)
  (.empty)) (.node (.leaf 298969079553485) (.empty)))) (.node (.node (.node (.leaf 32953475105764)
  (.leaf 672792542085903)) (.node (.leaf 18018520664810) (.empty))) (.node (.node (.leaf
  20072488563254) (.empty)) (.node (.leaf 300907376197415) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 45935767960929) (.leaf 57518394472171)) (.node (.leaf 54385518262803)
  (.empty))) (.node (.node (.leaf 20931902496192) (.empty)) (.node (.leaf 241628227416548)
  (.empty)))) (.node (.node (.node (.leaf 41184154997857) (.leaf 196045743684087)) (.node (.leaf
  176229218701395) (.empty))) (.node (.node (.leaf 37819024207328) (.empty)) (.node (.leaf
  27325839230856) (.empty))))) (.node (.node (.node (.node (.leaf 40330540121450) (.leaf
  147854681942217)) (.node (.leaf 8493602180136) (.empty))) (.node (.node (.leaf 152509217114167)
  (.empty)) (.node (.leaf 75610643709888) (.empty)))) (.node (.node (.node (.leaf 16574609489084)
  (.empty)) (.node (.leaf 22671654332342) (.empty))) (.node (.node (.leaf 27103813824094)
  (.empty)) (.node (.leaf 71846802143311) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 50319317679055) (.leaf 62382988265121)) (.node (.leaf 104438325438609) (.empty))) (.node
  (.node (.leaf 204254188374214) (.empty)) (.node (.leaf 23052398174293) (.empty)))) (.node (.node
  (.node (.leaf 18046717358607) (.leaf 170685858467904)) (.node (.leaf 46401680332376) (.empty)))
  (.node (.node (.leaf 2764057321814653) (.empty)) (.node (.leaf 97186250606896) (.empty)))))
  (.node (.node (.node (.node (.leaf 376778525198577) (.leaf 33685795711218)) (.node (.leaf
  15730897572911) (.empty))) (.node (.node (.leaf 102015504073322) (.empty)) (.node (.leaf
  30595438594372) (.empty)))) (.node (.node (.node (.leaf 17478556332182) (.empty)) (.node (.leaf
  32463274866902) (.empty))) (.node (.node (.leaf 37973697708998) (.empty)) (.node (.leaf
  230905486038120) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 96919194471136) (.leaf
  146170909169104)) (.node (.leaf 21410454437268) (.empty))) (.node (.node (.leaf 87007196179488)
  (.empty)) (.node (.leaf 156982066302704) (.empty)))) (.node (.node (.node (.leaf 29345316905962)
  (.leaf 553001485533391)) (.node (.leaf 57988587655363) (.empty))) (.node (.node (.leaf
  79731893097145) (.empty)) (.node (.leaf 1417914005314119) (.empty))))) (.node (.node (.node
  (.node (.leaf 73407074949291) (.leaf 80244652276393)) (.node (.leaf 48050165788065) (.empty)))
  (.node (.node (.leaf 3553139638258808) (.empty)) (.node (.leaf 20109066859617) (.empty))))
  (.node (.node (.node (.leaf 15120980417859) (.empty)) (.node (.leaf 11167269893181) (.empty)))
  (.node (.node (.leaf 14244554093877) (.empty)) (.node (.leaf 12182955746728) (.empty)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 115205597137752) (.leaf
  122650036864839)) (.node (.leaf 183238200368413) (.empty))) (.node (.node (.leaf 51513410819411)
  (.empty)) (.node (.leaf 185705301221377) (.empty)))) (.node (.node (.node (.leaf
  142329330240400) (.leaf 53040612676743)) (.node (.leaf 41495178883734) (.empty))) (.node (.node
  (.leaf 54998017312909) (.empty)) (.node (.leaf 59372690379205) (.empty))))) (.node (.node (.node
  (.node (.leaf 29836728003775) (.leaf 295771764397501)) (.node (.leaf 13371432304439) (.empty)))
  (.node (.node (.leaf 24532950298450) (.empty)) (.node (.leaf 40034564192429) (.empty)))) (.node
  (.node (.node (.leaf 15855294654410) (.leaf 190534131139245)) (.node (.leaf 11632310967136)
  (.empty))) (.node (.node (.leaf 1970885439245356) (.empty)) (.node (.leaf 53338679215928)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 49921897610931) (.leaf 108366868852868))
  (.node (.leaf 89119227993131) (.empty))) (.node (.node (.leaf 25924269350049) (.empty)) (.node
  (.leaf 78844013189659) (.empty)))) (.node (.node (.node (.leaf 34153683734610) (.leaf
  220038203495675)) (.node (.leaf 68120217104434) (.empty))) (.node (.node (.leaf 266272365959226)
  (.empty)) (.node (.leaf 23286815682568) (.empty))))) (.node (.node (.node (.node (.leaf
  20459100768559) (.leaf 192183839084384)) (.node (.leaf 9276125572548) (.empty))) (.node (.node
  (.leaf 25470821241908) (.empty)) (.node (.leaf 25163190753277) (.empty)))) (.node (.node (.node
  (.leaf 56936328782271) (.empty)) (.node (.leaf 68731949859896) (.empty))) (.node (.node (.leaf
  130802325121785) (.empty)) (.node (.leaf 51117295403369) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 182858747085687) (.leaf 98041739772922)) (.node (.leaf
  38331235040669) (.empty))) (.node (.node (.leaf 64923425270505) (.empty)) (.node (.leaf
  28479150855944) (.empty)))) (.node (.node (.node (.leaf 153695171571948) (.leaf 91999346285597))
  (.node (.leaf 26127033411322) (.empty))) (.node (.node (.leaf 156134333247240) (.empty)) (.node
  (.leaf 190294259854321) (.empty))))) (.node (.node (.node (.node (.leaf 190127769358787) (.leaf
  54423480248823)) (.node (.leaf 20819779993784) (.empty))) (.node (.node (.leaf 47120802715612)
  (.empty)) (.node (.leaf 130583743123866) (.empty)))) (.node (.node (.node (.leaf 22688626543561)
  (.empty)) (.node (.leaf 82816736147418) (.empty))) (.node (.node (.leaf 17413376352654)
  (.empty)) (.node (.leaf 51485201450842) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  364224796375408) (.leaf 51311767091669)) (.node (.leaf 22274636274969) (.empty))) (.node (.node
  (.leaf 39271461996348) (.empty)) (.node (.leaf 286801752137610) (.empty)))) (.node (.node (.node
  (.leaf 37592509437020) (.leaf 132201900901389)) (.node (.leaf 24107454449236) (.empty))) (.node
  (.node (.leaf 50423231365160) (.empty)) (.node (.leaf 615459768910443) (.empty))))) (.node
  (.node (.node (.node (.leaf 25046153391979) (.leaf 236347146161562)) (.node (.leaf
  29327035392388) (.empty))) (.node (.node (.leaf 147414879385461) (.empty)) (.node (.leaf
  189563938721580) (.empty)))) (.node (.node (.node (.leaf 27407652142698) (.empty)) (.node (.leaf
  79257451147643) (.empty))) (.node (.node (.leaf 34483141444594) (.empty)) (.node (.leaf
  17263633993809) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  242164661239194) (.leaf 20414705130101)) (.node (.leaf 55240291022702) (.empty))) (.node (.node
  (.leaf 325169204723130) (.empty)) (.node (.leaf 16044446061377) (.empty)))) (.node (.node (.node
  (.leaf 14821049612590) (.leaf 140663878420348)) (.node (.leaf 7163023880818) (.empty))) (.node
  (.node (.leaf 171948937188645) (.empty)) (.node (.leaf 453299939934078) (.empty))))) (.node
  (.node (.node (.node (.leaf 31664953991185) (.leaf 1577870405006875)) (.node (.leaf
  37778773898900) (.empty))) (.node (.node (.leaf 41160256495149) (.empty)) (.node (.leaf
  79117235536621) (.empty)))) (.node (.node (.node (.leaf 33265900802295) (.empty)) (.node (.leaf
  38085612567356) (.empty))) (.node (.node (.leaf 18392842278764) (.empty)) (.node (.leaf
  31648279553736) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 31362097016452) (.leaf
  33767963108885)) (.node (.leaf 23575777194426) (.empty))) (.node (.node (.leaf 1019559885498705)
  (.empty)) (.node (.leaf 127262703517102) (.empty)))) (.node (.node (.node (.leaf 22984205981637)
  (.leaf 1979145241423431)) (.node (.leaf 62024846363749) (.empty))) (.node (.node (.leaf
  32837413162800) (.empty)) (.node (.leaf 97947336689630) (.empty))))) (.node (.node (.node (.node
  (.leaf 62022632624217) (.leaf 1289950118802416)) (.node (.leaf 12206543287296) (.empty))) (.node
  (.node (.leaf 122208401125539) (.empty)) (.node (.leaf 99547638099670) (.empty)))) (.node (.node
  (.node (.leaf 73228491511267) (.empty)) (.node (.leaf 20589812022523) (.empty))) (.node (.node
  (.leaf 27024871820270) (.empty)) (.node (.leaf 23669015701003) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 115255963394341) (.leaf 13117830734238)) (.node (.leaf
  173181431776040) (.empty))) (.node (.node (.leaf 55967247767693) (.empty)) (.node (.leaf
  113786495940755) (.empty)))) (.node (.node (.node (.leaf 41258048677708) (.leaf
  157282041617313)) (.node (.leaf 136060226860835) (.empty))) (.node (.node (.leaf
  177610391800841) (.empty)) (.node (.leaf 87386027076249) (.empty))))) (.node (.node (.node
  (.node (.leaf 158995265182659) (.leaf 41329170819510)) (.node (.leaf 88380373971198) (.empty)))
  (.node (.node (.leaf 11218591815182) (.empty)) (.node (.leaf 60372608726858) (.empty)))) (.node
  (.node (.node (.leaf 15822466903558) (.empty)) (.node (.leaf 76813390630715) (.empty))) (.node
  (.node (.leaf 15420877525235) (.empty)) (.node (.leaf 136443797933583) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 37351293135228) (.leaf 31399078651812)) (.node (.leaf
  18336205344709) (.empty))) (.node (.node (.leaf 64747181466732) (.empty)) (.node (.leaf
  65027541911306) (.empty)))) (.node (.node (.node (.leaf 24107171147136) (.leaf 515854559643862))
  (.node (.leaf 140489983814806) (.empty))) (.node (.node (.leaf 69052831062853) (.empty)) (.node
  (.leaf 230614308112890) (.empty))))) (.node (.node (.node (.node (.leaf 76084473354302) (.leaf
  97199878886317)) (.node (.leaf 33837049159596) (.empty))) (.node (.node (.leaf 98496999986244)
  (.empty)) (.node (.leaf 73466102872030) (.empty)))) (.node (.node (.node (.leaf 16259574848674)
  (.empty)) (.node (.leaf 14811793337830) (.empty))) (.node (.node (.leaf 77443390486233)
  (.empty)) (.node (.leaf 77505646312116) (.empty)))))))))

/-- Certificate definition `mergedTree10`. -/
def mergedTree10 : NatTree :=
  .node
    (.node (.node mergedSub10_0 mergedSub10_1) (.node mergedSub10_2 mergedSub10_3))
    (.node (.node mergedSub10_4 mergedSub10_5) (.node mergedSub10_6 mergedSub10_7))

theorem mergedTree10_def :
    mergedTree10 =
      .node
        (.node (.node mergedSub10_0 mergedSub10_1) (.node mergedSub10_2 mergedSub10_3))
        (.node (.node mergedSub10_4 mergedSub10_5) (.node mergedSub10_6 mergedSub10_7)) := rfl

end Papers.arxiv_2110_07264
