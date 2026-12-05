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
# Precomputed sparse incoming-weight trees (block 8) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree40Val`. -/
def subTree40Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 256773900136594) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  279631893746929)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 62050002787798) (.empty)) (.empty))))))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 200962792832217) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 117318462977750)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 84167613553147) (.empty))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 441871879139276)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 191312170312383) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.leaf 135315698548440)
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 1101242015591890)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 62011680722866) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 83651292033964) (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  298324134593198)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 134472787898100) (.empty)) (.empty))))))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 425083728152615) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 48792818174481) (.empty)) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 238903722200050)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 189825128636627) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 445742276016414)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 36781891308962) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 558275237841377) (.empty)) (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  356728976127504) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 304383185751299)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 325168205046134) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 95666792474867) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 31704316128888) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 1717491033127075))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 63465934675538) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 821628315082457)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 88053674207714) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 396953999130589) (.empty)) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 117880822378305)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  45738614182751) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 12212656838982927)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  285481870892597) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 120350728956301) (.empty)) (.empty))) (.empty)) (.empty))))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 282484708446496) (.empty)) (.empty))))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 72536691530498)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 456306908838706)
  (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 184226244650020)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 23622570474893)
  (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 125782911178280) (.empty)) (.empty))) (.empty)) (.empty))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  94836248524266) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 278910940512959)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 32013459385345) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 55574087775848) (.empty))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  468039057082375)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 33342010289058) (.empty)) (.empty))) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  208832385902875) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 136714474096689)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  135243125530490) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 669433654104103)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 264961397199629) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 133850156812900) (.empty)) (.empty))) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 4168015499789419) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 237211046907028)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 39208769941481) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 503732020899598)
  (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 543782115525441) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  69040978240130)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 54495795297293) (.empty)) (.empty))) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 263846906972378))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 29694161590216) (.empty)) (.empty))))))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 297628458530186) (.empty))
  (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 799211869562366)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 39276668231734) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 229432571094857) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 39624857585903) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.leaf 4082263557783352) (.empty)))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 116119930591932)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 53745374260060) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 403709795843306)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 388809302956828) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 695887966123700) (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 166956015625375) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 95302920428846)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 95566452415383)
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 1254563653637034)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 100340477587617) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 370068035167254) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  73646998516880) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 99920030464226)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 43931846608149) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 576709525106776)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 24864604007431) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 72314351309306) (.empty)) (.empty))) (.empty)) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  124376283967745) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 144264705163344)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 41450674322780) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 60346458170932) (.empty))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  351044869352590)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 87948389463511) (.empty)) (.empty))) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  289684546589998)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 130475900703068) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 572597319953368) (.empty)) (.empty)))))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 382538642861623)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 71062149902491) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 74435755008374) (.empty)) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 188776671948413)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  81600553809240) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 3989805931738192) (.empty)) (.empty)))))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  160514121043450) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 157983379228269)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 110171961872652) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 1181156027917811)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 40625268262766) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 158165764899861) (.empty)) (.empty))) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 211674656259756)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 98060517853983)
  (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 283591740617502) (.empty)) (.empty))))))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 72440309491448) (.empty))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 280720989999806)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 79397668736328) (.empty))
  (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 809928473965511)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 145890752861414)
  (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 172150962013984) (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  123068962030934)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 145834396320599) (.empty)) (.empty))))))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  1542929467633287)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 360201072130170) (.empty)) (.empty)))))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  184919792337465) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  106949957815946) (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 191140487812179)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 87007196179488) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 295771764397501)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 34483141444594) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 64747181466732) (.empty)) (.empty))) (.empty)) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  135483117537542) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 160961005955161)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 63098560556632) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 49633281038723) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 45897780949954) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 409117430997999))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 205953796293330) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 353188912537470)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 131911481749103) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 501056712981632) (.empty)) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 408112035849766)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  58283608721541) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 6109777695803023)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 127476154924190)
  (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 204585659725510) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  86472949165190)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 138345841339476) (.empty)) (.empty))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  164172589062930)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 53976389333393) (.empty)) (.empty)))))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  365794213667272) (.empty)) (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  986566756320394)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 77964259279524) (.empty)) (.empty))))))))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 119481575776183) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 53782601381822) (.empty)) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 171472427926710)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 110370219052000) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 213816811111209)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 122280651063504) (.empty))
  (.empty))))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 5404793112015375) (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  183051110022846)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 806210747509960) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 94775854418549) (.empty)) (.empty)))))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 875584519572291)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 55101921189196) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 97271954421553) (.empty)) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 97852400304871) (.empty)) (.empty))))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 106601179890870)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 56620431433422) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 174593187680696)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 65722407441342) (.empty)) (.empty))))))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 78070621790382) (.empty)) (.empty))) (.empty))
  (.empty))))))))))

/-- Certificate definition `subTree41Val`. -/
def subTree41Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 23021766763822) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 232597786028493)) (.empty))
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.leaf 32103006896333) (.empty)) (.empty))) (.empty)) (.empty))))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 31587449717542) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 55201579426875)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 25026150865847) (.empty))
  (.empty))))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 36655076087321) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 105042015253108)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 27125890750697) (.empty)) (.empty)))))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 34080784171862) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 84851633843690)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 30020985394713) (.empty)) (.empty))))))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 43772317441316)
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 146356250546010)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  37639870372499) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 698158176998971)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 26534474446774) (.empty)) (.empty)))))))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 185217905170814)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 31575855064357) (.empty))
  (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 56325005194094) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 92797057674777)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 62478667957783)
  (.empty)) (.empty))))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 51024501915900) (.empty)) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 186804845692821)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 36350901484137) (.empty)) (.empty))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 62253339549364)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  21347254895135) (.empty)) (.empty))))))) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 267291202109568)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  17605805549722) (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 27218150402909) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 67748069161190))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 29005476029921) (.empty)) (.empty))))))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 24037547099265) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  75298965696011)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 76902866839128) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 80593653307286) (.empty)) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 1005365145731466))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 36396484212428) (.empty)) (.empty)))))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 28627891715192)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 107882157189884)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 87949822898919) (.empty)) (.empty))))))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  162358913241962) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 170738167920851)) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 76222980711693) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 51020772831725)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 51497073257589) (.empty))
  (.empty))))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 42338932724416) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 86326752942593)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 19067766240690) (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 25978429356987) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  642724546368258)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 90217525037008) (.empty)) (.empty))))))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 91357046341290) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 250457976510785)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 41351774741615)
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 98376554387966) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 33711020098917) (.empty)) (.empty))))))) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 241851890532623)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 527627697276604) (.empty)) (.empty))))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 68774430781543) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.leaf 43436624188328) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 300452222379216)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 33200763270435) (.empty)) (.empty))))))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 745522379581855)
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 145551788119430)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  111754107278024) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 77704408897173)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 20340746521245) (.empty)) (.empty)))))))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 172305066904974)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 66765216837859) (.empty))
  (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 65546669455716) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 127986129109152)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 60912500109749)
  (.empty)) (.empty))))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 25971435358335) (.empty)) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 95769363338262)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 31452396342337) (.empty)) (.empty))))))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 108042316171151) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 40300207813863) (.empty)) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 342026274224903))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 113858032834021) (.empty)) (.empty))))))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  28856962910575) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 341308347500893)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 368232786024089) (.empty))
  (.empty))))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 60562275091199) (.empty)) (.empty))) (.empty)) (.empty)))) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  61602005494166) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 78081471696826)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 33380923831314) (.empty)) (.empty)))))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 36548671591821) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 60191413597589)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  52426063055397) (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 59911718868577) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 205994557486074))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 66252692614444) (.empty)) (.empty))))))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 67239169529752) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  81220699937655)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 57112957206670) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 307514787925734) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 37110745138481) (.empty)) (.empty))))))) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 126715839248448)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 81395975180169) (.empty)) (.empty))))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 43334018762632) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.leaf 151489648006440) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 194206690405714)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 96648133772377) (.empty)) (.empty))))))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 162209208780824)
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 94278374987182)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 234711503151514)
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.leaf 65230317707582)
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 90221289090241)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 30595171974897) (.empty)) (.empty))))))) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  92283368266364)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 38773770041243) (.empty)) (.empty)))))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  71733378650866) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 84654361332497)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 66925319646233) (.empty)) (.empty)))))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 29319343584357) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 57477565841004)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  91786024901997) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 87388415063728) (.empty)) (.empty))) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 143173940684500) (.empty))
  (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 1577870405006875)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  77443390486233) (.empty)) (.empty)))))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 100267618647132) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  142908947799540)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 70152949231932) (.empty)) (.empty))))))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 110496178665944) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 137491281573643)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 83266668782395)
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 112391720808059)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 56364778910290) (.empty)) (.empty))))))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  122868406927278) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 158456607156414)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  21561109096913) (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 39142377051341) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 127889887563918))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.leaf
  335067327105081) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 52580498682276) (.empty)) (.empty))))))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 53046992937985) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  132623057815256)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 119313677719084) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 60802497898168) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 116944755079582) (.empty)) (.empty))))))) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 194294648179383)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 113961212653015) (.empty)) (.empty))))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 215573234813214) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.leaf 47691819471272) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 168930135327718)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 45500835135255) (.empty)) (.empty))))))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 112948861978215)
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 70406742711882)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  83671488724169) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 261710081318987)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 46802950126223) (.empty)) (.empty)))))))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 83718306207712)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 48875672945892) (.empty)) (.empty))))))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  42349821437373) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 151457648577751)) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 48793309594262) (.empty)) (.empty)))))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 71148543848077) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 332477904380258)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  27023993621046) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 450795174692356) (.empty)) (.empty))) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 40133154498189) (.empty))
  (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 239705308237857)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  43848189859217) (.empty)) (.empty)))))))))))))

/-- Certificate definition `subTree42Val`. -/
def subTree42Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.leaf 226674033907125) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  322916377483796)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 30305011945111) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 163506219682704) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  159012193521262)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 22891316522839) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  88631352226358) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.leaf 119577067284845) (.empty)) (.empty))) (.empty)) (.empty))))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 106290791028157)) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 136417138317812)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 103751843123007) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 393278185138528) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 55063216011766)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.leaf 45364438001068) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 264455032576264)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 31070022466365) (.empty)) (.empty))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 72282523029481) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 181417721280780) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 325016321688831) (.empty))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 35158525941851) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 37251433736051)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.leaf 41029607405494) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 126926084422925) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 134553676457331)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 28246254307831) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 621698180827281))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 48648523783012) (.empty)) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 50682735142114)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 69400405413505) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  50702741275186) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 64591605267306)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 152429680038900) (.empty)) (.empty))) (.empty))
  (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 50819518936195) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 71173615585252) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 139251227142974)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 65176474097850) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 82628091013158))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 115934187473716) (.empty)) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 92570227170855)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 410950544261529)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  21516484361117) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 87194455580363)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 63284885046433) (.empty)) (.empty))) (.empty))
  (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 249915665880509) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 45797385687812)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 34772438941251) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 1274475469109777) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  383969467159663)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 17423135876622) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  34871436329490) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.leaf 59396452452638) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 224498961471765) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 382426720256355)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 49564132343360) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.leaf 119097845542019) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 96756829237759)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 58172268348930) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 145830210674743))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 34869339481281) (.empty)) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 119629641490797)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 148794863482570)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  53482900770668) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 39938035659056)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 36246709251273) (.empty)) (.empty))) (.empty))
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 162976363976223) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  52656617152578)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 69229960009014) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 470279387702303)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 27784880652225) (.empty)) (.empty))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 83068051008885) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 66275712071821) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 44708795275440)
  (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 49096972314698)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 45635852624472) (.empty)) (.empty))) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 44234124190434) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 48512316757540) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  877885432154430)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 286177919265874) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 250729733193784)) (.empty))
  (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 174410686219482) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 101609407274155))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 26398061537754) (.empty)) (.empty)))))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  40851065669235)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 23056589175676) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 1816896407126271) (.empty)) (.empty))) (.empty))
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 185952072161531) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 96805531489356)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.leaf 111897447086066) (.empty)) (.empty))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 210531463725561)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 517067054276007)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  13265758468703) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 54948861128585) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 39221125804206) (.empty))
  (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 139436603376597)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.leaf 37465665555844) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 53465923578060) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  147510592521604)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 24652447306614) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 340369900868800)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 19415960695478) (.empty)) (.empty))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 138262249913632) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 247640624160069)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 44446039878384)
  (.empty)) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 19889124241693) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 60384882599738)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.leaf 19221157917019) (.empty))
  (.empty))) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 73705906522467) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 124490411604861)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 50933858617799) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 3717962033030230))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 16453544042276) (.empty)) (.empty))))))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  39273923463118) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 30250028530182) (.empty))
  (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 74292029238108)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 35930771355442) (.empty)) (.empty))) (.empty)) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  24968298652805) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.leaf 41507328295226) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  613329069681139)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 58716773044507) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 82296579430676)) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 58824432483784) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 111505197241050)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 14244554093877) (.empty)) (.empty)))))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 54423480248823))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.leaf
  39271461996348) (.empty)) (.empty))) (.empty)) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  82641000655336) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 76979865270522)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.leaf 18711479439604) (.empty))
  (.empty))) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 171713291421552)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  29703700064364) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 29752358711483) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 34001053863202) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 45515304231034) (.empty)) (.empty)))))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 239026947504472))
  (.empty)) (.empty)) (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 28959999113968) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 125756851163072)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.leaf 39204117776293) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 71381301749542))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 27245992198176) (.empty)) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 53207057198788)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 215442896140164)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  38930832897661) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 108894812482228)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.leaf 21542347629828) (.empty)) (.empty))) (.empty))
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 198192434224548) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  54208413814160) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 83923070671583)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.leaf 25809639950109) (.empty)) (.empty))) (.empty)) (.empty)))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  153611387219040)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 14620914075578) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  37926483417852) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.leaf 50480290822460) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 18968006805666) (.empty)) (.empty)))))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 83561704770676)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.leaf 25635350065939) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 28905899279211) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 75865789048370) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 120300149045220)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 124747654737233))
  (.empty)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 129524822197606) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 86806913680655))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 84541240421714) (.empty)) (.empty)))))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  76212260152707)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.leaf 17478070906193) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 301724632462830) (.empty)) (.empty))) (.empty))
  (.empty))) (.empty))))))))

/-- Certificate definition `subTree43Val`. -/
def subTree43Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 61754117928688)) (.empty)) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 213451326810766)
  (.empty)) (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 16807093271620) (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 268132650816823) (.empty))
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 13740127728068) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 154339652834804)) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 21266097780838) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 17712004975774) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 182222617058625)) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 17245298189177) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  13985295583274) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 29344708189779)) (.empty)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  57554668537128) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 28516796118987) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  323821220359590)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 55368756772975))
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 35000047247407) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 46482601348668) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 46608121561768)) (.empty)) (.empty)) (.empty))) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 344957824554287)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 58500495440330) (.empty)) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 48890014489509) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 17768450285581) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 24044260719676)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  78402428378633)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 46576107199183) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  66491175197277) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 121891966509130)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 28443480516226) (.empty))
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 22039512528231) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 44678549024981)) (.empty)) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 79616969503562) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 39134783778812) (.empty))
  (.empty)))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 27359606489726) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 23119834584869)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  49370548172346)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  47786818222210) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 54039774097323)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 29610672150859) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 15075365581573)
  (.empty)) (.empty)))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 39204328572040) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 31912078067228)) (.empty)) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 76060664206076)) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 15249638241666)
  (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 57297711175161) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  36436070104530) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 20437708025500) (.empty)) (.empty)))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 85675593361784)) (.empty)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 38351074380568) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 14793429378214) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 129338833567177)) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 50785835234152) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 18445790928530)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  106214395443655)) (.empty)) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 28012873991793)
  (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 22646765327103) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 24807085950785) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 59718404820876)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 21247104617526) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 65133957757504)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 112220423827033)
  (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 31201864866404) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 124687630918526)) (.empty))
  (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 39649540571300)) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  25817742478272) (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 38755593465614) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 91838889540419) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 104010461177838)) (.empty)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 23188399649955) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 177784639211923)) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 30490219996005) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 18216773397709)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  577449031636839)) (.empty)) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 17830303297223)
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 32184725847873) (.empty)) (.empty)))))) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 22780994239720) (.empty)) (.empty))) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 41170312184696) (.empty)) (.empty)))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 32171137561463)) (.empty)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 12501206676287) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 41811250796275)) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 25137804364580) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 30621355439750) (.empty)) (.empty)))))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 45978510006696)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  36449302304523)) (.empty)) (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  57778853841927)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 18952274229335) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  51830228937068) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 38716932560849) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  47342923808064)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 69106641384213) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  18649968080184) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 92782318095636)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 29315450506523) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 10884492159341) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 63994482568208)) (.empty)) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 81575741550544) (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 41565865470969)
  (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 15441008771100) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 186067806904360)) (.empty))
  (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 10731774641248) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 37101928781488)) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 26508656703512) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  17310106975504) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 83852444052068)) (.empty)) (.empty)) (.empty))) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  80866313574804)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 41884049461523) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  20588162286589) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 71569048335060) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  49865257375185)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 145272120373832) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  45486954338237) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 62354750663386)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 14653209063798) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 11907371253920) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 112210523619114)) (.empty)) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 35405520478874) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 26920328347114) (.empty)) (.empty)))))) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 85085188848747)
  (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 13608574843287) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 90488483635968)) (.empty))
  (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 27103813824094) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 33685795711218)) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 24532950298450) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 130802325121785) (.empty)) (.empty)))))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  27024871820270) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 41329170819510)) (.empty)) (.empty)) (.empty))) (.empty)))))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 244301467963637)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 32963884299460) (.empty)) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 33760692801461) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 154775732283242) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 20026144499517)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  39600170277781)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 32294494378024) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  29260732156636) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 57314950228356)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 16763406116505) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 68710692050013) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 73229607848466)) (.empty)) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 54542646371578) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 122213845603229) (.empty)) (.empty))))))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  14757565868696) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 11907212331804) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  49778477014176)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  34267781092491) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 193688574316922)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 88261380969114) (.empty))
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 16549248886246) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 66526464061772)) (.empty)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 13021292508142) (.empty)) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 21491866104547) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 21629199360000)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  71785608967700)) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  67832551113192) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 104847243036866)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 18950919086848) (.empty))
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 33401120967926) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 123851315814825)) (.empty)) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 22474786295712) (.empty)) (.empty))) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 57877638069077) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  28979298781778)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 13452949836618) (.empty)) (.empty))) (.empty)))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 23801789022873) (.empty)) (.empty)))))) (.node (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 37670867020187)) (.empty)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 15525314984973) (.empty)) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 72835896828398)) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 47535454331745) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 41423058900486)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  110155551204735)) (.empty)) (.empty)) (.empty))) (.empty)))))))))

/-- Certificate definition `subTree44Val`. -/
def subTree44Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 279037123187162) (.empty)) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 21841197653591) (.empty)) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 657385716870169)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 191796452526145)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 26070670594816) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.leaf 74074816294855) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 70594795144156)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 54665146128496) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.leaf 174742395064380)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.leaf
  651765274067215) (.empty)) (.empty)))))) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 755366405444167) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 178873197269801) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 93604667357265)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 36002985095989)
  (.empty)) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 446598112035240)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 93827666399528) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  94177538252018) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.node (.node (.leaf 118557794501675) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  177755214775452)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 129767919306322) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 43469898364402) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 115653574202873)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.leaf 78941466937742) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 80757089805321) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 137199716616944)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 1893074072427497) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 31449850923599) (.empty)) (.empty)))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  184205098501208)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 42467141241850) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 35800042256437) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 82865151191151)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 31970952209182) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 77495861718099)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.leaf 93209015652516) (.empty)) (.empty)))))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 43989519551566)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 195409113927863))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.leaf 774448700212239)) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  109266730852412) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 286152175214684))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  1321174506200039) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 37862798309058) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 144548728431810)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.leaf 30353270964043) (.empty)) (.empty)))))) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 60929303917210) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 91690118157661) (.empty)) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 61262182122676) (.empty)) (.empty)))))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 409826131656377)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 33448271381577)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 95044078939086)) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 48581179982754)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 88814388955556)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.leaf 98916810533996) (.empty)) (.empty)))))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 38465471350824) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 102863000010619)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 102112728977605)
  (.empty)) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 121623685069618)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 70071729540724) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  73082055884520) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 206813962965601))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  57998189830699) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 41043227305550) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 722705955172646)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.leaf 39191549330672) (.empty)) (.empty)))))) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.node (.leaf 118581763856201) (.empty)) (.empty))) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 81378719010661) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 79810132184303)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  34166644755127) (.empty)) (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.leaf 164011131334313)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.leaf 81092447138553) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 46123913690507) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  243301482053574)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 27824685526170) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 123883473200681) (.empty))
  (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 90180070781818)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.leaf 59018457620346) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 50819739010650) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.leaf 66071793185970) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 53073183309002)) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  94996138777896)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 116736111356430) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 1673128498399613)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 64406051978393) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  73489838891885) (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 47473549661026) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 205018966357414) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 35417987933409) (.empty)) (.empty)))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  493664093524605)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 62096209606634) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 21784890108405) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.leaf 204687720847030) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 270342494197323)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.leaf 41903248684582) (.empty))) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 267737539286811)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.leaf 110290623537300) (.empty)) (.empty)))))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 79318906042792)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 48265360713993))
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 26669539768652) (.empty)) (.empty)))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  235553368292724)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 268298821916346) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 38986650947474) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 366422520204372)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 86070914242158)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 99602516097568) (.empty)))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 24152081375943) (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  413962681102562)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.leaf 74618282318791)
  (.empty)) (.empty)))))) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.leaf 82405706033964) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  244255762030578) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 16890008714373) (.empty))
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 279363700484674)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 153915577834372) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  26384673508228) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 161060859344123))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  32494773513306) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 159339717031260))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.leaf 34378458675807) (.empty)) (.empty))))))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.leaf 132296982889311) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 90378500013017)) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  164223198505450)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 79838667213582) (.empty)) (.empty))) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 257412578583348)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.leaf 226236845935955) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  23636549179953) (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 55967247767693) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 327949827642604) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 19698207147784) (.empty)) (.empty)))))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  556615430365722)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 39513069636161) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  51912102238687)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 96824263781229) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  133824012142724)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.leaf 68288851295022)
  (.empty)) (.empty)))))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.leaf 44773097752391) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 58595890768249)) (.empty)) (.empty)) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.empty) (.leaf 272164987734340)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 40557801043569) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.leaf 154157704221783)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.leaf 174430847693307) (.empty))) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 20274372161664) (.empty)) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 233333723148141))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.leaf 22270061244274) (.empty)) (.empty))))))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf
  224462941600896) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf
  138066857480430) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  57723542694085)) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 20056520579674) (.empty))
  (.empty)))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.empty) (.leaf 361789322630936)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.leaf 57574380135574) (.empty))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  87711967319818) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 89880416194362))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  57123942455378) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 32196312215989) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.empty) (.leaf 150011591792039)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.leaf 32881133362515) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.leaf 250755854599634) (.empty))) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 391278028696729)
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.leaf 57322663191592) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 44585872076859)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.leaf 151740039903410)
  (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf 111894349973978)) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 128664622126946) (.empty)) (.empty))) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.empty) (.leaf
  3824080164078108)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.leaf 140886590577766) (.empty))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 42376611242135) (.empty)) (.empty)))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 18303489537438) (.empty)) (.empty)))))) (.empty)) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.leaf 87205544338690) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)))))))))

end Papers.arxiv_2110_07264
