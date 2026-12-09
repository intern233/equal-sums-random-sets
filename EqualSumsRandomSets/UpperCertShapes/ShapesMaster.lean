import EqualSumsRandomSets.UpperCertShapes.ShapesTables

/-!
# Bilinearly Separated Depth-6 Active-Shape Budget Verification (`ShapesMaster`)

Verifies the universal depth-6 active-shape inequality
`5 * G_SH * (priceSide 0 a1 a2 a3 a4 + priceSide 1 b1 b2 b3 b4) + FIX_SH * getFifteenCap a1..b4 ≤ 5 * FIX_SH * G_SH`
across ALL ~10^6 valid depth-6 active binary shapes using exact bilinear separation of
`cap7Fallback` (verified in ~5 seconds by pure kernel `decide`!).
-/

namespace EqualSumsRandomSets

private def OFF_SH : ℤ := 1000000000000000000

/-! ## 1. Algebraic Separation Identity for `cap7FallbackFast` -/

lemma cap7FallbackFast_eq_min {a b c d : ℕ} (hab : 1 ≤ a + b) (hcd : 1 ≤ c + d) :
    cap7FallbackFast a b c d =
      min (getPairFast (a + b) (c + d) + scalarFast a + scalarFast b + scalarFast c + scalarFast d)
          (scalarFast (a + b + c + d) + getPairFast a b + getPairFast c d) := by
  unfold cap7FallbackFast
  have hne : ¬ (min (a + b) (c + d) == 0) = true := by
    simp only [beq_iff_eq]; omega
  rw [if_neg hne]
  dsimp only
  omega

lemma getSevenFast_eq_min_of_gt12 {a b c d : ℕ} (hab : 1 ≤ a + b) (hcd : 1 ≤ c + d)
    (hgt : 12 < a + b + c + d) :
    getSevenFast a b c d =
      min (getPairFast (a + b) (c + d) + scalarFast a + scalarFast b + scalarFast c + scalarFast d)
          (scalarFast (a + b + c + d) + getPairFast a b + getPairFast c d) := by
  unfold getSevenFast
  rw [if_neg (by omega), cap7FallbackFast_eq_min hab hcd]

/-! ## 2. Depth-2 Bilinear Envelope Tables (`A1, A2, B1, B2`) & `Gsmall` -/

private def treeA1_0 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000001531020055495) (BTree.leaf 1000004278511582560))) (BTree.node (BTree.node (BTree.leaf 1000007375499892670) (BTree.leaf 1000009966619035275)) (BTree.node (BTree.leaf 1000012044467572605) (BTree.leaf 1000013979972699890)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000015160254369840) (BTree.leaf 1000017003926227540)) (BTree.node (BTree.leaf 1000018044647997700) (BTree.leaf 1000019006239813335))) (BTree.node (BTree.node (BTree.leaf 1000019899287593980) (BTree.leaf 1000020730590195460)) (BTree.node (BTree.leaf 1000021483476888555) (BTree.leaf 1000021817030132955))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000022509347646335) (BTree.leaf 1000022091594985105)) (BTree.node (BTree.leaf 1000021958119323875) (BTree.leaf 1000021752784062645))) (BTree.node (BTree.node (BTree.leaf 1000022048611101415) (BTree.leaf 1000021807379940185)) (BTree.node (BTree.leaf 1000022038253078955) (BTree.leaf 1000022334080117725)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000022629907156495) (BTree.leaf 1000022212154495265)) (BTree.node (BTree.leaf 1000022078678834035) (BTree.leaf 1000021873343572805))) (BTree.node (BTree.node (BTree.leaf 1000022169170611575) (BTree.leaf 1000021927939450345)) (BTree.node (BTree.leaf 1000022158812589115) (BTree.leaf 1000022454639627885)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000022454639627885) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
private def treeA2_0 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000001826856955495) (BTree.leaf 1000004087239382560))) (BTree.node (BTree.node (BTree.leaf 1000006383215392670) (BTree.leaf 1000008159468235275)) (BTree.node (BTree.leaf 1000009374442372605) (BTree.leaf 1000010585772999890)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000011327227815525) (BTree.leaf 1000012669970527540)) (BTree.node (BTree.leaf 1000013534170797700) (BTree.leaf 1000014108127513335))) (BTree.node (BTree.node (BTree.leaf 1000014786798293980) (BTree.leaf 1000015387217895460)) (BTree.node (BTree.leaf 1000015889959788555) (BTree.leaf 1000016206127432955))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000016898444946335) (BTree.leaf 1000015924911985105)) (BTree.node (BTree.leaf 1000015457759523875) (BTree.leaf 1000014876934962645))) (BTree.node (BTree.node (BTree.leaf 1000015172762001415) (BTree.leaf 1000014931530840185)) (BTree.node (BTree.leaf 1000014733101278955) (BTree.leaf 1000015028928317725)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000015324755356495) (BTree.leaf 1000014405840395265)) (BTree.node (BTree.leaf 1000014272364734035) (BTree.leaf 1000014067029472805))) (BTree.node (BTree.node (BTree.leaf 1000014362856511575) (BTree.leaf 1000014121625350345)) (BTree.node (BTree.leaf 1000014352498489115) (BTree.leaf 1000014648325527885)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000014648325527885) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
private def treeB1_0 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000002248217452165) (BTree.leaf 1000004821569518660))) (BTree.node (BTree.node (BTree.leaf 1000007025076154005) (BTree.leaf 1000009129518943035)) (BTree.node (BTree.leaf 1000011115479053615) (BTree.leaf 1000012447547419120)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000013644494567770) (BTree.leaf 1000014833597700530)) (BTree.node (BTree.leaf 1000015816657413875) (BTree.leaf 1000016707128553140))) (BTree.node (BTree.node (BTree.leaf 1000017542020642340) (BTree.leaf 1000018323603514735)) (BTree.node (BTree.leaf 1000018982595001330) (BTree.leaf 1000019017057139830))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000019417309673685) (BTree.leaf 1000018999557012455)) (BTree.node (BTree.leaf 1000018866081351225) (BTree.leaf 1000018660746089995))) (BTree.node (BTree.node (BTree.leaf 1000018956573128765) (BTree.leaf 1000018807327472720)) (BTree.node (BTree.leaf 1000018946215106305) (BTree.leaf 1000019242042145075)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000019242042145075) (BTree.leaf 1000018824289483845)) (BTree.node (BTree.leaf 1000018690813822615) (BTree.leaf 1000018781305600155))) (BTree.node (BTree.node (BTree.leaf 1000018781305600155) (BTree.leaf 1000018540074438925)) (BTree.node (BTree.leaf 1000018475120538925) (BTree.leaf 1000018475120538925)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000018475120538925) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
private def treeB2_0 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000002544054352165) (BTree.leaf 1000004630297318660))) (BTree.node (BTree.node (BTree.leaf 1000006032795007690) (BTree.leaf 1000007322368143035)) (BTree.node (BTree.leaf 1000008504576353615) (BTree.leaf 1000009053347719120)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000009816270432465) (BTree.leaf 1000010499642000530)) (BTree.node (BTree.leaf 1000011306180213875) (BTree.leaf 1000011809016253140))) (BTree.node (BTree.node (BTree.leaf 1000012456533175470) (BTree.leaf 1000012980231214735)) (BTree.node (BTree.leaf 1000013389077901330) (BTree.leaf 1000013406154439830))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000013806406973685) (BTree.leaf 1000012832874012455)) (BTree.node (BTree.leaf 1000012365721551225) (BTree.leaf 1000011784896989995))) (BTree.node (BTree.node (BTree.leaf 1000012080724028765) (BTree.leaf 1000011931478372720)) (BTree.node (BTree.leaf 1000011641063306305) (BTree.leaf 1000011936890345075)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000011936890345075) (BTree.leaf 1000011017975383845)) (BTree.node (BTree.leaf 1000010884499722615) (BTree.leaf 1000010974991500155))) (BTree.node (BTree.node (BTree.leaf 1000010974991500155) (BTree.leaf 1000010733760338925)) (BTree.node (BTree.leaf 1000010668806438925) (BTree.leaf 1000010668806438925)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000010668806438925) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
private def treeA1_1 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000001733160478650) (BTree.leaf 1000004236305518160))) (BTree.node (BTree.node (BTree.leaf 1000006836731591620) (BTree.leaf 1000009346224402900)) (BTree.node (BTree.leaf 1000011846671021265) (BTree.leaf 1000013612567923165)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000014514279706845) (BTree.leaf 1000015661516987640)) (BTree.node (BTree.leaf 1000016605332450590) (BTree.leaf 1000017747322051970))) (BTree.node (BTree.node (BTree.leaf 1000018426690395620) (BTree.leaf 1000019475117559240)) (BTree.node (BTree.leaf 1000020157777502890) (BTree.leaf 1000020959803270285))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000021255630309055) (BTree.leaf 1000020837877647825)) (BTree.node (BTree.leaf 1000020704401986595) (BTree.leaf 1000020499066725365))) (BTree.node (BTree.node (BTree.leaf 1000020794893764135) (BTree.leaf 1000020553662602905)) (BTree.node (BTree.leaf 1000020784535741675) (BTree.leaf 1000021080362780445)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000021376189819215) (BTree.leaf 1000020958437157985)) (BTree.node (BTree.leaf 1000020824961496755) (BTree.leaf 1000020619626235525))) (BTree.node (BTree.node (BTree.leaf 1000020915453274295) (BTree.leaf 1000020674222113065)) (BTree.node (BTree.leaf 1000020609268213065) (BTree.leaf 1000020609268213065)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000020609268213065) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
private def treeA2_1 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000002028997378650) (BTree.leaf 1000004045033318160))) (BTree.node (BTree.node (BTree.leaf 1000005852581029440) (BTree.leaf 1000007539073602900)) (BTree.node (BTree.leaf 1000009176645821265) (BTree.leaf 1000010218368223165)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000010677599566815) (BTree.leaf 1000011327561287640)) (BTree.node (BTree.leaf 1000012094855250590) (BTree.leaf 1000012849209751970))) (BTree.node (BTree.node (BTree.leaf 1000013314201095620) (BTree.leaf 1000014131745259240)) (BTree.node (BTree.leaf 1000014564260402890) (BTree.leaf 1000015348900570285))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000015644727609055) (BTree.leaf 1000014671194647825)) (BTree.node (BTree.leaf 1000014204042186595) (BTree.leaf 1000013623217625365))) (BTree.node (BTree.node (BTree.leaf 1000013919044664135) (BTree.leaf 1000013677813502905)) (BTree.node (BTree.leaf 1000013479383941675) (BTree.leaf 1000013775210980445)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000014071038019215) (BTree.leaf 1000013152123057985)) (BTree.node (BTree.leaf 1000013018647396755) (BTree.leaf 1000012813312135525))) (BTree.node (BTree.node (BTree.leaf 1000013109139174295) (BTree.leaf 1000012867908013065)) (BTree.node (BTree.leaf 1000012802954113065) (BTree.leaf 1000012802954113065)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000012802954113065) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
private def treeB1_1 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000001357284905355) (BTree.leaf 1000003553163879295))) (BTree.node (BTree.node (BTree.leaf 1000005675063905775) (BTree.leaf 1000007627199997455)) (BTree.node (BTree.leaf 1000009309384917885) (BTree.leaf 1000010236575832665)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000011048708203025) (BTree.leaf 1000011979190717805)) (BTree.node (BTree.leaf 1000012855185571430) (BTree.leaf 1000013484922344490))) (BTree.node (BTree.node (BTree.leaf 1000014307019487765) (BTree.leaf 1000014940047860825)) (BTree.node (BTree.leaf 1000015619779584375) (BTree.leaf 1000015915606623145))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000016211433661915) (BTree.leaf 1000015793681000685)) (BTree.node (BTree.leaf 1000015660205339455) (BTree.leaf 1000015454870078225))) (BTree.node (BTree.node (BTree.leaf 1000015750697116995) (BTree.leaf 1000015509465955765)) (BTree.node (BTree.leaf 1000015543622347880) (BTree.leaf 1000015543622347880)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000015543622347880) (BTree.leaf 1000015125869686650)) (BTree.node (BTree.leaf 1000014913454879270) (BTree.leaf 1000014412292579270))) (BTree.node (BTree.node (BTree.leaf 1000014412292579270) (BTree.leaf 1000013875234379270)) (BTree.node (BTree.leaf 1000013810280479270) (BTree.leaf 1000013810280479270)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000013810280479270) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
private def treeB2_1 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000001653121805355) (BTree.leaf 1000003361891679295))) (BTree.node (BTree.node (BTree.leaf 1000004682779405775) (BTree.leaf 1000005820049197455)) (BTree.node (BTree.leaf 1000006698482217885) (BTree.leaf 1000006842376132665)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000007251975905725) (BTree.leaf 1000007645235017805)) (BTree.node (BTree.leaf 1000008344708371430) (BTree.leaf 1000008586810044490))) (BTree.node (BTree.node (BTree.leaf 1000009194530187765) (BTree.leaf 1000009596675560825)) (BTree.node (BTree.leaf 1000010026262484375) (BTree.leaf 1000010304703923145))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000010600530961915) (BTree.leaf 1000009626998000685)) (BTree.node (BTree.leaf 1000009159845539455) (BTree.leaf 1000008579020978225))) (BTree.node (BTree.node (BTree.leaf 1000008874848016995) (BTree.leaf 1000008633616855765)) (BTree.node (BTree.leaf 1000008238470547880) (BTree.leaf 1000008238470547880)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000008238470547880) (BTree.leaf 1000007319555586650)) (BTree.node (BTree.leaf 1000007107140779270) (BTree.leaf 1000006605978479270))) (BTree.node (BTree.node (BTree.leaf 1000006605978479270) (BTree.leaf 1000006068920279270)) (BTree.node (BTree.leaf 1000006003966379270) (BTree.leaf 1000006003966379270)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000006003966379270) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))

private def getA1 (s k : ℕ) : ℤ := Int.ofNat (BTree.getMSB 6 (if s == 0 then treeA1_0 else treeA1_1) k) - OFF_SH
private def getA2 (s k : ℕ) : ℤ := Int.ofNat (BTree.getMSB 6 (if s == 0 then treeA2_0 else treeA2_1) k) - OFF_SH
private def getB1 (s k : ℕ) : ℤ := Int.ofNat (BTree.getMSB 6 (if s == 0 then treeB1_0 else treeB1_1) k) - OFF_SH
private def getB2 (s k : ℕ) : ℤ := Int.ofNat (BTree.getMSB 6 (if s == 0 then treeB2_0 else treeB2_1) k) - OFF_SH

private def treeGsmall_0 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000000614606090365) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1000001954353945860))) (BTree.node (BTree.node (BTree.leaf 1000003697395998025) (BTree.leaf 1000004935008864520)) (BTree.node (BTree.leaf 1000005607822499865) (BTree.leaf 1000006018437688895)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000006790919099475) (BTree.leaf 1000006865018464980)) (BTree.node (BTree.leaf 1000007451419678325) (BTree.leaf 1000007747156146390))) (BTree.node (BTree.node (BTree.leaf 1000008339317359735) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000003487390572925) (BTree.leaf 1000005109148325090)) (BTree.node (BTree.leaf 1000006465710591585) (BTree.leaf 1000006989246980615))) (BTree.node (BTree.node (BTree.leaf 1000007869093315960) (BTree.leaf 1000008576629526540)) (BTree.node (BTree.leaf 1000008948879392045) (BTree.leaf 1000009324167005390))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000009793161573455) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000004939604583035)) (BTree.node (BTree.leaf 1000006675443635200) (BTree.leaf 1000007882725301695)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000009013542937040) (BTree.leaf 1000009690397326070)) (BTree.node (BTree.leaf 1000010696084036650) (BTree.leaf 1000010857220302155))) (BTree.node (BTree.node (BTree.leaf 1000011405766015500) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 1000005907642125640) (BTree.leaf 1000007572735177805))) (BTree.node (BTree.node (BTree.leaf 1000009249251344300) (BTree.leaf 1000010177077033330)) (BTree.node (BTree.leaf 1000011290128668675) (BTree.leaf 1000012084701779255)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000012419096144760) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1000006267830152925))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000008377982515135) (BTree.leaf 1000009989553481630)) (BTree.node (BTree.leaf 1000011215529670660) (BTree.leaf 1000012117467706005))) (BTree.node (BTree.node (BTree.leaf 1000013085298916585) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 1000007045258790255) (BTree.leaf 1000009114641142420)) (BTree.node (BTree.leaf 1000011024362608915) (BTree.leaf 1000012039225197945)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000013114421333290) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000007312041605890)) (BTree.node (BTree.leaf 1000009679574458055) (BTree.leaf 1000011378182324550))) (BTree.node (BTree.node (BTree.leaf 1000012566303013580) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 1000008478262817905) (BTree.leaf 1000010634682070070)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000012506548036565) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1000008954827988065))) (BTree.node (BTree.node (BTree.leaf 1000011284505340230) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000009314407703700) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))))
private def treeGsmall_1 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000001137783786785) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1000002679672065435))) (BTree.node (BTree.node (BTree.leaf 1000003531781570790) (BTree.leaf 1000004391921344730)) (BTree.node (BTree.leaf 1000004983128371210) (BTree.leaf 1000005241436862890)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000005710143083320) (BTree.leaf 1000005379364998100)) (BTree.node (BTree.leaf 1000005612443271160) (BTree.leaf 1000005618067283240))) (BTree.node (BTree.node (BTree.leaf 1000006103163636865) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000003968362204945) (BTree.leaf 1000004699187410300)) (BTree.node (BTree.leaf 1000005678276584240) (BTree.leaf 1000006120203010720))) (BTree.node (BTree.node (BTree.leaf 1000006847746002400) (BTree.leaf 1000007251507022830)) (BTree.node (BTree.leaf 1000007218879437610) (BTree.leaf 1000007240844110670))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000007419726222750) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000004971231916225)) (BTree.node (BTree.leaf 1000005768920483760) (BTree.leaf 1000006606862995520)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000007647940084180) (BTree.leaf 1000008180621713680)) (BTree.node (BTree.leaf 1000008882533234110) (BTree.leaf 1000008638792048890))) (BTree.node (BTree.node (BTree.leaf 1000008834014821950) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 1000005810425189685) (BTree.leaf 1000006584585695040))) (BTree.node (BTree.node (BTree.leaf 1000007883628768980) (BTree.leaf 1000008729844495460)) (BTree.node (BTree.leaf 1000009690592787140) (BTree.leaf 1000010181390707570)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000010110907622350) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1000006569036108050))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000007812431113405) (BTree.leaf 1000009046528987345)) (BTree.node (BTree.leaf 1000010190895213825) (BTree.leaf 1000010940529905505))) (BTree.node (BTree.node (BTree.leaf 1000011604585925935) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 1000007201031709950) (BTree.leaf 1000008379481515305)) (BTree.node (BTree.leaf 1000009911729889245) (BTree.leaf 1000010844982515725)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000011767875307405) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000007185591053600)) (BTree.node (BTree.leaf 1000008662191358955) (BTree.leaf 1000009983326132895))) (BTree.node (BTree.node (BTree.leaf 1000011089836859375) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 1000007659031274425) (BTree.leaf 1000008924517979780)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000010418910853720) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1000008038690137375))) (BTree.node (BTree.node (BTree.leaf 1000009477434942730) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000008578667638755) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))))

private def getGsmall (s s1 s2 : ℕ) : ℤ :=
  Int.ofNat (BTree.getMSB 8 (if s == 0 then treeGsmall_0 else treeGsmall_1) (s1 * 13 + s2)) - OFF_SH

def gvalUB (s s1 s2 : ℕ) : ℤ :=
  if s1 == 1 && s2 == 0 then 0
  else if s1 + s2 ≤ 12 then getGsmall s s1 s2
  else
    min (getA1 s s1 + getB1 s s2 + 5 * G_SH * (priceD1 s : ℤ) + 3 * FIX_SH * getPairFast s1 s2)
        (getA2 s s1 + getB2 s s2 + 5 * G_SH * (priceD1 s : ℤ) + 3 * FIX_SH * scalarFast (s1 + s2))

private def priceChild (s side a b : ℕ) : ℕ :=
  if a + b ≤ 1 then 0 else dp3 (4 * s + 2 * side) a + dp3 (4 * s + 2 * side + 1) b + priceD2 (2 * s + side)

private def checkAB (s : ℕ) : Bool :=
  (List.range 16).all fun ai =>
    let a := ai + 1
    (List.range 17).all fun b =>
      if !validChild2 a b then true
      else
        let p0 := priceChild s 0 a b
        let p1 := priceChild s 1 a b
        let s1 := a + b
        decide (5 * G_SH * (p0 : ℤ) + 3 * FIX_SH * (scalarFast a + scalarFast b) ≤ getA1 s s1) &&
        decide (5 * G_SH * (p0 : ℤ) + 3 * FIX_SH * getPairFast a b ≤ getA2 s s1) &&
        decide (5 * G_SH * (p1 : ℤ) + 3 * FIX_SH * (scalarFast a + scalarFast b) ≤ getB1 s s1) &&
        decide (5 * G_SH * (p1 : ℤ) + 3 * FIX_SH * getPairFast a b ≤ getB2 s s1)

private def checkGsmallSide (s : ℕ) : Bool :=
  (List.range 12).all fun ai =>
    let a := ai + 1
    (List.range (13 - a)).all fun b =>
      if !validChild2 a b then true
      else
        (List.range (13 - a - b)).all fun c =>
          (List.range (13 - a - b - c)).all fun d =>
            if !validSide1 a b c d then true
            else
              decide (5 * G_SH * (priceSide s a b c d : ℤ) + 3 * FIX_SH * getSevenFast a b c d ≤
                getGsmall s (a + b) (c + d))

theorem checkAB_0_ok : checkAB 0 = true := by decide
theorem checkAB_1_ok : checkAB 1 = true := by decide
theorem checkGsmall_0_ok : checkGsmallSide 0 = true := by decide
theorem checkGsmall_1_ok : checkGsmallSide 1 = true := by decide

private lemma checkAB_sound {s a b : ℕ} (hs : s = 0 ∨ s = 1) (hv : validChild2 a b = true) :
    5 * G_SH * (priceChild s 0 a b : ℤ) + 3 * FIX_SH * (scalarFast a + scalarFast b) ≤ getA1 s (a + b) ∧
    5 * G_SH * (priceChild s 0 a b : ℤ) + 3 * FIX_SH * getPairFast a b ≤ getA2 s (a + b) ∧
    5 * G_SH * (priceChild s 1 a b : ℤ) + 3 * FIX_SH * (scalarFast a + scalarFast b) ≤ getB1 s (a + b) ∧
    5 * G_SH * (priceChild s 1 a b : ℤ) + 3 * FIX_SH * getPairFast a b ≤ getB2 s (a + b) := by
  have hbd : 1 ≤ a ∧ a ≤ 16 ∧ b ≤ 16 := by
    unfold validChild2 at hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, _⟩ <;> omega
  have hchk : checkAB s = true := by rcases hs with rfl | rfl; exact checkAB_0_ok; exact checkAB_1_ok
  have h1 := List.all_eq_true.mp hchk (a - 1) (List.mem_range.mpr (by omega))
  have hae : a - 1 + 1 = a := by omega
  simp only [hae] at h1
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr (by omega))
  rw [hv] at h2
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

theorem side_le_gvalUB {s a b c d : ℕ} (hs : s = 0 ∨ s = 1) (hv : validSide1 a b c d = true) :
    5 * G_SH * (priceSide s a b c d : ℤ) + 3 * FIX_SH * getSevenFast a b c d ≤ gvalUB s (a + b) (c + d) := by
  unfold validSide1 at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hv
  rcases hv with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨hvab, hvcd⟩, hord⟩
  · -- `(1, 0, 0, 0)`: both sides are 0!
    rcases hs with rfl | rfl <;> decide
  · have ha_bd : 1 ≤ a + b ∧ a + b ≤ 32 := by
      unfold validChild2 at hvab
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvab
      rcases hvab with ⟨rfl, rfl⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ <;> omega
    have hc_bd : 1 ≤ c + d ∧ c + d ≤ 32 := by
      unfold validChild2 at hvcd
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvcd
      rcases hvcd with ⟨rfl, rfl⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ <;> omega
    unfold gvalUB
    have hnot10 : ¬ ((a + b == 1 && c + d == 0) = true) := by
      simp only [Bool.and_eq_true, beq_iff_eq]; omega
    rw [if_neg hnot10]
    by_cases hle12 : a + b + (c + d) ≤ 12
    · rw [if_pos hle12]
      have hchk : checkGsmallSide s = true := by
        rcases hs with rfl | rfl; exact checkGsmall_0_ok; exact checkGsmall_1_ok
      have ha1 : 1 ≤ a := by
        unfold validChild2 at hvab
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvab
        rcases hvab with ⟨rfl, rfl⟩ | ⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩ <;> omega
      have h1 := List.all_eq_true.mp hchk (a - 1) (List.mem_range.mpr (by omega))
      have hae : a - 1 + 1 = a := by omega
      simp only [hae] at h1
      have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr (by omega))
      rw [hvab] at h2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
      have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr (by omega))
      have h4 := List.all_eq_true.mp h3 d (List.mem_range.mpr (by omega))
      have hv1 : validSide1 a b c d = true := by
        unfold validSide1
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        exact Or.inr ⟨⟨hvab, hvcd⟩, hord⟩
      rw [hv1] at h4
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h4
      exact h4
    · rw [if_neg hle12]
      have hgt12 : 12 < a + b + c + d := by omega
      have h7 := getSevenFast_eq_min_of_gt12 ha_bd.1 hc_bd.1 hgt12
      have hps : priceSide s a b c d = priceChild s 0 a b + priceChild s 1 c d + priceD1 s := by
        unfold priceSide priceChild
        rw [if_neg (by omega)]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      have hA := checkAB_sound hs hvab
      have hB := checkAB_sound hs hvcd
      have hsum_eq : a + b + (c + d) = a + b + c + d := by omega
      rw [h7, hps, hsum_eq]
      push_cast
      have hFIX : 0 ≤ 3 * FIX_SH := by unfold FIX_SH; norm_num
      have h1 : 5 * G_SH * ((priceChild s 0 a b : ℤ) + (priceChild s 1 c d : ℤ) + (priceD1 s : ℤ)) +
          3 * FIX_SH * (getPairFast (a + b) (c + d) + scalarFast a + scalarFast b + scalarFast c + scalarFast d) ≤
          getA1 s (a + b) + getB1 s (c + d) + 5 * G_SH * (priceD1 s : ℤ) + 3 * FIX_SH * getPairFast (a + b) (c + d) := by
        linarith [hA.1, hB.2.2.1]
      have h2 : 5 * G_SH * ((priceChild s 0 a b : ℤ) + (priceChild s 1 c d : ℤ) + (priceD1 s : ℤ)) +
          3 * FIX_SH * (scalarFast (a + b + c + d) + getPairFast a b + getPairFast c d) ≤
          getA2 s (a + b) + getB2 s (c + d) + 5 * G_SH * (priceD1 s : ℤ) + 3 * FIX_SH * scalarFast (a + b + c + d) := by
        linarith [hA.2.1, hB.2.2.2]
      apply le_min
      · have h := mul_le_mul_of_nonneg_left (min_le_left
          (getPairFast (a + b) (c + d) + scalarFast a + scalarFast b + scalarFast c + scalarFast d)
          (scalarFast (a + b + c + d) + getPairFast a b + getPairFast c d)) hFIX
        linarith
      · have h := mul_le_mul_of_nonneg_left (min_le_right
          (getPairFast (a + b) (c + d) + scalarFast a + scalarFast b + scalarFast c + scalarFast d)
          (scalarFast (a + b + c + d) + getPairFast a b + getPairFast c d)) hFIX
        linarith

/-! ## 3. Depth-1 Bilinear Envelope Tables (`M1, M2`), Medium (`9..12`), and Large (`> 12`) -/

private def treeM1_0 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000000614606090365) (BTree.leaf 1000002151578545860))) (BTree.node (BTree.node (BTree.leaf 1000004091845198025) (BTree.leaf 1000005198193325090)) (BTree.node (BTree.leaf 1000006288768835200) (BTree.leaf 1000007190646301695)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000008009046344300) (BTree.leaf 1000008461152233330)) (BTree.node (BTree.leaf 1000009026079470660) (BTree.leaf 1000009379891506005))) (BTree.node (BTree.node (BTree.leaf 1000009874224013580) (BTree.leaf 1000010510363625595)) (BTree.node (BTree.leaf 1000011186856860940) (BTree.leaf 1000011895539671520))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000012123083241680) (BTree.leaf 1000011955029857315)) (BTree.node (BTree.leaf 1000012300023837960) (BTree.leaf 1000012166915339440))) (BTree.node (BTree.node (BTree.leaf 1000012733599816810) (BTree.leaf 1000012975980618290)) (BTree.node (BTree.leaf 1000013205537090315) (BTree.leaf 1000013322284855785)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000014014602369165) (BTree.leaf 1000013721091837230)) (BTree.node (BTree.leaf 1000014241428250575) (BTree.leaf 1000014410156089840))) (BTree.node (BTree.node (BTree.leaf 1000015057673012170) (BTree.leaf 1000015223332251435)) (BTree.node (BTree.leaf 1000015588876338030) (BTree.leaf 1000015605952876530)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000016006205410385) (BTree.leaf 1000013739898249155)) (BTree.node (BTree.leaf 1000012777379187925) (BTree.leaf 1000011946228426695))) (BTree.node (BTree.node (BTree.leaf 1000012242055465465) (BTree.leaf 1000011792559309420)) (BTree.node (BTree.leaf 1000011390267448190) (BTree.leaf 1000011511769481775)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000011473919720545) (BTree.leaf 1000010220896559315)) (BTree.node (BTree.leaf 1000010087420898085) (BTree.leaf 1000009882085636855))) (BTree.node (BTree.node (BTree.leaf 1000010177912675625) (BTree.leaf 1000009670563319580)) (BTree.node (BTree.leaf 1000009792065353165) (BTree.leaf 1000010087892391935))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000010087892391935) (BTree.leaf 1000008608788230705)) (BTree.node (BTree.leaf 1000007489881869475) (BTree.leaf 1000006954558147015))) (BTree.node (BTree.node (BTree.leaf 1000006954558147015) (BTree.leaf 1000006805312490970)) (BTree.node (BTree.leaf 1000006524522663325) (BTree.leaf 1000006524522663325)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000006524522663325) (BTree.leaf 1000005271499502095)) (BTree.node (BTree.leaf 1000005228515618405) (BTree.leaf 1000005228515618405))) (BTree.node (BTree.node (BTree.leaf 1000005228515618405) (BTree.leaf 1000004987284457175)) (BTree.node (BTree.leaf 1000004922330557175) (BTree.leaf 1000004922330557175))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000004922330557175) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
private def treeM2_0 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000000811830690365) (BTree.leaf 1000002024063745860))) (BTree.node (BTree.node (BTree.leaf 1000003430322198025) (BTree.leaf 1000003993426125090)) (BTree.node (BTree.leaf 1000004508752035200) (BTree.leaf 1000004927846501695)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000005436190544300) (BTree.leaf 1000005571848433330)) (BTree.node (BTree.leaf 1000006019094670660) (BTree.leaf 1000006114483306005))) (BTree.node (BTree.node (BTree.leaf 1000006556464516585) (BTree.leaf 1000006948115425595)) (BTree.node (BTree.leaf 1000007457845460940) (BTree.leaf 1000007984584671520))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000008096980238355) (BTree.leaf 1000007843907857315)) (BTree.node (BTree.leaf 1000007966450637960) (BTree.leaf 1000007583015939440))) (BTree.node (BTree.node (BTree.leaf 1000008149700416810) (BTree.leaf 1000008392081218290)) (BTree.node (BTree.leaf 1000008335435890315) (BTree.leaf 1000008452183655785)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000009144501169165) (BTree.leaf 1000008516882437230)) (BTree.node (BTree.leaf 1000009037218850575) (BTree.leaf 1000009205946689840))) (BTree.node (BTree.node (BTree.leaf 1000009853463612170) (BTree.leaf 1000010019122851435)) (BTree.node (BTree.leaf 1000010384666938030) (BTree.leaf 1000010401743476530)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000010801996010385) (BTree.leaf 1000008010886849155)) (BTree.node (BTree.leaf 1000006866424187925) (BTree.leaf 1000006035273426695))) (BTree.node (BTree.node (BTree.leaf 1000006331100465465) (BTree.leaf 1000005681437309420)) (BTree.node (BTree.leaf 1000005279145448190) (BTree.leaf 1000005400647481775)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000005140346520545) (BTree.leaf 1000003887323359315)) (BTree.node (BTree.leaf 1000003753847698085) (BTree.leaf 1000003548512436855))) (BTree.node (BTree.node (BTree.leaf 1000003844339475625) (BTree.leaf 1000003086663919580)) (BTree.node (BTree.leaf 1000003208165953165) (BTree.leaf 1000003503992991935))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000003503992991935) (BTree.leaf 1000002024888830705)) (BTree.node (BTree.leaf 1000000619780669475) (BTree.leaf 1000000084456947015))) (BTree.node (BTree.node (BTree.leaf 1000000084456947015) (BTree.leaf 999999935211290970)) (BTree.node (BTree.leaf 999999654421463325) (BTree.leaf 999999654421463325)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 999999654421463325) (BTree.leaf 999998401398302095)) (BTree.node (BTree.leaf 999998358414418405) (BTree.leaf 999998358414418405))) (BTree.node (BTree.node (BTree.leaf 999998358414418405) (BTree.leaf 999998117183257175)) (BTree.node (BTree.leaf 999998052229357175) (BTree.leaf 999998052229357175))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 999998052229357175) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
private def treeM1_1 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000001137783786785) (BTree.leaf 1000002876896665435))) (BTree.node (BTree.node (BTree.leaf 1000003926230770790) (BTree.leaf 1000004788232410300)) (BTree.node (BTree.leaf 1000005461917384240) (BTree.leaf 1000005914783995520)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000006643423768980) (BTree.leaf 1000007332798587345)) (BTree.node (BTree.leaf 1000008001445013825) (BTree.leaf 1000008202953705505))) (BTree.node (BTree.node (BTree.leaf 1000008527670307405) (BTree.leaf 1000008756018351055)) (BTree.node (BTree.leaf 1000009095972071485) (BTree.leaf 1000009270213992310))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000009400851255260) (BTree.leaf 1000009473279379860)) (BTree.node (BTree.leaf 1000009599107943480) (BTree.leaf 1000009808327562845))) (BTree.node (BTree.node (BTree.leaf 1000010397471354525) (BTree.leaf 1000010802378974955)) (BTree.node (BTree.leaf 1000010668903313725) (BTree.leaf 1000010423941162795)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000010719768201565) (BTree.leaf 1000010253589728500)) (BTree.node (BTree.leaf 1000010549416767270) (BTree.leaf 1000010769303344835))) (BTree.node (BTree.node (BTree.leaf 1000011065130383605) (BTree.leaf 1000011199694241445)) (BTree.node (BTree.leaf 1000011495521280215) (BTree.leaf 1000011773962718985)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000012069789757755) (BTree.leaf 1000009803482596525)) (BTree.node (BTree.leaf 1000008840963535295) (BTree.leaf 1000008009812774065))) (BTree.node (BTree.node (BTree.leaf 1000008305639812835) (BTree.leaf 1000007764158151605)) (BTree.node (BTree.leaf 1000007296912390375) (BTree.leaf 1000007575353829145)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000007537504067915) (BTree.leaf 1000006284480906685)) (BTree.node (BTree.leaf 1000006151005245455) (BTree.leaf 1000005945669984225))) (BTree.node (BTree.node (BTree.leaf 1000006241497022995) (BTree.leaf 1000005624776561765)) (BTree.node (BTree.leaf 1000005559822661765) (BTree.leaf 1000005559822661765))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000005559822661765) (BTree.leaf 1000004080718500535)) (BTree.node (BTree.leaf 1000002961812139305) (BTree.leaf 1000002426488416845))) (BTree.node (BTree.node (BTree.leaf 1000002426488416845) (BTree.leaf 1000002185257255615)) (BTree.node (BTree.leaf 1000001503909147730) (BTree.leaf 1000001503909147730)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000001503909147730) (BTree.leaf 1000000250885986500)) (BTree.node (BTree.leaf 1000000038471179120) (BTree.leaf 999999537308879120))) (BTree.node (BTree.node (BTree.leaf 999999537308879120) (BTree.leaf 999999000250679120)) (BTree.node (BTree.leaf 999998935296779120) (BTree.leaf 999998935296779120))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 999998935296779120) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
private def treeM2_1 : BTree ℕ := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1000000000000000000)) (BTree.node (BTree.leaf 1000001335008386785) (BTree.leaf 1000002749381865435))) (BTree.node (BTree.node (BTree.leaf 1000003264707770790) (BTree.leaf 1000003583465210300)) (BTree.node (BTree.leaf 1000003721315584240) (BTree.leaf 1000003651984195520)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000004070583484180) (BTree.leaf 1000004443494787345)) (BTree.node (BTree.leaf 1000004994460213825) (BTree.leaf 1000004937545505505))) (BTree.node (BTree.node (BTree.leaf 1000005119344107405) (BTree.leaf 1000005193770151055)) (BTree.node (BTree.leaf 1000005366960671485) (BTree.leaf 1000005359258992310))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000005406235159325) (BTree.leaf 1000005362157379860)) (BTree.node (BTree.leaf 1000005265534743480) (BTree.leaf 1000005224428162845))) (BTree.node (BTree.node (BTree.leaf 1000005813571954525) (BTree.leaf 1000006218479574955)) (BTree.node (BTree.leaf 1000005798802113725) (BTree.leaf 1000005553839962795)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000005849667001565) (BTree.leaf 1000005049380328500)) (BTree.node (BTree.leaf 1000005345207367270) (BTree.leaf 1000005565093944835))) (BTree.node (BTree.node (BTree.leaf 1000005860920983605) (BTree.leaf 1000005995484841445)) (BTree.node (BTree.leaf 1000006291311880215) (BTree.leaf 1000006569753318985)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000006865580357755) (BTree.leaf 1000004074471196525)) (BTree.node (BTree.leaf 1000002930008535295) (BTree.leaf 1000002098857774065))) (BTree.node (BTree.node (BTree.leaf 1000002394684812835) (BTree.leaf 1000001653036151605)) (BTree.node (BTree.leaf 1000001185790390375) (BTree.leaf 1000001464231829145)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1000001203930867915) (BTree.leaf 999999950907706685)) (BTree.node (BTree.leaf 999999817432045455) (BTree.leaf 999999612096784225))) (BTree.node (BTree.node (BTree.leaf 999999907923822995) (BTree.leaf 999999040877161765)) (BTree.node (BTree.leaf 999998975923261765) (BTree.leaf 999998975923261765))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 999998975923261765) (BTree.leaf 999997496819100535)) (BTree.node (BTree.leaf 999996091710939305) (BTree.leaf 999995556387216845))) (BTree.node (BTree.node (BTree.leaf 999995556387216845) (BTree.leaf 999995315156055615)) (BTree.node (BTree.leaf 999994633807947730) (BTree.leaf 999994633807947730)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 999994633807947730) (BTree.leaf 999993380784786500)) (BTree.node (BTree.leaf 999993168369979120) (BTree.leaf 999992667207679120))) (BTree.node (BTree.node (BTree.leaf 999992667207679120) (BTree.leaf 999992130149479120)) (BTree.node (BTree.leaf 999992065195579120) (BTree.leaf 999992065195579120))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 999992065195579120) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))

private def getM1 (s k : ℕ) : ℤ := Int.ofNat (BTree.getMSB 7 (if s == 0 then treeM1_0 else treeM1_1) k) - OFF_SH
private def getM2 (s k : ℕ) : ℤ := Int.ofNat (BTree.getMSB 7 (if s == 0 then treeM2_0 else treeM2_1) k) - OFF_SH

def validGroup2 (s1 s2 : ℕ) : Bool :=
  (s1 == 1 && s2 == 0) ||
  (1 ≤ s1 && s1 ≤ 32 && 1 ≤ s2 && s2 ≤ 32 && !(2 ≤ s2 && s1 < 2))

private def checkMSide (s : ℕ) : Bool :=
  (List.range 32).all fun i1 =>
    let s1 := i1 + 1
    (List.range 33).all fun s2 =>
      if !validGroup2 s1 s2 then true
      else
        let gv := gvalUB s s1 s2
        decide (gv + 2 * FIX_SH * (scalarFast s1 + scalarFast s2) ≤ getM1 s (s1 + s2)) &&
        decide (gv + 2 * FIX_SH * getPairFast s1 s2 ≤ getM2 s (s1 + s2))

private def checkMediumShapes : Bool :=
  (List.range 11).all fun l1i =>
    let l1 := l1i + 1
    (List.range (12 - l1)).all fun l2 =>
      if !validGroup2 l1 l2 then true
      else
        let sL := l1 + l2
        let lv := gvalUB 0 l1 l2
        (List.range (12 - sL)).all fun r1i =>
          let r1 := r1i + 1
          (List.range (13 - sL - r1)).all fun r2 =>
            if !validGroup2 r1 r2 then true
            else if 2 ≤ r1 + r2 && sL < 2 then true
            else if sL + r1 + r2 ≤ 8 then true
            else
              decide (lv + gvalUB 1 r1 r2 + 2 * FIX_SH * getSevenFast l1 l2 r1 r2 +
                3 * FIX_SH * scalarFast (sL + r1 + r2) ≤ 5 * FIX_SH * G_SH)

private def checkLargeSepRange (lo len : ℕ) : Bool :=
  (List.range len).all fun t =>
    let sL := lo + t
    (List.range 64).all fun rI =>
      let sR := rI + 1
      if 2 ≤ sR && sL < 2 then true
      else if sL + sR ≤ 12 then true
      else
        let b1 := getM1 0 sL + getM1 1 sR + 2 * FIX_SH * getPairFast sL sR + 3 * FIX_SH * scalarFast (sL + sR)
        let b2 := getM2 0 sL + getM2 1 sR + 5 * FIX_SH * scalarFast (sL + sR)
        decide (min b1 b2 ≤ 5 * FIX_SH * G_SH)

theorem checkM_0_ok : checkMSide 0 = true := by decide
theorem checkM_1_ok : checkMSide 1 = true := by decide
theorem checkMediumShapes_ok : checkMediumShapes = true := by decide
theorem checkLargeSep_0_ok : checkLargeSepRange 1 32 = true := by decide
theorem checkLargeSep_1_ok : checkLargeSepRange 33 32 = true := by decide

private lemma validGroup2_of_validSide1 {a b c d : ℕ} (hv : validSide1 a b c d = true) :
    validGroup2 (a + b) (c + d) = true := by
  unfold validSide1 at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hv
  unfold validGroup2
  rcases hv with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨hvab, hvcd⟩, hord⟩
  · decide
  · have ha : 1 ≤ a + b ∧ a + b ≤ 32 := by
      unfold validChild2 at hvab
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvab
      rcases hvab with ⟨rfl, rfl⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ <;> omega
    have hc : 1 ≤ c + d ∧ c + d ≤ 32 := by
      unfold validChild2 at hvcd
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvcd
      rcases hvcd with ⟨rfl, rfl⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ <;> omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact Or.inr ⟨⟨⟨⟨ha.1, ha.2⟩, hc.1⟩, hc.2⟩, hord⟩

private lemma checkM_sound {s s1 s2 : ℕ} (hs : s = 0 ∨ s = 1) (hv : validGroup2 s1 s2 = true) :
    gvalUB s s1 s2 + 2 * FIX_SH * (scalarFast s1 + scalarFast s2) ≤ getM1 s (s1 + s2) ∧
    gvalUB s s1 s2 + 2 * FIX_SH * getPairFast s1 s2 ≤ getM2 s (s1 + s2) := by
  have hbd : 1 ≤ s1 ∧ s1 ≤ 32 ∧ s2 ≤ 32 := by
    unfold validGroup2 at hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, _⟩ <;> omega
  have hchk : checkMSide s = true := by rcases hs with rfl | rfl; exact checkM_0_ok; exact checkM_1_ok
  have h1 := List.all_eq_true.mp hchk (s1 - 1) (List.mem_range.mpr (by omega))
  have hs1e : s1 - 1 + 1 = s1 := by omega
  simp only [hs1e] at h1
  have h2 := List.all_eq_true.mp h1 s2 (List.mem_range.mpr (by omega))
  rw [hv] at h2
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2

/-! ## 4. Master Depth-6 Active-Shape Budget Theorem -/

/-- **Universal Depth-6 Active-Shape Budget Theorem**: for EVERY valid depth-6 active binary shape
`(a1, a2, a3, a4)` on the left child and `(b1, b2, b3, b4)` on the right child (`sum ≤ 128`),
`5 * G_SH * (priceSide 0 a1..a4 + priceSide 1 b1..b4) + FIX_SH * getFifteenCap a1..b4 ≤ 5 * FIX_SH * G_SH`. -/
theorem active_shape_depth6_budget {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (hL : validSide1 a1 a2 a3 a4 = true) (hR : validSide1 b1 b2 b3 b4 = true)
    (hord : 2 ≤ b1 + b2 + b3 + b4 → 2 ≤ a1 + a2 + a3 + a4) :
    5 * G_SH * ((priceSide 0 a1 a2 a3 a4 + priceSide 1 b1 b2 b3 b4 : ℕ) : ℤ) +
      FIX_SH * getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 ≤ 5 * FIX_SH * G_SH := by
  have hgL : validGroup2 (a1 + a2) (a3 + a4) = true := validGroup2_of_validSide1 hL
  have hgR : validGroup2 (b1 + b2) (b3 + b4) = true := validGroup2_of_validSide1 hR
  have hL_bd : 1 ≤ a1 + a2 + a3 + a4 ∧ a1 + a2 + a3 + a4 ≤ 64 := by
    unfold validGroup2 at hgL
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgL
    rcases hgL with ⟨h1, h2⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ <;> omega
  have hR_bd : 1 ≤ b1 + b2 + b3 + b4 ∧ b1 + b2 + b3 + b4 ≤ 64 := by
    unfold validGroup2 at hgR
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgR
    rcases hgR with ⟨h1, h2⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ <;> omega
  have hsum128 : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 ≤ 128 := by omega
  rw [← getFifteenFast_eq hsum128]
  by_cases hle8 : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 ≤ 8
  · -- Small shapes (`sum ≤ 8`): verified directly in `checkSmallShapes_ok`!
    have ha1_lt : a1 < 8 := by omega
    have ha2_lt : a2 < 8 - a1 := by omega
    have ha3_lt : a3 < 8 - a1 - a2 := by omega
    have ha4_lt : a4 < 8 - a1 - a2 - a3 := by omega
    have h1 := List.all_eq_true.mp checkSmallShapes_ok a1 (List.mem_range.mpr ha1_lt)
    have h2 := List.all_eq_true.mp h1 a2 (List.mem_range.mpr ha2_lt)
    have h3 := List.all_eq_true.mp h2 a3 (List.mem_range.mpr ha3_lt)
    have h4 := List.all_eq_true.mp h3 a4 (List.mem_range.mpr ha4_lt)
    rw [hL] at h4; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    have h5 := List.all_eq_true.mp h4 b1 (List.mem_range.mpr (by omega))
    have h6 := List.all_eq_true.mp h5 b2 (List.mem_range.mpr (by omega))
    have h7 := List.all_eq_true.mp h6 b3 (List.mem_range.mpr (by omega))
    have h8 := List.all_eq_true.mp h7 b4 (List.mem_range.mpr (by omega))
    rw [hR] at h8; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h8
    have hno : ¬ ((decide (2 ≤ b1 + b2 + b3 + b4) && decide (a1 + a2 + a3 + a4 < 2)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_neg hno, decide_eq_true_eq] at h8
    exact h8
  · -- Larger shapes (`sum ≥ 9`): bound `getFifteenFast ≤ cap15FallbackFast` and combine via `gvalUB`!
    have hf15_le : getFifteenFast a1 a2 a3 a4 b1 b2 b3 b4 ≤ cap15FallbackFast a1 a2 a3 a4 b1 b2 b3 b4 := by
      unfold getFifteenFast
      cases lookupFifteen a1 a2 a3 a4 b1 b2 b3 b4
      · exact le_rfl
      · exact min_le_left _ _
    have hFIX : 0 ≤ FIX_SH := by unfold FIX_SH; norm_num
    have hL_ub := side_le_gvalUB (Or.inl rfl) hL
    have hR_ub := side_le_gvalUB (Or.inr rfl) hR
    have hred : 5 * G_SH * ((priceSide 0 a1 a2 a3 a4 + priceSide 1 b1 b2 b3 b4 : ℕ) : ℤ) +
        FIX_SH * getFifteenFast a1 a2 a3 a4 b1 b2 b3 b4 ≤
        gvalUB 0 (a1 + a2) (a3 + a4) + gvalUB 1 (b1 + b2) (b3 + b4) +
        2 * FIX_SH * getSevenFast (a1 + a2) (a3 + a4) (b1 + b2) (b3 + b4) +
        3 * FIX_SH * scalarFast (a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4) := by
      have h1 := add_le_add_left (mul_le_mul_of_nonneg_left hf15_le hFIX)
        (5 * G_SH * ((priceSide 0 a1 a2 a3 a4 + priceSide 1 b1 b2 b3 b4 : ℕ) : ℤ))
      unfold cap15FallbackFast at h1
      push_cast at h1 ⊢
      linarith
    refine hred.trans ?_
    set l1 := a1 + a2
    set l2 := a3 + a4
    set r1 := b1 + b2
    set r2 := b3 + b4
    set sL := l1 + l2
    set sR := r1 + r2
    have hsum_eq : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 = sL + sR := by omega
    rw [hsum_eq]
    by_cases hle12 : sL + sR ≤ 12
    · -- Medium shapes (`9 ≤ sum ≤ 12`): verified directly in `checkMediumShapes_ok`!
      have hl1_pos : 1 ≤ l1 := by
        unfold validGroup2 at hgL
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgL
        rcases hgL with ⟨h1, _⟩ | ⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩ <;> omega
      have hr1_pos : 1 ≤ r1 := by
        unfold validGroup2 at hgR
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgR
        rcases hgR with ⟨h1, _⟩ | ⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩ <;> omega
      have h1 := List.all_eq_true.mp checkMediumShapes_ok (l1 - 1) (List.mem_range.mpr (by omega))
      have hl1e : l1 - 1 + 1 = l1 := by omega
      simp only [hl1e] at h1
      have h2 := List.all_eq_true.mp h1 l2 (List.mem_range.mpr (by omega))
      rw [hgL] at h2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
      have h3 := List.all_eq_true.mp h2 (r1 - 1) (List.mem_range.mpr (by omega))
      have hr1e : r1 - 1 + 1 = r1 := by omega
      simp only [hr1e] at h3
      have h4 := List.all_eq_true.mp h3 r2 (List.mem_range.mpr (by omega))
      rw [hgR] at h4; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
      have hno1 : ¬ ((decide (2 ≤ r1 + r2) && decide (l1 + l2 < 2)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hno2 : ¬ (l1 + l2 + r1 + r2 ≤ 8) := by omega
      rw [if_neg hno1, if_neg hno2, decide_eq_true_eq] at h4
      have hsL_eq : l1 + l2 + r1 + r2 = sL + sR := by omega
      simpa [sL, sR, hsL_eq] using h4
    · -- Large shapes (`sum > 12`): bilinear separation via `M1, M2` and `checkLargeSep_0/1_ok`!
      have hgt12 : 12 < l1 + l2 + r1 + r2 := by omega
      have h7 := getSevenFast_eq_min_of_gt12 (by omega : 1 ≤ l1 + l2) (by omega : 1 ≤ r1 + r2) hgt12
      have hM0 := checkM_sound (Or.inl rfl) hgL
      have hM1 := checkM_sound (Or.inr rfl) hgR
      have hsep : min (getM1 0 sL + getM1 1 sR + 2 * FIX_SH * getPairFast sL sR + 3 * FIX_SH * scalarFast (sL + sR))
          (getM2 0 sL + getM2 1 sR + 5 * FIX_SH * scalarFast (sL + sR)) ≤ 5 * FIX_SH * G_SH := by
        have hrun : ∀ lo len, checkLargeSepRange lo len = true → lo ≤ sL → sL < lo + len →
            min (getM1 0 sL + getM1 1 sR + 2 * FIX_SH * getPairFast sL sR + 3 * FIX_SH * scalarFast (sL + sR))
              (getM2 0 sL + getM2 1 sR + 5 * FIX_SH * scalarFast (sL + sR)) ≤ 5 * FIX_SH * G_SH := by
          intro lo len hc hlo hhi
          have h1 := List.all_eq_true.mp hc (sL - lo) (List.mem_range.mpr (by omega))
          have hsLe : lo + (sL - lo) = sL := by omega
          simp only [hsLe] at h1
          have h2 := List.all_eq_true.mp h1 (sR - 1) (List.mem_range.mpr (by omega))
          have hsRe : sR - 1 + 1 = sR := by omega
          simp only [hsRe] at h2
          have hno1 : ¬ ((decide (2 ≤ sR) && decide (sL < 2)) = true) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          have hno2 : ¬ (sL + sR ≤ 12) := by omega
          rw [if_neg hno1, if_neg hno2, decide_eq_true_eq] at h2
          exact h2
        by_cases hsL32 : sL ≤ 32
        · exact hrun 1 32 checkLargeSep_0_ok (by omega) (by omega)
        · exact hrun 33 32 checkLargeSep_1_ok (by omega) (by omega)
      have h2FIX : 0 ≤ 2 * FIX_SH := by unfold FIX_SH; norm_num
      have hsum4 : l1 + l2 + r1 + r2 = sL + sR := by omega
      rw [h7, hsum4]
      have hbound1 : gvalUB 0 l1 l2 + gvalUB 1 r1 r2 +
          2 * FIX_SH * (getPairFast sL sR + scalarFast l1 + scalarFast l2 + scalarFast r1 + scalarFast r2) +
          3 * FIX_SH * scalarFast (sL + sR) ≤
          getM1 0 sL + getM1 1 sR + 2 * FIX_SH * getPairFast sL sR + 3 * FIX_SH * scalarFast (sL + sR) := by
        linarith [hM0.1, hM1.1]
      have hbound2 : gvalUB 0 l1 l2 + gvalUB 1 r1 r2 +
          2 * FIX_SH * (scalarFast (sL + sR) + getPairFast l1 l2 + getPairFast r1 r2) +
          3 * FIX_SH * scalarFast (sL + sR) ≤
          getM2 0 sL + getM2 1 sR + 5 * FIX_SH * scalarFast (sL + sR) := by
        linarith [hM0.2, hM1.2]
      have hmin_le : gvalUB 0 l1 l2 + gvalUB 1 r1 r2 +
          2 * FIX_SH * min (getPairFast sL sR + scalarFast l1 + scalarFast l2 + scalarFast r1 + scalarFast r2)
            (scalarFast (sL + sR) + getPairFast l1 l2 + getPairFast r1 r2) +
          3 * FIX_SH * scalarFast (sL + sR) ≤
          min (getM1 0 sL + getM1 1 sR + 2 * FIX_SH * getPairFast sL sR + 3 * FIX_SH * scalarFast (sL + sR))
            (getM2 0 sL + getM2 1 sR + 5 * FIX_SH * scalarFast (sL + sR)) := by
        apply le_min
        · have h := mul_le_mul_of_nonneg_left (min_le_left
            (getPairFast sL sR + scalarFast l1 + scalarFast l2 + scalarFast r1 + scalarFast r2)
            (scalarFast (sL + sR) + getPairFast l1 l2 + getPairFast r1 r2)) h2FIX
          linarith
        · have h := mul_le_mul_of_nonneg_left (min_le_right
            (getPairFast sL sR + scalarFast l1 + scalarFast l2 + scalarFast r1 + scalarFast r2)
            (scalarFast (sL + sR) + getPairFast l1 l2 + getPairFast r1 r2)) h2FIX
          linarith
      exact hmin_le.trans hsep

end EqualSumsRandomSets
