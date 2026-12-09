import EqualSumsRandomSets.UpperCertTables

/-!
# Precomputed Exponential Table for Low-Rank Variational Certificates

Pre-verifies `expLowerNat u (5 * U_CAP) Q_EXP` once for all 152 distinct exponent budgets `u`
occurring across the 33,851 low-rank (`d ≤ 4`) variational entropy checks, stored in an 8-level
binary tree for `O(8)` kernel lookup.
-/

namespace EqualSumsRandomSets

inductive BTree (α : Type*)
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.get {α : Type*} : ℕ → BTree α → ℕ → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then BTree.get d l (idx / 2)
    else BTree.get d r (idx / 2)
  | _, .leaf v, _ => v
  | 0, .node l _, _ => BTree.get 0 l 0

def BTree.all {α : Type*} (p : α → Bool) : BTree α → Bool
  | .leaf v => p v
  | .node l r => BTree.all p l && BTree.all p r

lemma BTree.all_get {α : Type*} {p : α → Bool} :
    ∀ (d : ℕ) (t : BTree α) (idx : ℕ), BTree.all p t = true → p (BTree.get d t idx) = true
  | 0, .leaf v, _, h => h
  | d + 1, .leaf v, _, h => h
  | 0, .node l _, _, h => by
    simp only [BTree.all, Bool.and_eq_true] at h
    exact BTree.all_get 0 l 0 h.1
  | d + 1, .node l r, idx, h => by
    simp only [BTree.all, Bool.and_eq_true] at h
    unfold BTree.get
    split_ifs
    · exact BTree.all_get d l (idx / 2) h.1
    · exact BTree.all_get d r (idx / 2) h.2

/-- Note: we index `BTree` MSB-first for tree construction so let's define `BTree.getMSB`! -/
def BTree.getMSB {α : Type*} : ℕ → BTree α → ℕ → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
    if idx < 2 ^ d then BTree.getMSB d l idx
    else BTree.getMSB d r (idx - 2 ^ d)
  | _, .leaf v, _ => v
  | 0, .node l _, _ => BTree.getMSB 0 l 0

lemma BTree.all_getMSB {α : Type*} {p : α → Bool} :
    ∀ (d : ℕ) (t : BTree α) (idx : ℕ), BTree.all p t = true → p (BTree.getMSB d t idx) = true
  | 0, .leaf v, _, h => h
  | d + 1, .leaf v, _, h => h
  | 0, .node l _, _, h => by
    simp only [BTree.all, Bool.and_eq_true] at h
    exact BTree.all_getMSB 0 l 0 h.1
  | d + 1, .node l r, idx, h => by
    simp only [BTree.all, Bool.and_eq_true] at h
    unfold BTree.getMSB
    split_ifs
    · exact BTree.all_getMSB d l idx h.1
    · exact BTree.all_getMSB d r (idx - 2 ^ d) h.2

/-- Depth-8 binary tree storing all 152 `(u, expLowerNat u (5 * U_CAP) Q_EXP)` pairs. -/
def expTree : BTree (ℕ × ℕ) :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf (151742745, 20797959896507)) (.leaf (151742746, 20797960312487))) (.node (.leaf (193323155, 47773118173708)) (.leaf (193323156, 47773119129169)))) (.node (.node (.leaf (206949565, 62739504182543)) (.leaf (232408555, 104393884901953))) (.node (.leaf (232974115, 105581408510359)) (.leaf (243323155, 129860799020155))))) (.node (.node (.node (.leaf (243323156, 129860801617269)) (.leaf (245832710, 136544995818135))) (.node (.leaf (256846315, 170191844867850)) (.leaf (260566085, 183336213603130)))) (.node (.node (.leaf (272106945, 230935603745923)) (.leaf (276128030, 250275071751978))) (.node (.leaf (277051505, 254940478431120)) (.leaf (278778450, 263899671837197)))))) (.node (.node (.node (.node (.leaf (279993530, 270391416511986)) (.leaf (286432441, 307553427461576))) (.node (.leaf (286432445, 307553452065884)) (.leaf (295832710, 371167780898863)))) (.node (.node (.leaf (297489870, 383675598509071)) (.leaf (300470450, 407242568779443))) (.node (.leaf (301062820, 412096028056050)) (.leaf (301075975, 412204464784627))))) (.node (.node (.node (.leaf (301365735, 414600207297655)) (.leaf (306949565, 463585716023312))) (.node (.leaf (310566085, 498359497935574)) (.leaf (312955815, 522756775767334)))) (.node (.node (.leaf (313931455, 533057394308983)) (.leaf (313950151, 533256752398924))) (.node (.leaf (313950155, 533256795058999)) (.leaf (319137365, 591550644374908))))))) (.node (.node (.node (.node (.node (.leaf (319416400, 594861139904768)) (.leaf (320089125, 602918783341967))) (.node (.leaf (322106945, 627748055208875)) (.leaf (325991446, 678462304077440)))) (.node (.node (.leaf (325991450, 678462358353833)) (.leaf (326128030, 680318179659639))) (.node (.leaf (333786720, 792929567570789)) (.leaf (334869285, 810284726419915))))) (.node (.node (.node (.leaf (334924145, 811174258728028)) (.leaf (336779140, 841833961977935))) (.node (.leaf (345832710, 1008938634126936)) (.leaf (347489870, 1042938407451886)))) (.node (.node (.leaf (349925390, 1094997982735128)) (.leaf (351062820, 1120193144646285))) (.node (.leaf (351075975, 1120487906235760)) (.leaf (354673480, 1204078231394464)))))) (.node (.node (.node (.node (.leaf (355410511, 1221958550787712)) (.leaf (355410515, 1221958648546779))) (.node (.leaf (360566085, 1354681567280401)) (.leaf (364106310, 1454076397936053)))) (.node (.node (.leaf (368224110, 1578897661604402)) (.leaf (370089125, 1638903172797900))) (.node (.leaf (375991446, 1844251752466966)) (.leaf (375991450, 1844251900011053))))) (.node (.node (.node (.leaf (376128030, 1849296545341369)) (.leaf (384869285, 2202582247706298))) (.node (.leaf (388333495, 2360597160208169)) (.leaf (388340100, 2360909015692455)))) (.node (.node (.leaf (403686955, 3209078489526014)) (.leaf (404387570, 3254361579230748))) (.node (.leaf (405410511, 3321627723733196)) (.leaf (405410515, 3321627989443182)))))))) (.node (.node (.node (.node (.node (.node (.leaf (410566085, 3682406287674724)) (.leaf (410642231, 3688018570301890))) (.node (.leaf (410642235, 3688018865345768)) (.leaf (411806640, 3774913698097590)))) (.node (.node (.leaf (413950151, 3940264058609367)) (.leaf (413950155, 3940264373800756))) (.node (.leaf (428306660, 5250786742101818)) (.leaf (429263690, 5352257962912442))))) (.node (.node (.node (.leaf (435821231, 6102321917780499)) (.leaf (436441935, 6178548794606327))) (.node (.leaf (437573286, 6319944591877789)) (.leaf (437573290, 6319945097475088)))) (.node (.node (.leaf (440322085, 6677117757545494)) (.leaf (445373300, 7386918909401218))) (.node (.leaf (454086779, 8793214117543082)) (.leaf (455410511, 9029120282332994)))))) (.node (.node (.node (.node (.leaf (455410515, 9029121004602895)) (.leaf (458826055, 9667462069726173))) (.node (.leaf (460642231, 10025073862604596)) (.leaf (460642235, 10025074664645638)))) (.node (.node (.leaf (461594389, 10217812298106689)) (.leaf (468587920, 11751761226918278))) (.node (.leaf (469544950, 11978863491213309)) (.leaf (474625751, 13260102848338180))))) (.node (.node (.node (.leaf (474625755, 13260103909179640)) (.leaf (476910245, 13880009243118000))) (.node (.leaf (487573286, 17179390540948631)) (.leaf (487573290, 17179391915265309)))) (.node (.node (.leaf (491685200, 18651913120502784)) (.leaf (494370920, 19681185350027380))) (.node (.leaf (501875649, 22868437871771561)) (.leaf (502188614, 23012027200409294))))))) (.node (.node (.node (.node (.node (.leaf (508673792, 26198982156113912)) (.leaf (509323117, 26541434050956185))) (.node (.leaf (524625751, 36044696616068335)) (.leaf (524625755, 36044699499514884)))) (.node (.node (.leaf (525342865, 36565384749628812)) (.leaf (526658690, 37540431331615270))) (.node (.leaf (528040130, 38592089529926005)) (.leaf (530673630, 40679216910584700))))) (.node (.node (.node (.leaf (537573286, 46698425131575307)) (.leaf (537573290, 46698428867264257))) (.node (.leaf (538724515, 47786110454781847)) (.leaf (552696160, 63191381362784587)))) (.node (.node (.leaf (557424952, 69459493895418256)) (.leaf (558571270, 71070342143899380))) (.node (.leaf (559073020, 71787123462695053)) (.leaf (559528300, 72443773352714347)))))) (.node (.node (.node (.node (.leaf (563551065, 78513141703500568)) (.leaf (563981250, 79191559487447787))) (.node (.leaf (567125530, 84331488220556372)) (.leaf (568681090, 86996381080182563)))) (.node (.node (.leaf (571147075, 91394584029695153)) (.leaf (574625751, 97979643823780578))) (.node (.leaf (574625755, 97979651662689942)) (.leaf (578040130, 104904175691246884))))) (.node (.node (.node (.leaf (580586130, 110384234589549866)) (.leaf (587815985, 127557139992763489))) (.node (.leaf (591858999, 138299925641807953)) (.leaf (593197510, 142052246213977505)))) (.node (.node (.leaf (595855831, 149809028707891803)) (.leaf (597869445, 155965311604348181))) (.node (.leaf (603066650, 173049506969012306)) (.leaf (603838885, 175742950865553732))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (603881895, 175894189991062763)) (.leaf (606457270, 185191443736190363))) (.node (.leaf (607766490, 190104614071899138)) (.leaf (613551065, 213420846387228641)))) (.node (.node (.leaf (613981250, 215264977121304746)) (.leaf (618681090, 236480681832275004))) (.node (.leaf (619224515, 239064889917970499)) (.leaf (624625751, 266336285366602399))))) (.node (.node (.node (.leaf (624625755, 266336306671869067)) (.leaf (626390340, 275903597701854914))) (.node (.leaf (626901385, 278738041391264483)) (.leaf (632282910, 310412767853515985)))) (.node (.node (.leaf (636304455, 336411065359298146)) (.leaf (637815985, 346736255732264384))) (.node (.leaf (643197510, 386138039573055485)) (.leaf (645855831, 407223160473776795)))))) (.node (.node (.node (.node (.leaf (658309915, 522404933072800823)) (.leaf (661700535, 559059227991117485))) (.node (.leaf (663026825, 574087153991470621)) (.leaf (668143371, 635945037776194133)))) (.node (.node (.leaf (669039275, 647442651805279987)) (.leaf (669224515, 649845746088298900))) (.node (.leaf (691547720, 1015563714463080569)) (.leaf (716943800, 1687697952438656500))))) (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))))))) (.node (.node (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))))) (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))))) (.node (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))))) (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))))) (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))))) (.node (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))))) (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))))))) (.node (.node (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))))) (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))))) (.node (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))))) (.node (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))) (.node (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000))) (.node (.leaf (0, 1000000000000)) (.leaf (0, 1000000000000)))))))))

def checkExpEntry (uv : ℕ × ℕ) : Bool :=
  decide (uv.2 ≤ expLowerNat uv.1 (5 * U_CAP) Q_EXP)

theorem checkExpTree_ok : BTree.all checkExpEntry expTree = true := by decide

/-- Soundness of `expTree`: for any index `idx`, the stored `(u, val)` satisfies
`val ≤ Q_EXP * exp(u / (5 * U_CAP))`. -/
theorem expTree_sound (idx : ℕ) :
    let uv := BTree.getMSB 8 expTree idx
    (uv.2 : ℝ) ≤ (Q_EXP : ℝ) * Real.exp ((uv.1 : ℝ) / (5 * (U_CAP : ℝ))) := by
  intro uv
  have hchk := BTree.all_getMSB 8 expTree idx checkExpTree_ok
  unfold checkExpEntry at hchk
  rw [decide_eq_true_eq] at hchk
  have h1 : (uv.2 : ℝ) ≤ (expLowerNat uv.1 (5 * U_CAP) Q_EXP : ℝ) := by exact_mod_cast hchk
  have h5U : 0 < 5 * U_CAP := Nat.mul_pos (by norm_num) U_CAP_pos
  have h2 := expLowerNat_le_exp (num := uv.1) h5U Q_EXP_pos
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1.trans h2

end EqualSumsRandomSets
