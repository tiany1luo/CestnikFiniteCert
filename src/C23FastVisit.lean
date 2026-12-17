import SeedBatchCore
import Seed23
import FastSeed
namespace C23FastVisit
open Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F23SeedBatch Mr002F23Long
set_option autoImplicit false
set_option maxRecDepth 1024
private def fTree : NTree := .node (.node (packedBits 17 0x13030959c4916241111c008c18451821fb10b50839440a81fda0faf07be43cd81de20e9b072f038ae1bdd0db186b9c34da1a080cbb862142fa417670b76859782bf215980a8f0537428f0143709cf04c342550125608ef0453421f61096081883f241ece0f120742038a81b940d7806a083240182c0b9905b382cb415300a4c05010262012400889041201ffc0f120754039181b540d60066f0326018800b76059602b88155c0a4a050b025b8124808a2042c020480f4c07180355019c80c0c04d6025a01140085c03fa01e300e9006b40346017e00b68058c02b2012f009280450020600de005c802bc012a0084003d0018000ac0045001d800c4004a0020000b000440018000700028000c00020000 7) (packedBits 17 0x4ccca61dd2eaa96104a7724ea524c891424820a3c7d1bb48cd945b9a29c912e2886e43a72192d0a9484284193a079101847fe03f5f1f668f8ca7b433d211e540f020766b3aa49d120e64c722538a19c108de406e1f368f1aff8d5fa6a1b348d19fe0cdee6615329999144c6de628d30d5982a8bf905f032e8217088b6ba59f32c6c95f60adec56312aa795048a69a526b28d314384a06e4f8d27461371c99ec4ba2256e9286092a648a923fe91c548c38454f225290f80866c428c20e99047480e63fc91f798f8b87aba3c451dc00eb58740e395d1c660e0ec6e32366f1aef0d464691033de19990c9bc633830f218240bedc5e1a2e6316c48b37c589c2bc015820a96853922923145f0a0d84eda26d1 7)) (.node (packedBits 17 0xb6965ac92d2256700b2a358de2c2f55f91aeb5d6e1ab3115762aabed4daea2b34f47a69ad2e9292af479da2c5d0de6837f3f8c9eb94ecc672e737e29aa8ccd3e632b300496f94b186553728a9938c495ce474521d4900d47a2639f11b468c86c5df22c25133088cfc3f961c570ce685d0c284e101b06a38275c0c2202eeffe67ed2bf041f4acf8c57b993d645e76cf1fc7835bb9d1d990eafe74b6b9fb1cbe0e4227135382c1be8cde016e4bb6c19b382d8306b5835191a536d0ae6790b36cd98dccb0464cd320c18d90c53761d33098581eebfb25f242f231768eba255c702de6d6cacb53459f7acaa96280afb35746ab48d5772aa2a548429e894ca0a52e52062874d41189f474f232749137be9ade 7) (packedBits 17 0xc2b460bdb02797f82becedef86f2857788babc5cd06e25b6f1b 7))
private def lTree : NTree := .node (.node (packedBits 17 0x15850a8a0524e28ad140e09e304dc2266212eb09650496423d0119f88c304524220110c3883d840ca20000fb787aa83c601dcb0e9d071d437f61b3c0d6a8696433e819990c778618c309c17e10b9f85b682d3215e90ab785314289e144f09d284d4c269a13400957848782372110f0869041041f8e0f360772039fc1c340db806c30348419780c5705ee82e88167a0ac10523827e81318096704a3023301116084a03e801dac0e7206d40349819e40c2805e202d08162c0a5c04ed02560121c08aa042301f100ec807200390019f00cd405e802b3014c00918043201f400f0006bc033a016b00a88051c022a01000073003180168009b0044801fc00ca005b0025000f000640021000b8001800040000 7) (packedBits 17 0x538ca96d54834a3a3511ca83d13f149dd04e45a6da5348e99254bf025af92af2943449892484521de8faa47442350d17fc8a9444b9221410e9e860a427420f9d04fa817c402d1fde0fcac7d113df79ebb8f39878873b7b1d990e9ec73d439689c740e15c6f8c37459b5a4d8d06b6735429a610d0c46761333f995f8c8b8637a313c9865cc12c5f922f4797738b9d05c062da09697cb2f658992b979583caa94541f295a945d4a1264fce2766938209a0e4c4225b612a9c93c4491d23ec11bd88c2845bb2278110ac8702428020f79051481043fd81f960fa087b403cf41e250ee8075b63a161cf10e4e0711237671b510d77469b8343219c40cbdc64643148185b8c0345ec62eb916fe0b4e4596a2bd3 7)) (.node (packedBits 17 0xc14c600fefc5b7b64bcd4dddb6e96972a2b8615b6eed7876960b3fc59846c85961f7b013d7c0aba915b63aca8d5f2aa9fd523aa84ed38029a054a92a408517fa87d9419f9ff4cf7e2771539d09b95cd3aa662130fe978a4b53e57d729d9940fc9a3a493b2299907d47ba23a551b188cc3c5e8a2bd114578922c41821cf70ccd85bfc27ba1031064c82b6c0f26041f00557f0a3f169f488f8317b4e3d4c9e6f8f1eb784dbbc2ddb44ec207529ba345cf5ae5d671cab86a5c092deaa6e8cb6e21b43cd88d6b7e3594daca6d6536a6134cc5a38ecfb56717333099662c9bb643b31b958aa8c3c3611f303517e86be205e74aedc5740eb89d5bb22d7b96952b33f58fd2c2415e1aada35617aab155300a85e 7) (packedBits 17 0xc35061a830d4186a0c35061a830d4186a0c34ce19ef0cf784d9 7))
private def fst (v : Nat) : Nat := fTree.get v 9
private def lst (v : Nat) : Nat := lTree.get v 9
private theorem fstEq0 : scan (fun v => fst v == Seed23.fstA[v]!) 0 64 = true := by decide +kernel
private theorem fstEq1 : scan (fun v => fst v == Seed23.fstA[v]!) 64 64 = true := by decide +kernel
private theorem fstEq2 : scan (fun v => fst v == Seed23.fstA[v]!) 128 64 = true := by decide +kernel
private theorem fstEq3 : scan (fun v => fst v == Seed23.fstA[v]!) 192 64 = true := by decide +kernel
private theorem fstEq4 : scan (fun v => fst v == Seed23.fstA[v]!) 256 64 = true := by decide +kernel
private theorem fstEq5 : scan (fun v => fst v == Seed23.fstA[v]!) 320 64 = true := by decide +kernel
private theorem fstEq6 : scan (fun v => fst v == Seed23.fstA[v]!) 384 12 = true := by decide +kernel
private theorem fst_eq (v : Nat) (hv : v < 396) : fst v = Seed23.fstA[v]! := by
  by_cases h0 : v < 64
  · exact beq_iff_eq.mp (scan_sound fstEq0 (by omega) (by omega))
  by_cases h1 : v < 128
  · exact beq_iff_eq.mp (scan_sound fstEq1 (by omega) (by omega))
  by_cases h2 : v < 192
  · exact beq_iff_eq.mp (scan_sound fstEq2 (by omega) (by omega))
  by_cases h3 : v < 256
  · exact beq_iff_eq.mp (scan_sound fstEq3 (by omega) (by omega))
  by_cases h4 : v < 320
  · exact beq_iff_eq.mp (scan_sound fstEq4 (by omega) (by omega))
  by_cases h5 : v < 384
  · exact beq_iff_eq.mp (scan_sound fstEq5 (by omega) (by omega))
  exact beq_iff_eq.mp (scan_sound fstEq6 (by omega) (by omega))

private theorem lstEq0 : scan (fun v => lst v == Seed23.lastA[v]!) 0 64 = true := by decide +kernel
private theorem lstEq1 : scan (fun v => lst v == Seed23.lastA[v]!) 64 64 = true := by decide +kernel
private theorem lstEq2 : scan (fun v => lst v == Seed23.lastA[v]!) 128 64 = true := by decide +kernel
private theorem lstEq3 : scan (fun v => lst v == Seed23.lastA[v]!) 192 64 = true := by decide +kernel
private theorem lstEq4 : scan (fun v => lst v == Seed23.lastA[v]!) 256 64 = true := by decide +kernel
private theorem lstEq5 : scan (fun v => lst v == Seed23.lastA[v]!) 320 64 = true := by decide +kernel
private theorem lstEq6 : scan (fun v => lst v == Seed23.lastA[v]!) 384 12 = true := by decide +kernel
private theorem lst_eq (v : Nat) (hv : v < 396) : lst v = Seed23.lastA[v]! := by
  by_cases h0 : v < 64
  · exact beq_iff_eq.mp (scan_sound lstEq0 (by omega) (by omega))
  by_cases h1 : v < 128
  · exact beq_iff_eq.mp (scan_sound lstEq1 (by omega) (by omega))
  by_cases h2 : v < 192
  · exact beq_iff_eq.mp (scan_sound lstEq2 (by omega) (by omega))
  by_cases h3 : v < 256
  · exact beq_iff_eq.mp (scan_sound lstEq3 (by omega) (by omega))
  by_cases h4 : v < 320
  · exact beq_iff_eq.mp (scan_sound lstEq4 (by omega) (by omega))
  by_cases h5 : v < 384
  · exact beq_iff_eq.mp (scan_sound lstEq5 (by omega) (by omega))
  exact beq_iff_eq.mp (scan_sound lstEq6 (by omega) (by omega))

def test (i : Nat) : Bool :=
  let v := Seed23.seed i
  (Nat.blt v 396) && Nat.ble (fst v) i && Nat.ble i (lst v)

theorem accept {lo span : Nat} (h : scan test lo span = true) :
    checkVisitsEntries Seed23.seed Seed23.fstA Seed23.lastA lo span = .ok () := by
  apply entriesComplete
  intro i hlo hhi
  have hi := scan_sound h hlo hhi
  simp only [test, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hi
  refine ⟨?_, ?_, ?_⟩
  · have hs : Seed23.fstA.size = 396 := by decide +kernel
    rw [hs]
    exact hi.1.1
  · rw [← fst_eq (Seed23.seed i) hi.1.1]; exact hi.1.2
  · rw [← lst_eq (Seed23.seed i) hi.1.1]; exact hi.2
#print axioms accept
end C23FastVisit
