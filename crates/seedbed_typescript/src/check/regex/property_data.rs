use super::property::listed;

#[derive(Clone, Copy)]
pub(super) struct Word {
    pub(super) head: u128,
    pub(super) tail: u128,
}

pub(super) const CATEGORY_NAMES: [Word; 2] = [
    Word {
        head: 21_872_995_065_212_755_865_893_031_422,
        tail: 0,
    },
    Word {
        head: 2_856,
        tail: 0,
    },
];

pub(super) const SCRIPT_NAMES: [Word; 4] = [
    Word {
        head: 31_824_211_321,
        tail: 0,
    },
    Word {
        head: 3_624,
        tail: 0,
    },
    Word {
        head: 2_348_212_326_387_494_419_267_220_884_728,
        tail: 0,
    },
    Word {
        head: 231_997,
        tail: 0,
    },
];

pub(super) const STRINGS: [Word; 7] = [
    Word {
        head: 14_535_572_896_250_285_038,
        tail: 0,
    },
    Word {
        head: 20_993_996_282_302_230_405_375_794_216_912_501_290,
        tail: 0,
    },
    Word {
        head: 37_577_814_784_506_047_430_782_917_959_353_259_882,
        tail: 58_966_358_570,
    },
    Word {
        head: 37_577_814_784_506_047_422_657_570_579_983_084_211,
        tail: 2_602,
    },
    Word {
        head: 37_577_814_784_506_047_438_601_970_788_814_466_280,
        tail: 42,
    },
    Word {
        head: 37_577_814_784_506_047_445_422_672_424_467_082_472,
        tail: 42,
    },
    Word {
        head: 7_957_411_802_074_094,
        tail: 0,
    },
];

pub(super) const CATEGORY_0: [Word; 64] = [
    Word { head: 13, tail: 0 },
    Word {
        head: 434_559_671,
        tail: 0,
    },
    Word { head: 872, tail: 0 },
    Word {
        head: 950_058_581_297,
        tail: 0,
    },
    Word {
        head: 684_695_025,
        tail: 0,
    },
    Word { head: 875, tail: 0 },
    Word {
        head: 18_066_909_625,
        tail: 0,
    },
    Word { head: 883, tail: 0 },
    Word {
        head: 572_972_612_577_344_169,
        tail: 0,
    },
    Word { head: 884, tail: 0 },
    Word {
        head: 30_979_961_044_730_248_746,
        tail: 0,
    },
    Word { head: 888, tail: 0 },
    Word {
        head: 8_421_700_533_382_762,
        tail: 0,
    },
    Word { head: 22, tail: 0 },
    Word {
        head: 24_342_141_623,
        tail: 0,
    },
    Word {
        head: 1_421,
        tail: 0,
    },
    Word {
        head: 1_004_062_520_160_379_443_895,
        tail: 0,
    },
    Word {
        head: 1_457,
        tail: 0,
    },
    Word {
        head: 28_258_843_477_985_290_911_203_433_143,
        tail: 0,
    },
    Word {
        head: 1_458,
        tail: 0,
    },
    Word {
        head: 460_797_798_916_234_371_647_642_295,
        tail: 0,
    },
    Word {
        head: 1_460,
        tail: 0,
    },
    Word {
        head: 1_911_213_647_475_014_867_639,
        tail: 0,
    },
    Word {
        head: 1_465,
        tail: 0,
    },
    Word {
        head: 38_045_432_316_555_305_992_363_416_247,
        tail: 0,
    },
    Word {
        head: 1_466,
        tail: 0,
    },
    Word {
        head: 39_417_531_024_483_221_851_035_114_167,
        tail: 0,
    },
    Word { head: 23, tail: 0 },
    Word {
        head: 6_188_528,
        tail: 0,
    },
    Word {
        head: 4_178_307_126_833_605_899_087_344,
        tail: 0,
    },
    Word {
        head: 1_512,
        tail: 0,
    },
    Word {
        head: 2_201_623_164_299_604_028_912,
        tail: 0,
    },
    Word {
        head: 1_514,
        tail: 0,
    },
    Word {
        head: 4_777_321_439_103_914_468_077_040,
        tail: 0,
    },
    Word {
        head: 1_523,
        tail: 0,
    },
    Word {
        head: 480_188_584_949_158_394_499_853_808,
        tail: 0,
    },
    Word { head: 24, tail: 0 },
    Word {
        head: 26_756_151_991,
        tail: 0,
    },
    Word {
        head: 1_577,
        tail: 0,
    },
    Word {
        head: 4_432_585_186_006_780_898_605_751,
        tail: 0,
    },
    Word {
        head: 700_107_705,
        tail: 0,
    },
    Word {
        head: 1_585,
        tail: 0,
    },
    Word {
        head: 107_057_871_040_403_986_873_015,
        tail: 0,
    },
    Word {
        head: 1_588,
        tail: 0,
    },
    Word {
        head: 1_911_213_647_477_428_878_007,
        tail: 0,
    },
    Word { head: 26, tail: 0 },
    Word {
        head: 31_035_329_358_940_532_019,
        tail: 0,
    },
    Word {
        head: 904_608_313,
        tail: 0,
    },
    Word {
        head: 1_704,
        tail: 0,
    },
    Word {
        head: 18_376_774_116_957_122_861_318_613_314_480_565_555,
        tail: 0,
    },
    Word {
        head: 1_705,
        tail: 0,
    },
    Word {
        head: 18_083_327_677_440_804_597_243_768_115,
        tail: 0,
    },
    Word {
        head: 1_706,
        tail: 0,
    },
    Word {
        head: 1_091_648_126_954_359_731_260_983_012_659,
        tail: 0,
    },
    Word {
        head: 1_707,
        tail: 0,
    },
    Word {
        head: 1_325_594_044_456_559_883_406_352_510_259,
        tail: 0,
    },
    Word {
        head: 1_710,
        tail: 0,
    },
    Word {
        head: 6_428_169_201_502_917_666_809_194_429_738_291,
        tail: 0,
    },
    Word {
        head: 1_716,
        tail: 0,
    },
    Word {
        head: 2_052_150_027_898_413_612_218_412_625_203,
        tail: 0,
    },
    Word {
        head: 1_720,
        tail: 0,
    },
    Word {
        head: 31_986_607_400_117_744_638_823_427_379,
        tail: 0,
    },
    Word { head: 29, tail: 0 },
    Word {
        head: 32_191_970_609,
        tail: 0,
    },
];

pub(super) const CATEGORY_1: [Word; 16] = [
    Word {
        head: 1_896,
        tail: 0,
    },
    Word {
        head: 269_249_832_657_480_808_196_111_665,
        tail: 0,
    },
    Word {
        head: 1_904,
        tail: 0,
    },
    Word {
        head: 460_797_798_916_234_379_497_471_281,
        tail: 0,
    },
    Word {
        head: 1_906,
        tail: 0,
    },
    Word {
        head: 27_217_986_309_895_912_753,
        tail: 0,
    },
    Word {
        head: 1_908,
        tail: 0,
    },
    Word {
        head: 1_911_213_647_482_864_696_625,
        tail: 0,
    },
    Word { head: 36, tail: 0 },
    Word {
        head: 8_351_176_145_476_919,
        tail: 0,
    },
    Word {
        head: 2_353,
        tail: 0,
    },
    Word {
        head: 6_870_133_099_470_615_373_126_967,
        tail: 0,
    },
    Word {
        head: 2_357,
        tail: 0,
    },
    Word {
        head: 8_634_570_744_903_483_369_252_037_899_033_911,
        tail: 0,
    },
    Word {
        head: 2_360,
        tail: 0,
    },
    Word {
        head: 577_142_297_914_069_728_158_784_823,
        tail: 0,
    },
];

pub(super) fn category(word: Word) -> bool {
    listed(&CATEGORY_0, word) || listed(&CATEGORY_1, word)
}

pub(super) const BINARY_0: [Word; 64] = [
    Word {
        head: 192_206_035,
        tail: 0,
    },
    Word {
        head: 221_598_471_738_504_535_357_443_001,
        tail: 0,
    },
    Word {
        head: 2_960_061,
        tail: 0,
    },
    Word {
        head: 212_186_887_772_412_840,
        tail: 0,
    },
    Word {
        head: 197_614_438,
        tail: 0,
    },
    Word {
        head: 48_382,
        tail: 0,
    },
    Word {
        head: 52_287_715_359_401,
        tail: 0,
    },
    Word {
        head: 939_229_806_615_570_382_129,
        tail: 0,
    },
    Word {
        head: 13_667_592_525,
        tail: 0,
    },
    Word {
        head: 60_110_707_666_968_913_345_193,
        tail: 0,
    },
    Word {
        head: 13_667_592_535,
        tail: 0,
    },
    Word {
        head: 4_112_640_005_550_140_678_634_602,
        tail: 0,
    },
    Word { head: 851, tail: 0 },
    Word {
        head: 228_297_385,
        tail: 0,
    },
    Word {
        head: 18_227_171_224_628_813_678_983_395_005_650_914_409,
        tail: 2_729,
    },
    Word {
        head: 3_543_888,
        tail: 0,
    },
    Word {
        head: 18_227_171_224_628_813_678_983_395_005_652_692_341,
        tail: 2_729,
    },
    Word {
        head: 3_543_895,
        tail: 0,
    },
    Word {
        head: 18_227_171_224_628_813_678_983_435_554_440_251_832,
        tail: 2_729,
    },
    Word {
        head: 55_382,
        tail: 0,
    },
    Word {
        head: 18_227_171_224_628_813_678_983_441_834_264_811_960,
        tail: 2_933_274_352_297,
    },
    Word {
        head: 226_841_424,
        tail: 0,
    },
    Word {
        head: 18_227_171_224_628_813_678_983_470_323_388_287_416,
        tail: 2_729,
    },
    Word {
        head: 55_390,
        tail: 0,
    },
    Word {
        head: 18_227_171_224_628_813_678_983_475_198_062_135_736,
        tail: 2_729,
    },
    Word {
        head: 55_391,
        tail: 0,
    },
    Word {
        head: 3_829_293,
        tail: 0,
    },
    Word {
        head: 19_495_649_450_927_523_997_343_844_394_266_320_169,
        tail: 2_926_396_501_241,
    },
    Word { head: 915, tail: 0 },
    Word {
        head: 264_260_449_969_347_241,
        tail: 0,
    },
    Word {
        head: 60_085,
        tail: 0,
    },
    Word {
        head: 4_145_615_038_290_856,
        tail: 0,
    },
    Word {
        head: 60_326,
        tail: 0,
    },
    Word {
        head: 264_981_486,
        tail: 0,
    },
    Word {
        head: 305_502_854_202_502_269_209_849_081,
        tail: 0,
    },
    Word {
        head: 255_282_357,
        tail: 0,
    },
    Word {
        head: 4_773_482_096_958_068_638_018_231,
        tail: 0,
    },
    Word {
        head: 4_029_737,
        tail: 0,
    },
    Word {
        head: 5_125_487_373_619_101_470_902_891_723_255_338,
        tail: 0,
    },
    Word {
        head: 254_963_242,
        tail: 0,
    },
    Word {
        head: 80_085_740_213_023_301_001_365_672_095_027,
        tail: 0,
    },
    Word {
        head: 258_702_008,
        tail: 0,
    },
    Word {
        head: 21_224_054_985_332_400_879_291_018_494_311_062_440,
        tail: 0,
    },
    Word {
        head: 1_097_253_710_393,
        tail: 0,
    },
    Word {
        head: 70_224_507_214_519,
        tail: 0,
    },
    Word {
        head: 65_401,
        tail: 0,
    },
    Word {
        head: 84_383_292_539_869_733_219_882,
        tail: 0,
    },
    Word {
        head: 1_227_910_966_826,
        tail: 0,
    },
    Word {
        head: 345_633_966_243_306_430_876_003_561,
        tail: 0,
    },
    Word {
        head: 19_186_122_617,
        tail: 0,
    },
    Word {
        head: 5_255_499_397_909_433,
        tail: 0,
    },
    Word {
        head: 76_477,
        tail: 0,
    },
    Word {
        head: 6_239_184_619_877_369_305_630_431_050_964_279,
        tail: 0,
    },
    Word {
        head: 5_039_948,
        tail: 0,
    },
    Word {
        head: 399_307_838_127_706_632_216_025_870_416_715_063,
        tail: 0,
    },
    Word {
        head: 5_039_966,
        tail: 0,
    },
    Word {
        head: 22_168_185_544_547_974_826,
        tail: 0,
    },
    Word {
        head: 78_733,
        tail: 0,
    },
    Word {
        head: 84_565_186_473_465,
        tail: 0,
    },
    Word {
        head: 78_749,
        tail: 0,
    },
    Word {
        head: 22_656_152_657_223_670_696,
        tail: 0,
    },
    Word {
        head: 5_151_412,
        tail: 0,
    },
    Word {
        head: 1_536_534_625_369_348_078_897,
        tail: 0,
    },
    Word {
        head: 22_359_521_613,
        tail: 0,
    },
];

pub(super) const BINARY_1: [Word; 34] = [
    Word {
        head: 30_337_528_935_042_130_756_121_490_933_624_299_118,
        tail: 3_379,
    },
    Word {
        head: 91_727,
        tail: 0,
    },
    Word {
        head: 6_425_317_105_364_522,
        tail: 0,
    },
    Word {
        head: 382_978_743,
        tail: 0,
    },
    Word {
        head: 6_188_653,
        tail: 0,
    },
    Word {
        head: 32_998_226_529_130_408_677_423_681_989_302_922_542,
        tail: 3_321,
    },
    Word {
        head: 406_247_863,
        tail: 0,
    },
    Word {
        head: 8_041_740_100_331_440_824_097_213,
        tail: 0,
    },
    Word {
        head: 1_828_474_707_891,
        tail: 0,
    },
    Word {
        head: 8_634_752_683_463_828_579_048_323_131_271_722,
        tail: 0,
    },
    Word {
        head: 28_569_917_533,
        tail: 0,
    },
    Word {
        head: 8_438_049_878_495_436_501_577_200,
        tail: 0,
    },
    Word {
        head: 459_173_360,
        tail: 0,
    },
    Word {
        head: 1_965_647_628_721,
        tail: 0,
    },
    Word {
        head: 145_359_825_142_030_004_223_125_866_913_079,
        tail: 0,
    },
    Word {
        head: 1_811,
        tail: 0,
    },
    Word {
        head: 2_350_614_107_374_798_893_576_015_788_465,
        tail: 0,
    },
    Word {
        head: 494_579_186,
        tail: 0,
    },
    Word {
        head: 34_383_829_027_281_935_017,
        tail: 0,
    },
    Word {
        head: 1_870,
        tail: 0,
    },
    Word {
        head: 636_988_304_761_453_389_964_242_973_922_618_675,
        tail: 0,
    },
    Word {
        head: 8_039_922,
        tail: 0,
    },
    Word {
        head: 2_520_110_965_677_399_145_863_815_523_693,
        tail: 0,
    },
    Word {
        head: 525_245_108,
        tail: 0,
    },
    Word {
        head: 8_962_508_905_934_378,
        tail: 0,
    },
    Word {
        head: 534_207_159,
        tail: 0,
    },
    Word {
        head: 165_338_935_233_744_598_472_054_783_843_639,
        tail: 0,
    },
    Word {
        head: 2_077,
        tail: 0,
    },
    Word {
        head: 38_870_259_048_979_524_138,
        tail: 0,
    },
    Word {
        head: 953_575_978,
        tail: 0,
    },
    Word {
        head: 2_530_925_379_569_046_994_602,
        tail: 0,
    },
    Word {
        head: 8_991_629,
        tail: 0,
    },
    Word {
        head: 9_654_714_394_635_769,
        tail: 0,
    },
    Word {
        head: 8_991_645,
        tail: 0,
    },
];

pub(super) fn binary(word: Word) -> bool {
    listed(&BINARY_0, word) || listed(&BINARY_1, word)
}

pub(super) const SCRIPT_0: [Word; 64] = [
    Word {
        head: 3_054_706,
        tail: 0,
    },
    Word {
        head: 195_500_466,
        tail: 0,
    },
    Word {
        head: 3_066_727,
        tail: 0,
    },
    Word {
        head: 69_001_087_374_899_829_632_100_522_191_283,
        tail: 0,
    },
    Word {
        head: 3_071_282,
        tail: 0,
    },
    Word {
        head: 3_111_335,
        tail: 0,
    },
    Word {
        head: 12_744_031_144,
        tail: 0,
    },
    Word {
        head: 3_112_110,
        tail: 0,
    },
    Word {
        head: 24_504_222_120_632_691_313_089_342_376,
        tail: 0,
    },
    Word {
        head: 3_112_115,
        tail: 0,
    },
    Word {
        head: 52_212_488_137_139,
        tail: 0,
    },
    Word {
        head: 3_128_889,
        tail: 0,
    },
    Word {
        head: 819_984_570_803,
        tail: 0,
    },
    Word {
        head: 3_304_558,
        tail: 0,
    },
    Word {
        head: 55_441_296_895_530,
        tail: 0,
    },
    Word {
        head: 3_304_634,
        tail: 0,
    },
    Word {
        head: 211_496_626,
        tail: 0,
    },
    Word {
        head: 3_305_016,
        tail: 0,
    },
    Word {
        head: 3_548_734_555_556_269,
        tail: 0,
    },
    Word {
        head: 3_305_072,
        tail: 0,
    },
    Word {
        head: 211_524_016,
        tail: 0,
    },
    Word {
        head: 3_321_068,
        tail: 0,
    },
    Word {
        head: 870_598_208_622,
        tail: 0,
    },
    Word {
        head: 3_333_176,
        tail: 0,
    },
    Word {
        head: 3_578_273_365_994_542,
        tail: 0,
    },
    Word {
        head: 3_362_164,
        tail: 0,
    },
    Word {
        head: 56_407_764_978_420,
        tail: 0,
    },
    Word {
        head: 3_373_485,
        tail: 0,
    },
    Word {
        head: 13_817_797_806,
        tail: 0,
    },
    Word {
        head: 3_373_486,
        tail: 0,
    },
    Word {
        head: 884_339_317_866,
        tail: 0,
    },
    Word {
        head: 3_386_158,
        tail: 0,
    },
    Word {
        head: 56_810_317_721_130,
        tail: 0,
    },
    Word {
        head: 3_386_217,
        tail: 0,
    },
    Word {
        head: 216_718_249,
        tail: 0,
    },
    Word {
        head: 3_566_642,
        tail: 0,
    },
    Word {
        head: 14_723_779_750,
        tail: 0,
    },
    Word {
        head: 3_566_840,
        tail: 0,
    },
    Word {
        head: 4_415_512_573_945_199_165_245_407_727_663_537,
        tail: 0,
    },
    Word {
        head: 3_567_086,
        tail: 0,
    },
    Word {
        head: 14_610_786_739,
        tail: 0,
    },
    Word {
        head: 3_594_674,
        tail: 0,
    },
    Word {
        head: 3_594_935,
        tail: 0,
    },
    Word {
        head: 60_313_014_831_786,
        tail: 0,
    },
    Word {
        head: 3_595_768,
        tail: 0,
    },
    Word {
        head: 247_086_074_320_054_707,
        tail: 0,
    },
    Word {
        head: 3_624_313,
        tail: 0,
    },
    Word {
        head: 14_845_189_032,
        tail: 0,
    },
    Word {
        head: 7_236_008,
        tail: 0,
    },
    Word {
        head: 3_628_211,
        tail: 0,
    },
    Word {
        head: 1_031_682_300_629_763_443_123,
        tail: 0,
    },
    Word {
        head: 3_628_537,
        tail: 0,
    },
    Word {
        head: 960_828_992_825,
        tail: 0,
    },
    Word {
        head: 3_665_393,
        tail: 0,
    },
    Word {
        head: 61_495_052_802_984,
        tail: 0,
    },
    Word {
        head: 3_845_862,
        tail: 0,
    },
    Word {
        head: 264_285_679_648_927_214,
        tail: 0,
    },
    Word {
        head: 3_860_912,
        tail: 0,
    },
    Word {
        head: 16_986_359_025_727_942_138,
        tail: 0,
    },
    Word {
        head: 3_885_879,
        tail: 0,
    },
    Word {
        head: 248_696_294,
        tail: 0,
    },
    Word {
        head: 3_902_969,
        tail: 0,
    },
    Word {
        head: 1_008_120_593_081,
        tail: 0,
    },
    Word {
        head: 3_911_025,
        tail: 0,
    },
];

pub(super) const SCRIPT_1: [Word; 64] = [
    Word {
        head: 65_616_125_094_323,
        tail: 0,
    },
    Word {
        head: 4_116_405,
        tail: 0,
    },
    Word {
        head: 326_135_275_778_610_320_783_200_142_231_296_888,
        tail: 0,
    },
    Word {
        head: 4_135_398,
        tail: 0,
    },
    Word {
        head: 1_084_070_005_171,
        tail: 0,
    },
    Word {
        head: 4_136_882,
        tail: 0,
    },
    Word {
        head: 1_084_458_953_640,
        tail: 0,
    },
    Word {
        head: 4_168_558,
        tail: 0,
    },
    Word {
        head: 69_936_811_826_088,
        tail: 0,
    },
    Word {
        head: 4_631_863,
        tail: 0,
    },
    Word {
        head: 77_709_777_758_643,
        tail: 0,
    },
    Word {
        head: 4_659_628,
        tail: 0,
    },
    Word {
        head: 320_207_254_613_367_720,
        tail: 0,
    },
    Word {
        head: 4_672_748,
        tail: 0,
    },
    Word {
        head: 84_619_531_421_554_241_124_974,
        tail: 0,
    },
    Word {
        head: 4_672_754,
        tail: 0,
    },
    Word {
        head: 111_483_598_008_332_523_354_734,
        tail: 0,
    },
    Word {
        head: 4_673_133,
        tail: 0,
    },
    Word {
        head: 19_141_155_752,
        tail: 0,
    },
    Word {
        head: 4_684_211,
        tail: 0,
    },
    Word {
        head: 1_227_938_044_774,
        tail: 0,
    },
    Word {
        head: 4_684_464,
        tail: 0,
    },
    Word {
        head: 299_805_360,
        tail: 0,
    },
    Word {
        head: 4_697_079,
        tail: 0,
    },
    Word {
        head: 78_803_638_316_654,
        tail: 0,
    },
    Word {
        head: 4_697_594,
        tail: 0,
    },
    Word {
        head: 78_812_430_404_462,
        tail: 0,
    },
    Word {
        head: 4_877_548,
        tail: 0,
    },
    Word {
        head: 19_978_440_369,
        tail: 0,
    },
    Word {
        head: 4_877_550,
        tail: 0,
    },
    Word {
        head: 76_211,
        tail: 0,
    },
    Word {
        head: 4_877_556,
        tail: 0,
    },
    Word {
        head: 1_278_623_825_204,
        tail: 0,
    },
    Word {
        head: 4_877_943,
        tail: 0,
    },
    Word {
        head: 19_980_057_011,
        tail: 0,
    },
    Word {
        head: 4_893_175,
        tail: 0,
    },
    Word {
        head: 20_042_447_548,
        tail: 0,
    },
    Word {
        head: 4_910_566,
        tail: 0,
    },
    Word {
        head: 82_385_638_157_542,
        tail: 0,
    },
    Word {
        head: 4_923_068,
        tail: 0,
    },
    Word {
        head: 15_693_361_423_576_062_147_737_360_613_798_271_864,
        tail: 0,
    },
    Word {
        head: 4_926_700,
        tail: 0,
    },
    Word {
        head: 1_963_094_011_838_106_127_596,
        tail: 0,
    },
    Word {
        head: 4_926_709,
        tail: 0,
    },
    Word {
        head: 33_204_285_912_059_381_222_950_164_771_401_051_443,
        tail: 44,
    },
    Word {
        head: 4_947_001,
        tail: 0,
    },
    Word {
        head: 448_776_736_334_718_112_855_524_127_295_040_742,
        tail: 0,
    },
    Word {
        head: 4_959_468,
        tail: 0,
    },
    Word {
        head: 121_722_665_549_810_802_551_219,
        tail: 0,
    },
    Word {
        head: 5_216_689,
        tail: 0,
    },
    Word {
        head: 464_335_120_491_027_368,
        tail: 0,
    },
    Word {
        head: 5_402_342,
        tail: 0,
    },
    Word {
        head: 90_636_272_184_874,
        tail: 0,
    },
    Word {
        head: 5_663_854,
        tail: 0,
    },
    Word {
        head: 95_037_538_325_934,
        tail: 0,
    },
    Word {
        head: 5_663_974,
        tail: 0,
    },
    Word {
        head: 95_032_170_409_190,
        tail: 0,
    },
    Word {
        head: 5_664_558,
        tail: 0,
    },
    Word {
        head: 5_691_831,
        tail: 0,
    },
    Word {
        head: 391_139_704_775_875_438,
        tail: 0,
    },
    Word {
        head: 5_692_599,
        tail: 0,
    },
    Word {
        head: 364_325_559,
        tail: 0,
    },
    Word {
        head: 5_692_719,
        tail: 0,
    },
    Word {
        head: 23_317_380_142,
        tail: 0,
    },
];

pub(super) const SCRIPT_2: [Word; 64] = [
    Word {
        head: 5_697_144,
        tail: 0,
    },
    Word {
        head: 7_046_782_543_543_566_233_513_168_945_999_225,
        tail: 0,
    },
    Word {
        head: 5_716_582,
        tail: 0,
    },
    Word {
        head: 1_484_780_366_438,
        tail: 0,
    },
    Word {
        head: 5_741_422,
        tail: 0,
    },
    Word {
        head: 23_198_407_534,
        tail: 0,
    },
    Word {
        head: 5_926_118,
        tail: 0,
    },
    Word {
        head: 134_602_756_381_106,
        tail: 0,
    },
    Word {
        head: 5_926_196,
        tail: 0,
    },
    Word {
        head: 92_596,
        tail: 0,
    },
    Word {
        head: 5_926_515,
        tail: 0,
    },
    Word {
        head: 379_296_691,
        tail: 0,
    },
    Word {
        head: 5_942_632,
        tail: 0,
    },
    Word {
        head: 24_341_023_590,
        tail: 0,
    },
    Word {
        head: 5_958_823,
        tail: 0,
    },
    Word {
        head: 381_364_730,
        tail: 0,
    },
    Word {
        head: 5_958_886,
        tail: 0,
    },
    Word {
        head: 99_973_594_839_371,
        tail: 0,
    },
    Word {
        head: 5_958_887,
        tail: 0,
    },
    Word {
        head: 99_973_594_839_372,
        tail: 0,
    },
    Word {
        head: 5_959_226,
        tail: 0,
    },
    Word {
        head: 6_023_726,
        tail: 0,
    },
    Word {
        head: 24_673_184_179,
        tail: 0,
    },
    Word {
        head: 6_023_790,
        tail: 0,
    },
    Word {
        head: 24_673_446_323,
        tail: 0,
    },
    Word {
        head: 6_187_887,
        tail: 0,
    },
    Word {
        head: 103_815_378_267_374,
        tail: 0,
    },
    Word {
        head: 6_188_070,
        tail: 0,
    },
    Word {
        head: 1_622_165_653_943,
        tail: 0,
    },
    Word {
        head: 6_188_265,
        tail: 0,
    },
    Word {
        head: 1_622_216_698_792,
        tail: 0,
    },
    Word {
        head: 6_188_270,
        tail: 0,
    },
    Word {
        head: 425_254_720_015_870_387,
        tail: 0,
    },
    Word {
        head: 6_188_520,
        tail: 0,
    },
    Word {
        head: 1_622_283_573_939,
        tail: 0,
    },
    Word {
        head: 6_204_011,
        tail: 0,
    },
    Word {
        head: 27_285_527_531_876_744_115,
        tail: 0,
    },
    Word {
        head: 6_204_649,
        tail: 0,
    },
    Word {
        head: 111_773_031_683_628_941_905_582,
        tail: 0,
    },
    Word {
        head: 6_204_904,
        tail: 0,
    },
    Word {
        head: 29_301_890_808_179_107_840_726_855_402,
        tail: 0,
    },
    Word {
        head: 6_204_916,
        tail: 0,
    },
    Word {
        head: 491_604_151_297_235_464_475_939_614_601_468_792,
        tail: 0,
    },
    Word {
        head: 6_234_034,
        tail: 0,
    },
    Word {
        head: 6_644_459_338_668_466,
        tail: 0,
    },
    Word {
        head: 6_244_974,
        tail: 0,
    },
    Word {
        head: 6_245_612,
        tail: 0,
    },
    Word {
        head: 6_706_175_706_327_475,
        tail: 0,
    },
    Word {
        head: 6_257_972,
        tail: 0,
    },
    Word {
        head: 97_780,
        tail: 0,
    },
    Word {
        head: 6_265_518,
        tail: 0,
    },
    Word {
        head: 1_746_295_994_705_011_010_224,
        tail: 0,
    },
    Word {
        head: 6_270_073,
        tail: 0,
    },
    Word {
        head: 1_643_662_175_470,
        tail: 0,
    },
    Word {
        head: 6_286_519,
        tail: 0,
    },
    Word {
        head: 1_647_771_068_855,
        tail: 0,
    },
    Word {
        head: 6_449_970,
        tail: 0,
    },
    Word {
        head: 28_367_212_524_312_358_382,
        tail: 0,
    },
    Word {
        head: 6_450_409,
        tail: 0,
    },
    Word {
        head: 28_369_202_014_149_832_174,
        tail: 0,
    },
    Word {
        head: 6_450_663,
        tail: 0,
    },
    Word {
        head: 2_042_167_479_921_259_394_955_908_934_067,
        tail: 0,
    },
    Word {
        head: 6_453_689,
        tail: 0,
    },
    Word {
        head: 6_925_247_036_697_011,
        tail: 0,
    },
];

pub(super) const SCRIPT_3: [Word; 64] = [
    Word {
        head: 6_467_366,
        tail: 0,
    },
    Word {
        head: 6_491_444,
        tail: 0,
    },
    Word {
        head: 101_428,
        tail: 0,
    },
    Word {
        head: 6_523_770,
        tail: 0,
    },
    Word {
        head: 418_089_850,
        tail: 0,
    },
    Word {
        head: 6_736_306,
        tail: 0,
    },
    Word {
        head: 431_151_538,
        tail: 0,
    },
    Word {
        head: 6_756_912,
        tail: 0,
    },
    Word {
        head: 113_358_375_676_974,
        tail: 0,
    },
    Word {
        head: 6_781_997,
        tail: 0,
    },
    Word {
        head: 464_335_132_323_417_000,
        tail: 0,
    },
    Word {
        head: 6_782_886,
        tail: 0,
    },
    Word {
        head: 434_040_742,
        tail: 0,
    },
    Word {
        head: 6_785_834,
        tail: 0,
    },
    Word {
        head: 434_268_970,
        tail: 0,
    },
    Word {
        head: 6_786_214,
        tail: 0,
    },
    Word {
        head: 1_778_965_495_718,
        tail: 0,
    },
    Word {
        head: 6_794_039,
        tail: 0,
    },
    Word {
        head: 464_335_133_461_372_599,
        tail: 0,
    },
    Word {
        head: 6_974_578,
        tail: 0,
    },
    Word {
        head: 7_488_897_158_130_922,
        tail: 0,
    },
    Word {
        head: 6_975_144,
        tail: 0,
    },
    Word {
        head: 30_676_995_483_119_200_698,
        tail: 0,
    },
    Word {
        head: 6_991_346,
        tail: 0,
    },
    Word {
        head: 464_335_127_760_022_440,
        tail: 0,
    },
    Word {
        head: 7_002_540,
        tail: 0,
    },
    Word {
        head: 117_483_140_961_958,
        tail: 0,
    },
    Word {
        head: 7_003_246,
        tail: 0,
    },
    Word {
        head: 26_332_940_757_692_212_339_703_905_945_752_334_062,
        tail: 0,
    },
    Word {
        head: 7_003_253,
        tail: 0,
    },
    Word {
        head: 520_021_234_411_254_218_418_974_446,
        tail: 0,
    },
    Word {
        head: 7_003_389,
        tail: 0,
    },
    Word {
        head: 481_272_375_378_373_043,
        tail: 0,
    },
    Word {
        head: 7_020_009,
        tail: 0,
    },
    Word {
        head: 6_220_212,
        tail: 0,
    },
    Word {
        head: 7_044_718,
        tail: 0,
    },
    Word {
        head: 26_332_940_757_692_212_339_703_905_945_922_231_206,
        tail: 51,
    },
    Word {
        head: 7_535_852,
        tail: 0,
    },
    Word {
        head: 30_781_893_868,
        tail: 0,
    },
    Word {
        head: 7_555_948,
        tail: 0,
    },
    Word {
        head: 359_899_716_641_716_465_426_157_478,
        tail: 0,
    },
    Word {
        head: 7_580_919,
        tail: 0,
    },
    Word {
        head: 485_178_280,
        tail: 0,
    },
    Word {
        head: 7_761_079,
        tail: 0,
    },
    Word {
        head: 8_333_377_803_098_547,
        tail: 0,
    },
    Word {
        head: 7_761_383,
        tail: 0,
    },
    Word {
        head: 2_042_167_503_536_550_573_817_955_543_475,
        tail: 0,
    },
    Word {
        head: 7_761_591,
        tail: 0,
    },
    Word {
        head: 533_372_513_912_593_894,
        tail: 0,
    },
    Word {
        head: 7_785_724,
        tail: 0,
    },
    Word {
        head: 34_275_997_491_967_487_212,
        tail: 0,
    },
    Word {
        head: 7_788_988,
        tail: 0,
    },
    Word {
        head: 2_041_836_399_027,
        tail: 0,
    },
    Word {
        head: 7_790_057,
        tail: 0,
    },
    Word {
        head: 2_041_835_317_862,
        tail: 0,
    },
    Word {
        head: 7_793_257,
        tail: 0,
    },
    Word {
        head: 2_042_955_749_810,
        tail: 0,
    },
    Word {
        head: 7_793_897,
        tail: 0,
    },
    Word {
        head: 6_112_917_010_410_094,
        tail: 0,
    },
    Word {
        head: 7_793_901,
        tail: 0,
    },
    Word {
        head: 2_043_124_542_566,
        tail: 0,
    },
    Word {
        head: 7_818_025,
        tail: 0,
    },
    Word {
        head: 2_049_448_536_499,
        tail: 0,
    },
    Word {
        head: 7_818_036,
        tail: 0,
    },
];

pub(super) const SCRIPT_4: [Word; 64] = [
    Word {
        head: 29_717_448_393_350_375_859,
        tail: 0,
    },
    Word {
        head: 7_818_726,
        tail: 0,
    },
    Word {
        head: 2_200_775_883_534_273_785_068,
        tail: 0,
    },
    Word {
        head: 7_819_188,
        tail: 0,
    },
    Word {
        head: 2_049_753_426_420,
        tail: 0,
    },
    Word {
        head: 7_843_049,
        tail: 0,
    },
    Word {
        head: 8_421_410_390_060_586,
        tail: 0,
    },
    Word {
        head: 7_859_316,
        tail: 0,
    },
    Word {
        head: 2_212_201_041_951_574_380_014,
        tail: 0,
    },
    Word {
        head: 7_859_688,
        tail: 0,
    },
    Word {
        head: 32_193_309_096,
        tail: 0,
    },
    Word {
        head: 8_022_823,
        tail: 0,
    },
    Word {
        head: 134_600_644_575_014,
        tail: 0,
    },
    Word {
        head: 8_023_095,
        tail: 0,
    },
    Word {
        head: 513_478_126,
        tail: 0,
    },
    Word {
        head: 8_023_146,
        tail: 0,
    },
    Word {
        head: 32_862_000_554,
        tail: 0,
    },
    Word {
        head: 8_023_162,
        tail: 0,
    },
    Word {
        head: 28_443_774_177_454_157_482,
        tail: 0,
    },
    Word {
        head: 8_023_217,
        tail: 0,
    },
    Word {
        head: 513_485_745,
        tail: 0,
    },
    Word {
        head: 8_023_276,
        tail: 0,
    },
    Word {
        head: 32_863_342_265,
        tail: 0,
    },
    Word {
        head: 8_023_801,
        tail: 0,
    },
    Word {
        head: 134_602_756_909_753,
        tail: 0,
    },
    Word {
        head: 8_039_546,
        tail: 0,
    },
    Word {
        head: 32_929_983_290,
        tail: 0,
    },
    Word {
        head: 8_043_756,
        tail: 0,
    },
    Word {
        head: 135_149_447_441_197,
        tail: 0,
    },
    Word {
        head: 8_047_724,
        tail: 0,
    },
    Word {
        head: 2_103_134_854_444,
        tail: 0,
    },
    Word {
        head: 8_051_110,
        tail: 0,
    },
    Word {
        head: 32_977_349_862,
        tail: 0,
    },
    Word {
        head: 8_051_118,
        tail: 0,
    },
    Word {
        head: 8_055_289,
        tail: 0,
    },
    Word {
        head: 2_111_641_983_411,
        tail: 0,
    },
    Word {
        head: 8_056_301,
        tail: 0,
    },
    Word {
        head: 2_111_911_210_598,
        tail: 0,
    },
    Word {
        head: 8_076_838,
        tail: 0,
    },
    Word {
        head: 32_863_342_118,
        tail: 0,
    },
    Word {
        head: 8_081_012,
        tail: 0,
    },
    Word {
        head: 8_309_175,
        tail: 0,
    },
    Word {
        head: 139_404_836_051_880,
        tail: 0,
    },
    Word {
        head: 8_547_246,
        tail: 0,
    },
    Word {
        head: 133_550,
        tail: 0,
    },
    Word {
        head: 8_580_717,
        tail: 0,
    },
    Word {
        head: 143_960_555_367_854,
        tail: 0,
    },
    Word {
        head: 8_809_958,
        tail: 0,
    },
    Word {
        head: 38_746_608_597_435_084_398,
        tail: 0,
    },
    Word {
        head: 8_817_524,
        tail: 0,
    },
    Word {
        head: 36_084_550_516,
        tail: 0,
    },
    Word {
        head: 9_132_724,
        tail: 0,
    },
    Word {
        head: 29_717_448_176_643_008_947,
        tail: 0,
    },
    Word {
        head: 9_146_045,
        tail: 0,
    },
    Word {
        head: 3_917_811_968_593_394,
        tail: 0,
    },
    Word {
        head: 9_351_150,
        tail: 0,
    },
    Word {
        head: 38_302_313_070,
        tail: 0,
    },
    Word {
        head: 9_366_446,
        tail: 0,
    },
    Word {
        head: 2_286,
        tail: 0,
    },
    Word {
        head: 9_596_135,
        tail: 0,
    },
    Word {
        head: 45_316_464_489_374_760_299_286_654_442,
        tail: 0,
    },
    Word {
        head: 9_628_909,
        tail: 0,
    },
    Word {
        head: 5_575_463_338_220_201,
        tail: 0,
    },
    Word {
        head: 7_236_014,
        tail: 0,
    },
];

pub(super) const SCRIPT_5: [Word; 4] = [
    Word {
        head: 9_695_166,
        tail: 0,
    },
    Word {
        head: 14_844_374_323,
        tail: 0,
    },
    Word {
        head: 9_699_327,
        tail: 0,
    },
    Word {
        head: 2_185_883_504_435,
        tail: 0,
    },
];

pub(super) fn script(word: Word) -> bool {
    listed(&SCRIPT_0, word)
        || listed(&SCRIPT_1, word)
        || listed(&SCRIPT_2, word)
        || listed(&SCRIPT_3, word)
        || listed(&SCRIPT_4, word)
        || listed(&SCRIPT_5, word)
}
