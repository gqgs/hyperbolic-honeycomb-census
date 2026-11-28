import DeadOptions
import trivial_search_p0_5

namespace Census.DeadOptions.P05
open TrivialMask TrivialChain.p0_5
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def f6 : List (Nat × Nat) := [(16,0),(17,0),(62,21),(63,21),(104,21),(105,21),(140,21),(141,21),(174,21),(175,21),(206,21),(207,21),(208,21),(209,21),(210,21),(211,21),(212,21),(213,21),(214,21),(215,21),(216,21),(217,21),(218,21),(219,21),(220,21),(221,21),(222,21),(223,21),(224,21),(225,21),(226,21),(227,21),(228,21),(229,21),(230,21),(231,21),(232,21),(233,21),(234,21),(235,21),(236,21),(237,21)]
private theorem check6 : rowOK problem index 6 8 f6 = true := by decide +kernel
theorem excludes6 {ids : List Nat} (sol : ids∈fullSolutions problem) : 6 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 6 8 f6 check6 sol

private def f16 : List (Nat × Nat) := [(18,0),(19,0),(64,23),(65,23),(106,23),(107,23),(142,23),(143,23),(176,23),(177,23),(208,0),(209,0),(238,23),(239,23),(240,23),(241,23),(242,23),(243,23),(244,23),(245,23),(246,23),(247,23),(248,23),(249,23),(250,23),(251,23),(252,23),(253,23),(254,23),(255,23),(256,23),(257,23),(258,23),(259,23),(260,23),(261,23),(262,23),(263,23),(264,23),(265,23),(266,23),(267,23)]
private theorem check16 : rowOK problem index 16 9 f16 = true := by decide +kernel
theorem excludes16 {ids : List Nat} (sol : ids∈fullSolutions problem) : 16 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 16 9 f16 check16 sol

private def f19 : List (Nat × Nat) := [(16,0),(17,0),(62,21),(63,21),(104,21),(105,21),(140,21),(141,21),(174,21),(175,21),(206,21),(207,21),(208,0),(209,0),(210,21),(211,21),(212,21),(213,21),(214,21),(215,21),(216,21),(217,21),(218,21),(219,21),(220,21),(221,21),(222,21),(223,21),(224,21),(225,21),(226,21),(227,21),(228,21),(229,21),(230,21),(231,21),(232,21),(233,21),(234,21),(235,21),(236,21),(237,21)]
private theorem check19 : rowOK problem index 19 8 f19 = true := by decide +kernel
theorem excludes19 {ids : List Nat} (sol : ids∈fullSolutions problem) : 19 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 19 8 f19 check19 sol

private def f48 : List (Nat × Nat) := [(8,21),(9,23),(54,29),(55,29),(56,29),(57,29),(58,29),(59,29),(60,29),(61,29),(62,29),(63,29),(64,29),(65,29),(66,29),(67,29),(68,29),(69,29),(70,29),(71,29),(72,29),(73,29),(74,29),(75,29),(76,29),(77,29),(78,29),(79,29),(80,29),(81,29),(82,29),(83,29),(84,29),(85,29),(86,29),(87,29),(88,29),(89,29),(90,29),(91,29),(92,29),(93,29)]
private theorem check48 : rowOK problem index 48 3 f48 = true := by decide +kernel
theorem excludes48 {ids : List Nat} (sol : ids∈fullSolutions problem) : 48 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 48 3 f48 check48 sol

private def f54 : List (Nat × Nat) := [(48,29),(49,33),(50,39),(51,39),(52,39),(53,39)]
private theorem check54 : rowOK problem index 54 2 f54 = true := by decide +kernel
theorem excludes54 {ids : List Nat} (sol : ids∈fullSolutions problem) : 54 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 54 2 f54 check54 sol

private def f58 : List (Nat × Nat) := [(48,29),(49,33),(50,29),(51,33),(52,71),(53,71)]
private theorem check58 : rowOK problem index 58 2 f58 = true := by decide +kernel
theorem excludes58 {ids : List Nat} (sol : ids∈fullSolutions problem) : 58 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 58 2 f58 check58 sol

private def f66 : List (Nat × Nat) := [(48,29),(49,29),(50,39),(51,39),(52,39),(53,39)]
private theorem check66 : rowOK problem index 66 2 f66 = true := by decide +kernel
theorem excludes66 {ids : List Nat} (sol : ids∈fullSolutions problem) : 66 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 66 2 f66 check66 sol

private def f68 : List (Nat × Nat) := [(48,29),(49,33),(50,33),(51,29),(52,119),(53,119)]
private theorem check68 : rowOK problem index 68 2 f68 = true := by decide +kernel
theorem excludes68 {ids : List Nat} (sol : ids∈fullSolutions problem) : 68 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 68 2 f68 check68 sol

private def f78 : List (Nat × Nat) := [(48,29),(49,33),(50,51),(51,55),(52,29),(53,33)]
private theorem check78 : rowOK problem index 78 2 f78 = true := by decide +kernel
theorem excludes78 {ids : List Nat} (sol : ids∈fullSolutions problem) : 78 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 78 2 f78 check78 sol

private def f82 : List (Nat × Nat) := [(48,29),(49,33),(50,51),(51,55),(52,33),(53,29)]
private theorem check82 : rowOK problem index 82 2 f82 = true := by decide +kernel
theorem excludes82 {ids : List Nat} (sol : ids∈fullSolutions problem) : 82 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 82 2 f82 check82 sol

private def f94 : List (Nat × Nat) := [(12,21),(13,23),(58,39),(59,43),(100,51),(101,51),(136,51),(137,51),(138,51),(139,51),(140,51),(141,51),(142,51),(143,51),(144,51),(145,51),(146,51),(147,51),(148,51),(149,51),(150,51),(151,51),(152,51),(153,51),(154,51),(155,51),(156,51),(157,51),(158,51),(159,51),(160,51),(161,51),(162,51),(163,51),(164,51),(165,51),(166,51),(167,51),(168,51),(169,51),(170,51),(171,51)]
private theorem check94 : rowOK problem index 94 6 f94 = true := by decide +kernel
theorem excludes94 {ids : List Nat} (sol : ids∈fullSolutions problem) : 94 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 94 6 f94 check94 sol

private def f98 : List (Nat × Nat) := [(14,21),(15,23),(60,39),(61,43),(102,0),(103,0),(138,63),(139,63),(172,63),(173,63),(174,63),(175,63),(176,63),(177,63),(178,63),(179,63),(180,63),(181,63),(182,63),(183,63),(184,63),(185,63),(186,63),(187,63),(188,63),(189,63),(190,63),(191,63),(192,63),(193,63),(194,63),(195,63),(196,63),(197,63),(198,63),(199,63),(200,63),(201,63),(202,63),(203,63),(204,63),(205,63)]
private theorem check98 : rowOK problem index 98 7 f98 = true := by decide +kernel
theorem excludes98 {ids : List Nat} (sol : ids∈fullSolutions problem) : 98 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 98 7 f98 check98 sol

private def f102 : List (Nat × Nat) := [(24,21),(25,21),(70,39),(71,39),(112,0),(113,0),(148,65),(149,65),(182,0),(183,0),(214,65),(215,65),(244,65),(245,65),(272,65),(273,65),(298,65),(299,65),(322,65),(323,65),(324,65),(325,65),(326,65),(327,65),(328,65),(329,65),(330,65),(331,65),(332,65),(333,65),(334,65),(335,65),(336,65),(337,65),(338,65),(339,65),(340,65),(341,65),(342,65),(343,65),(344,65),(345,65)]
private theorem check102 : rowOK problem index 102 12 f102 = true := by decide +kernel
theorem excludes102 {ids : List Nat} (sol : ids∈fullSolutions problem) : 102 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 102 12 f102 check102 sol

private def f113 : List (Nat × Nat) := [(14,21),(15,21),(60,39),(61,39),(102,0),(103,0),(138,63),(139,63),(172,63),(173,63),(174,63),(175,63),(176,63),(177,63),(178,63),(179,63),(180,63),(181,63),(182,0),(183,0),(184,63),(185,63),(186,63),(187,63),(188,63),(189,63),(190,63),(191,63),(192,63),(193,63),(194,63),(195,63),(196,63),(197,63),(198,63),(199,63),(200,63),(201,63),(202,63),(203,63),(204,63),(205,63)]
private theorem check113 : rowOK problem index 113 7 f113 = true := by decide +kernel
theorem excludes113 {ids : List Nat} (sol : ids∈fullSolutions problem) : 113 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 113 7 f113 check113 sol

private def f136 : List (Nat × Nat) := [(50,29),(51,33),(94,51),(95,55),(96,71),(97,71)]
private theorem check136 : rowOK problem index 136 4 f136 = true := by decide +kernel
theorem excludes136 {ids : List Nat} (sol : ids∈fullSolutions problem) : 136 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 136 4 f136 check136 sol

private def f144 : List (Nat × Nat) := [(48,33),(49,29),(50,29),(51,33),(52,71),(53,71)]
private theorem check144 : rowOK problem index 144 2 f144 = true := by decide +kernel
theorem excludes144 {ids : List Nat} (sol : ids∈fullSolutions problem) : 144 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 144 2 f144 check144 sol

private def f146 : List (Nat × Nat) := [(50,29),(51,29),(94,51),(95,51),(96,71),(97,71)]
private theorem check146 : rowOK problem index 146 4 f146 = true := by decide +kernel
theorem excludes146 {ids : List Nat} (sol : ids∈fullSolutions problem) : 146 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 146 4 f146 check146 sol

private def f156 : List (Nat × Nat) := [(50,29),(51,33),(94,51),(95,55),(96,51),(97,55)]
private theorem check156 : rowOK problem index 156 4 f156 = true := by decide +kernel
theorem excludes156 {ids : List Nat} (sol : ids∈fullSolutions problem) : 156 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 156 4 f156 check156 sol

private def f160 : List (Nat × Nat) := [(50,29),(51,33),(94,51),(95,55),(96,55),(97,51)]
private theorem check160 : rowOK problem index 160 4 f160 = true := by decide +kernel
theorem excludes160 {ids : List Nat} (sol : ids∈fullSolutions problem) : 160 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 160 4 f160 check160 sol

private def f172 : List (Nat × Nat) := [(10,21),(11,23),(56,39),(57,43),(98,63),(99,65),(100,71),(101,75),(102,0),(103,0),(104,81),(105,81),(106,81),(107,81),(108,81),(109,81),(110,81),(111,81),(112,65),(113,63),(114,81),(115,81),(116,81),(117,81),(118,81),(119,81),(120,81),(121,81),(122,81),(123,81),(124,81),(125,81),(126,81),(127,81),(128,81),(129,81),(130,81),(131,81),(132,81),(133,81),(134,81),(135,81)]
private theorem check172 : rowOK problem index 172 5 f172 = true := by decide +kernel
theorem excludes172 {ids : List Nat} (sol : ids∈fullSolutions problem) : 172 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 172 5 f172 check172 sol

private def f182 : List (Nat × Nat) := [(10,21),(11,21),(56,39),(57,39),(98,63),(99,63),(100,71),(101,71),(102,0),(103,0),(104,81),(105,81),(106,81),(107,81),(108,81),(109,81),(110,81),(111,81),(112,0),(113,0),(114,81),(115,81),(116,81),(117,81),(118,81),(119,81),(120,81),(121,81),(122,81),(123,81),(124,81),(125,81),(126,81),(127,81),(128,81),(129,81),(130,81),(131,81),(132,81),(133,81),(134,81),(135,81)]
private theorem check182 : rowOK problem index 182 5 f182 = true := by decide +kernel
theorem excludes182 {ids : List Nat} (sol : ids∈fullSolutions problem) : 182 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 182 5 f182 check182 sol

private def f206 : List (Nat × Nat) := [(6,21),(7,23),(8,39),(9,43),(10,63),(11,65),(12,71),(13,75),(14,81),(15,85),(16,0),(17,0),(18,23),(19,21),(20,89),(21,89),(22,89),(23,89),(24,89),(25,89),(26,89),(27,89),(28,89),(29,89),(30,89),(31,89),(32,89),(33,89),(34,89),(35,89),(36,89),(37,89),(38,89),(39,89),(40,89),(41,89),(42,89),(43,89),(44,89),(45,89),(46,89),(47,89)]
private theorem check206 : rowOK problem index 206 1 f206 = true := by decide +kernel
theorem excludes206 {ids : List Nat} (sol : ids∈fullSolutions problem) : 206 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 206 1 f206 check206 sol

private def f208 : List (Nat × Nat) := [(6,21),(7,21),(8,39),(9,39),(10,63),(11,63),(12,71),(13,71),(14,81),(15,81),(16,0),(17,0),(18,0),(19,0),(20,89),(21,89),(22,89),(23,89),(24,89),(25,89),(26,89),(27,89),(28,89),(29,89),(30,89),(31,89),(32,89),(33,89),(34,89),(35,89),(36,89),(37,89),(38,89),(39,89),(40,89),(41,89),(42,89),(43,89),(44,89),(45,89),(46,89),(47,89)]
private theorem check208 : rowOK problem index 208 1 f208 = true := by decide +kernel
theorem excludes208 {ids : List Nat} (sol : ids∈fullSolutions problem) : 208 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 208 1 f208 check208 sol

private def f238 : List (Nat × Nat) := [(6,23),(7,21),(8,43),(9,39),(10,65),(11,63),(12,75),(13,71),(14,85),(15,81),(16,23),(17,21),(18,0),(19,0),(20,99),(21,99),(22,99),(23,99),(24,99),(25,99),(26,99),(27,99),(28,99),(29,99),(30,99),(31,99),(32,99),(33,99),(34,99),(35,99),(36,99),(37,99),(38,99),(39,99),(40,99),(41,99),(42,99),(43,99),(44,99),(45,99),(46,99),(47,99)]
private theorem check238 : rowOK problem index 238 1 f238 = true := by decide +kernel
theorem excludes238 {ids : List Nat} (sol : ids∈fullSolutions problem) : 238 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 238 1 f238 check238 sol

private def f268 : List (Nat × Nat) := [(48,33),(49,29),(50,55),(51,51),(52,109),(53,109)]
private theorem check268 : rowOK problem index 268 2 f268 = true := by decide +kernel
theorem excludes268 {ids : List Nat} (sol : ids∈fullSolutions problem) : 268 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 268 2 f268 check268 sol

private def f270 : List (Nat × Nat) := [(48,33),(49,29),(50,33),(51,29),(52,119),(53,119)]
private theorem check270 : rowOK problem index 270 2 f270 = true := by decide +kernel
theorem excludes270 {ids : List Nat} (sol : ids∈fullSolutions problem) : 270 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 270 2 f270 check270 sol

private def f280 : List (Nat × Nat) := [(48,33),(49,29),(50,55),(51,51),(52,29),(53,33)]
private theorem check280 : rowOK problem index 280 2 f280 = true := by decide +kernel
theorem excludes280 {ids : List Nat} (sol : ids∈fullSolutions problem) : 280 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 280 2 f280 check280 sol

private def f284 : List (Nat × Nat) := [(48,33),(49,29),(50,55),(51,51),(52,33),(53,29)]
private theorem check284 : rowOK problem index 284 2 f284 = true := by decide +kernel
theorem excludes284 {ids : List Nat} (sol : ids∈fullSolutions problem) : 284 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 284 2 f284 check284 sol

private def f296 : List (Nat × Nat) := [(50,33),(51,29),(94,55),(95,51),(96,119),(97,119)]
private theorem check296 : rowOK problem index 296 4 f296 = true := by decide +kernel
theorem excludes296 {ids : List Nat} (sol : ids∈fullSolutions problem) : 296 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 296 4 f296 check296 sol

private def f306 : List (Nat × Nat) := [(50,33),(51,29),(94,55),(95,51),(96,51),(97,55)]
private theorem check306 : rowOK problem index 306 4 f306 = true := by decide +kernel
theorem excludes306 {ids : List Nat} (sol : ids∈fullSolutions problem) : 306 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 306 4 f306 check306 sol

private def f310 : List (Nat × Nat) := [(50,33),(51,29),(94,55),(95,51),(96,55),(97,51)]
private theorem check310 : rowOK problem index 310 4 f310 = true := by decide +kernel
theorem excludes310 {ids : List Nat} (sol : ids∈fullSolutions problem) : 310 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 310 4 f310 check310 sol

private def f322 : List (Nat × Nat) := [(10,23),(11,21),(56,43),(57,39),(98,65),(99,63),(100,75),(101,71),(102,65),(103,63),(104,93),(105,89),(106,103),(107,99),(108,111),(109,109),(110,121),(111,119),(112,0),(113,0),(114,129),(115,129),(116,129),(117,129),(118,129),(119,129),(120,129),(121,129),(122,129),(123,129),(124,129),(125,129),(126,129),(127,129),(128,129),(129,129),(130,129),(131,129),(132,129),(133,129),(134,129),(135,129)]
private theorem check322 : rowOK problem index 322 5 f322 = true := by decide +kernel
theorem excludes322 {ids : List Nat} (sol : ids∈fullSolutions problem) : 322 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 322 5 f322 check322 sol

private def f388 : List (Nat × Nat) := [(32,21),(33,23),(78,39),(79,43),(120,63),(121,65),(156,71),(157,75),(190,81),(191,85),(222,89),(223,93),(252,99),(253,103),(280,109),(281,111),(306,119),(307,121),(330,129),(331,131),(396,207),(397,207),(416,207),(417,207),(434,207),(435,207),(450,207),(451,207),(452,207),(453,207),(454,207),(455,207),(456,207),(457,207),(458,207),(459,207),(460,207),(461,207),(462,207),(463,207),(464,207),(465,207)]
private theorem check388 : rowOK problem index 388 21 f388 = true := by decide +kernel
theorem excludes388 {ids : List Nat} (sol : ids∈fullSolutions problem) : 388 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 388 21 f388 check388 sol

private def f390 : List (Nat × Nat) := [(34,21),(35,23),(80,39),(81,43),(122,63),(123,65),(158,71),(159,75),(192,81),(193,85),(224,89),(225,93),(254,99),(255,103),(282,109),(283,111),(308,119),(309,121),(332,129),(333,131),(398,0),(399,0),(418,217),(419,217),(436,217),(437,217),(452,217),(453,217),(466,217),(467,217),(468,217),(469,217),(470,217),(471,217),(472,217),(473,217),(474,217),(475,217),(476,217),(477,217),(478,217),(479,217)]
private theorem check390 : rowOK problem index 390 22 f390 = true := by decide +kernel
theorem excludes390 {ids : List Nat} (sol : ids∈fullSolutions problem) : 390 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 390 22 f390 check390 sol

private def f398 : List (Nat × Nat) := [(38,21),(39,21),(84,39),(85,39),(126,63),(127,63),(162,71),(163,71),(196,81),(197,81),(228,89),(229,89),(258,99),(259,99),(286,109),(287,109),(312,119),(313,119),(336,129),(337,129),(402,0),(403,0),(422,219),(423,219),(440,219),(441,219),(456,219),(457,219),(470,0),(471,0),(482,219),(483,219),(492,219),(493,219),(494,219),(495,219),(496,219),(497,219),(498,219),(499,219),(500,219),(501,219)]
private theorem check398 : rowOK problem index 398 24 f398 = true := by decide +kernel
theorem excludes398 {ids : List Nat} (sol : ids∈fullSolutions problem) : 398 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 398 24 f398 check398 sol

private def f403 : List (Nat × Nat) := [(34,21),(35,21),(80,39),(81,39),(122,63),(123,63),(158,71),(159,71),(192,81),(193,81),(224,89),(225,89),(254,99),(255,99),(282,109),(283,109),(308,119),(309,119),(332,129),(333,129),(398,0),(399,0),(418,217),(419,217),(436,217),(437,217),(452,217),(453,217),(466,217),(467,217),(468,217),(469,217),(470,0),(471,0),(472,217),(473,217),(474,217),(475,217),(476,217),(477,217),(478,217),(479,217)]
private theorem check403 : rowOK problem index 403 22 f403 = true := by decide +kernel
theorem excludes403 {ids : List Nat} (sol : ids∈fullSolutions problem) : 403 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 403 22 f403 check403 sol

private def f412 : List (Nat × Nat) := [(40,21),(41,23),(86,39),(87,43),(128,63),(129,65),(164,71),(165,75),(198,81),(199,85),(230,89),(231,93),(260,99),(261,103),(288,109),(289,111),(314,119),(315,121),(338,129),(339,131),(404,217),(405,219),(424,0),(425,0),(442,227),(443,227),(458,227),(459,227),(472,227),(473,227),(484,227),(485,227),(494,227),(495,227),(502,227),(503,227),(504,227),(505,227),(506,227),(507,227),(508,227),(509,227)]
private theorem check412 : rowOK problem index 412 25 f412 = true := by decide +kernel
theorem excludes412 {ids : List Nat} (sol : ids∈fullSolutions problem) : 412 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 412 25 f412 check412 sol

private def f424 : List (Nat × Nat) := [(44,21),(45,21),(90,39),(91,39),(132,63),(133,63),(168,71),(169,71),(202,81),(203,81),(234,89),(235,89),(264,99),(265,99),(292,109),(293,109),(318,119),(319,119),(342,129),(343,129),(408,217),(409,217),(428,0),(429,0),(446,229),(447,229),(462,229),(463,229),(476,229),(477,229),(488,229),(489,229),(498,229),(499,229),(506,0),(507,0),(512,229),(513,229),(516,229),(517,229),(518,229),(519,229)]
private theorem check424 : rowOK problem index 424 27 f424 = true := by decide +kernel
theorem excludes424 {ids : List Nat} (sol : ids∈fullSolutions problem) : 424 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 424 27 f424 check424 sol

private def f429 : List (Nat × Nat) := [(40,21),(41,21),(86,39),(87,39),(128,63),(129,63),(164,71),(165,71),(198,81),(199,81),(230,89),(231,89),(260,99),(261,99),(288,109),(289,109),(314,119),(315,119),(338,129),(339,129),(404,217),(405,217),(424,0),(425,0),(442,227),(443,227),(458,227),(459,227),(472,227),(473,227),(484,227),(485,227),(494,227),(495,227),(502,227),(503,227),(504,227),(505,227),(506,0),(507,0),(508,227),(509,227)]
private theorem check429 : rowOK problem index 429 25 f429 = true := by decide +kernel
theorem excludes429 {ids : List Nat} (sol : ids∈fullSolutions problem) : 429 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 429 25 f429 check429 sol

private def f432 : List (Nat × Nat) := [(42,21),(43,23),(88,39),(89,43),(130,63),(131,65),(166,71),(167,75),(200,81),(201,85),(232,89),(233,93),(262,99),(263,103),(290,109),(291,111),(316,119),(317,121),(340,129),(341,131),(406,217),(407,219),(426,227),(427,229),(444,0),(445,0),(460,237),(461,237),(474,237),(475,237),(486,237),(487,237),(496,237),(497,237),(504,237),(505,237),(510,237),(511,237),(512,237),(513,237),(514,237),(515,237)]
private theorem check432 : rowOK problem index 432 26 f432 = true := by decide +kernel
theorem excludes432 {ids : List Nat} (sol : ids∈fullSolutions problem) : 432 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 432 26 f432 check432 sol

private def f444 : List (Nat × Nat) := [(46,21),(47,21),(92,39),(93,39),(134,63),(135,63),(170,71),(171,71),(204,81),(205,81),(236,89),(237,89),(266,99),(267,99),(294,109),(295,109),(320,119),(321,119),(344,129),(345,129),(410,217),(411,217),(430,227),(431,227),(448,0),(449,0),(464,239),(465,239),(478,239),(479,239),(490,239),(491,239),(500,239),(501,239),(508,239),(509,239),(514,0),(515,0),(518,239),(519,239),(520,239),(521,239)]
private theorem check444 : rowOK problem index 444 28 f444 = true := by decide +kernel
theorem excludes444 {ids : List Nat} (sol : ids∈fullSolutions problem) : 444 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 444 28 f444 check444 sol

private def f449 : List (Nat × Nat) := [(42,21),(43,21),(88,39),(89,39),(130,63),(131,63),(166,71),(167,71),(200,81),(201,81),(232,89),(233,89),(262,99),(263,99),(290,109),(291,109),(316,119),(317,119),(340,129),(341,129),(406,217),(407,217),(426,227),(427,227),(444,0),(445,0),(460,237),(461,237),(474,237),(475,237),(486,237),(487,237),(496,237),(497,237),(504,237),(505,237),(510,237),(511,237),(512,237),(513,237),(514,0),(515,0)]
private theorem check449 : rowOK problem index 449 26 f449 = true := by decide +kernel
theorem excludes449 {ids : List Nat} (sol : ids∈fullSolutions problem) : 449 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 449 26 f449 check449 sol

private def f450 : List (Nat × Nat) := [(52,29),(53,33),(96,51),(97,55),(388,207),(389,209)]
private theorem check450 : rowOK problem index 450 17 f450 = true := by decide +kernel
theorem excludes450 {ids : List Nat} (sol : ids∈fullSolutions problem) : 450 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 450 17 f450 check450 sol

private def f454 : List (Nat × Nat) := [(52,29),(53,29),(96,51),(97,51),(388,207),(389,207)]
private theorem check454 : rowOK problem index 454 17 f454 = true := by decide +kernel
theorem excludes454 {ids : List Nat} (sol : ids∈fullSolutions problem) : 454 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 454 17 f454 check454 sol

private def f466 : List (Nat × Nat) := [(26,21),(27,23),(72,39),(73,43),(114,63),(115,65),(150,71),(151,75),(184,81),(185,85),(216,89),(217,93),(246,99),(247,103),(274,109),(275,111),(300,119),(301,121),(324,129),(325,131),(390,217),(391,219),(392,227),(393,229),(394,237),(395,239),(396,243),(397,247),(398,0),(399,0),(400,253),(401,253),(402,219),(403,217),(404,253),(405,253),(406,253),(407,253),(408,253),(409,253),(410,253),(411,253)]
private theorem check466 : rowOK problem index 466 18 f466 = true := by decide +kernel
theorem excludes466 {ids : List Nat} (sol : ids∈fullSolutions problem) : 466 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 466 18 f466 check466 sol

private def f470 : List (Nat × Nat) := [(26,21),(27,21),(72,39),(73,39),(114,63),(115,63),(150,71),(151,71),(184,81),(185,81),(216,89),(217,89),(246,99),(247,99),(274,109),(275,109),(300,119),(301,119),(324,129),(325,129),(390,217),(391,217),(392,227),(393,227),(394,237),(395,237),(396,243),(397,243),(398,0),(399,0),(400,253),(401,253),(402,0),(403,0),(404,253),(405,253),(406,253),(407,253),(408,253),(409,253),(410,253),(411,253)]
private theorem check470 : rowOK problem index 470 18 f470 = true := by decide +kernel
theorem excludes470 {ids : List Nat} (sol : ids∈fullSolutions problem) : 470 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 470 18 f470 check470 sol

private def f480 : List (Nat × Nat) := [(52,33),(53,29),(96,55),(97,51),(388,209),(389,207)]
private theorem check480 : rowOK problem index 480 17 f480 = true := by decide +kernel
theorem excludes480 {ids : List Nat} (sol : ids∈fullSolutions problem) : 480 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 480 17 f480 check480 sol

private def f492 : List (Nat × Nat) := [(26,23),(27,21),(72,43),(73,39),(114,65),(115,63),(150,75),(151,71),(184,85),(185,81),(216,93),(217,89),(246,103),(247,99),(274,111),(275,109),(300,121),(301,119),(324,131),(325,129),(390,219),(391,217),(392,229),(393,227),(394,239),(395,237),(396,247),(397,243),(398,219),(399,217),(400,265),(401,263),(402,0),(403,0),(404,273),(405,273),(406,273),(407,273),(408,273),(409,273),(410,273),(411,273)]
private theorem check492 : rowOK problem index 492 18 f492 = true := by decide +kernel
theorem excludes492 {ids : List Nat} (sol : ids∈fullSolutions problem) : 492 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 492 18 f492 check492 sol

private def f502 : List (Nat × Nat) := [(28,21),(29,23),(74,39),(75,43),(116,63),(117,65),(152,71),(153,75),(186,81),(187,85),(218,89),(219,93),(248,99),(249,103),(276,109),(277,111),(302,119),(303,121),(326,129),(327,131),(392,217),(393,219),(412,227),(413,229),(414,237),(415,239),(416,243),(417,247),(418,253),(419,257),(420,263),(421,265),(422,273),(423,275),(424,0),(425,0),(426,283),(427,283),(428,229),(429,227),(430,283),(431,283)]
private theorem check502 : rowOK problem index 502 19 f502 = true := by decide +kernel
theorem excludes502 {ids : List Nat} (sol : ids∈fullSolutions problem) : 502 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 502 19 f502 check502 sol

private def f506 : List (Nat × Nat) := [(28,21),(29,21),(74,39),(75,39),(116,63),(117,63),(152,71),(153,71),(186,81),(187,81),(218,89),(219,89),(248,99),(249,99),(276,109),(277,109),(302,119),(303,119),(326,129),(327,129),(392,217),(393,217),(412,227),(413,227),(414,237),(415,237),(416,243),(417,243),(418,253),(419,253),(420,263),(421,263),(422,273),(423,273),(424,0),(425,0),(426,283),(427,283),(428,0),(429,0),(430,283),(431,283)]
private theorem check506 : rowOK problem index 506 19 f506 = true := by decide +kernel
theorem excludes506 {ids : List Nat} (sol : ids∈fullSolutions problem) : 506 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 506 19 f506 check506 sol

private def f510 : List (Nat × Nat) := [(30,21),(31,23),(76,39),(77,43),(118,63),(119,65),(154,71),(155,75),(188,81),(189,85),(220,89),(221,93),(250,99),(251,103),(278,109),(279,111),(304,119),(305,121),(328,129),(329,131),(394,217),(395,219),(414,227),(415,229),(432,237),(433,239),(434,243),(435,247),(436,253),(437,257),(438,263),(439,265),(440,273),(441,275),(442,283),(443,287),(444,0),(445,0),(446,293),(447,293),(448,239),(449,237)]
private theorem check510 : rowOK problem index 510 20 f510 = true := by decide +kernel
theorem excludes510 {ids : List Nat} (sol : ids∈fullSolutions problem) : 510 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 510 20 f510 check510 sol

private def f514 : List (Nat × Nat) := [(30,21),(31,21),(76,39),(77,39),(118,63),(119,63),(154,71),(155,71),(188,81),(189,81),(220,89),(221,89),(250,99),(251,99),(278,109),(279,109),(304,119),(305,119),(328,129),(329,129),(394,217),(395,217),(414,227),(415,227),(432,237),(433,237),(434,243),(435,243),(436,253),(437,253),(438,263),(439,263),(440,273),(441,273),(442,283),(443,283),(444,0),(445,0),(446,293),(447,293),(448,0),(449,0)]
private theorem check514 : rowOK problem index 514 20 f514 = true := by decide +kernel
theorem excludes514 {ids : List Nat} (sol : ids∈fullSolutions problem) : 514 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 514 20 f514 check514 sol

private def f516 : List (Nat × Nat) := [(28,23),(29,21),(74,43),(75,39),(116,65),(117,63),(152,75),(153,71),(186,85),(187,81),(218,93),(219,89),(248,103),(249,99),(276,111),(277,109),(302,121),(303,119),(326,131),(327,129),(392,219),(393,217),(412,229),(413,227),(414,239),(415,237),(416,247),(417,243),(418,257),(419,253),(420,265),(421,263),(422,275),(423,273),(424,229),(425,227),(426,297),(427,293),(428,0),(429,0),(430,303),(431,303)]
private theorem check516 : rowOK problem index 516 19 f516 = true := by decide +kernel
theorem excludes516 {ids : List Nat} (sol : ids∈fullSolutions problem) : 516 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 516 19 f516 check516 sol

private def f520 : List (Nat × Nat) := [(30,23),(31,21),(76,43),(77,39),(118,65),(119,63),(154,75),(155,71),(188,85),(189,81),(220,93),(221,89),(250,103),(251,99),(278,111),(279,109),(304,121),(305,119),(328,131),(329,129),(394,219),(395,217),(414,229),(415,227),(432,239),(433,237),(434,247),(435,243),(436,257),(437,253),(438,265),(439,263),(440,275),(441,273),(442,287),(443,283),(444,239),(445,237),(446,305),(447,303),(448,0),(449,0)]
private theorem check520 : rowOK problem index 520 20 f520 = true := by decide +kernel
theorem excludes520 {ids : List Nat} (sol : ids∈fullSolutions problem) : 520 ∉ ids :=
  row_excludes cleanOptions good_p0_5 index indexed 520 20 f520 check520 sol

def options : List Nat := [6,16,19,48,54,58,66,68,78,82,94,98,102,113,136,144,146,156,160,172,182,206,208,238,268,270,280,284,296,306,310,322,388,390,398,403,412,424,429,432,444,449,450,454,466,470,480,492,502,506,510,514,516,520]

theorem excluded {ids : List Nat} (sol : ids∈fullSolutions problem) :
    ∀ i ∈ options, i ∉ ids := by
  unfold options
  apply excludes_cons (excludes6 sol)
  apply excludes_cons (excludes16 sol)
  apply excludes_cons (excludes19 sol)
  apply excludes_cons (excludes48 sol)
  apply excludes_cons (excludes54 sol)
  apply excludes_cons (excludes58 sol)
  apply excludes_cons (excludes66 sol)
  apply excludes_cons (excludes68 sol)
  apply excludes_cons (excludes78 sol)
  apply excludes_cons (excludes82 sol)
  apply excludes_cons (excludes94 sol)
  apply excludes_cons (excludes98 sol)
  apply excludes_cons (excludes102 sol)
  apply excludes_cons (excludes113 sol)
  apply excludes_cons (excludes136 sol)
  apply excludes_cons (excludes144 sol)
  apply excludes_cons (excludes146 sol)
  apply excludes_cons (excludes156 sol)
  apply excludes_cons (excludes160 sol)
  apply excludes_cons (excludes172 sol)
  apply excludes_cons (excludes182 sol)
  apply excludes_cons (excludes206 sol)
  apply excludes_cons (excludes208 sol)
  apply excludes_cons (excludes238 sol)
  apply excludes_cons (excludes268 sol)
  apply excludes_cons (excludes270 sol)
  apply excludes_cons (excludes280 sol)
  apply excludes_cons (excludes284 sol)
  apply excludes_cons (excludes296 sol)
  apply excludes_cons (excludes306 sol)
  apply excludes_cons (excludes310 sol)
  apply excludes_cons (excludes322 sol)
  apply excludes_cons (excludes388 sol)
  apply excludes_cons (excludes390 sol)
  apply excludes_cons (excludes398 sol)
  apply excludes_cons (excludes403 sol)
  apply excludes_cons (excludes412 sol)
  apply excludes_cons (excludes424 sol)
  apply excludes_cons (excludes429 sol)
  apply excludes_cons (excludes432 sol)
  apply excludes_cons (excludes444 sol)
  apply excludes_cons (excludes449 sol)
  apply excludes_cons (excludes450 sol)
  apply excludes_cons (excludes454 sol)
  apply excludes_cons (excludes466 sol)
  apply excludes_cons (excludes470 sol)
  apply excludes_cons (excludes480 sol)
  apply excludes_cons (excludes492 sol)
  apply excludes_cons (excludes502 sol)
  apply excludes_cons (excludes506 sol)
  apply excludes_cons (excludes510 sol)
  apply excludes_cons (excludes514 sol)
  apply excludes_cons (excludes516 sol)
  apply excludes_cons (excludes520 sol)
  simp

#print axioms excluded
end Census.DeadOptions.P05
