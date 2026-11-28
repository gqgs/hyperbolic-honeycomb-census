import DeadOptions
import trivial_search_p2_5

namespace Census.DeadOptions.P25
open TrivialMask TrivialChain.p2_5
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def f12 : List (Nat × Nat) := [(16,0),(17,0),(44,19),(45,19),(130,19),(131,19),(132,19),(133,19),(134,19),(135,19),(136,19),(137,19),(138,19),(139,19),(140,19),(141,19),(142,19),(143,19),(144,19),(145,19),(146,19),(147,19),(148,19),(149,19),(150,19),(151,19),(152,19),(153,19),(154,19),(155,19)]
private theorem check12 : rowOK problem index 12 7 f12 = true := by decide +kernel
theorem excludes12 {ids : List Nat} (sol : ids∈fullSolutions problem) : 12 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 12 7 f12 check12 sol

private def f16 : List (Nat × Nat) := [(18,0),(19,0),(46,21),(47,21),(132,0),(133,0),(156,21),(157,21),(158,21),(159,21),(160,21),(161,21),(162,21),(163,21),(164,21),(165,21),(166,21),(167,21),(168,21),(169,21),(170,21),(171,21),(172,21),(173,21),(174,21),(175,21),(176,21),(177,21),(178,21),(179,21)]
private theorem check16 : rowOK problem index 16 8 f16 = true := by decide +kernel
theorem excludes16 {ids : List Nat} (sol : ids∈fullSolutions problem) : 16 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 16 8 f16 check16 sol

private def f19 : List (Nat × Nat) := [(16,0),(17,0),(44,19),(45,19),(130,19),(131,19),(132,0),(133,0),(134,19),(135,19),(136,19),(137,19),(138,19),(139,19),(140,19),(141,19),(142,19),(143,19),(144,19),(145,19),(146,19),(147,19),(148,19),(149,19),(150,19),(151,19),(152,19),(153,19),(154,19),(155,19)]
private theorem check19 : rowOK problem index 19 7 f19 = true := by decide +kernel
theorem excludes19 {ids : List Nat} (sol : ids∈fullSolutions problem) : 19 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 19 7 f19 check19 sol

private def f42 : List (Nat × Nat) := [(20,19),(21,21),(48,0),(49,0),(134,29),(135,29),(158,29),(159,29),(180,29),(181,29),(182,29),(183,29),(184,29),(185,29),(186,29),(187,29),(188,29),(189,29),(190,29),(191,29),(192,29),(193,29),(194,29),(195,29),(196,29),(197,29),(198,29),(199,29),(200,29),(201,29)]
private theorem check42 : rowOK problem index 42 9 f42 = true := by decide +kernel
theorem excludes42 {ids : List Nat} (sol : ids∈fullSolutions problem) : 42 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 42 9 f42 check42 sol

private def f48 : List (Nat × Nat) := [(22,19),(23,19),(50,0),(51,0),(136,31),(137,31),(160,31),(161,31),(182,0),(183,0),(202,31),(203,31),(204,31),(205,31),(206,31),(207,31),(208,31),(209,31),(210,31),(211,31),(212,31),(213,31),(214,31),(215,31),(216,31),(217,31),(218,31),(219,31),(220,31),(221,31)]
private theorem check48 : rowOK problem index 48 10 f48 = true := by decide +kernel
theorem excludes48 {ids : List Nat} (sol : ids∈fullSolutions problem) : 48 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 48 10 f48 check48 sol

private def f51 : List (Nat × Nat) := [(20,19),(21,19),(48,0),(49,0),(134,29),(135,29),(158,29),(159,29),(180,29),(181,29),(182,0),(183,0),(184,29),(185,29),(186,29),(187,29),(188,29),(189,29),(190,29),(191,29),(192,29),(193,29),(194,29),(195,29),(196,29),(197,29),(198,29),(199,29),(200,29),(201,29)]
private theorem check51 : rowOK problem index 51 9 f51 = true := by decide +kernel
theorem excludes51 {ids : List Nat} (sol : ids∈fullSolutions problem) : 51 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 51 9 f51 check51 sol

private def f70 : List (Nat × Nat) := [(72,0),(73,0),(88,37),(89,37),(90,37),(91,37),(92,37),(93,37),(94,37),(95,37),(96,37),(97,37),(98,37),(99,37),(100,37),(101,37),(102,37),(103,37)]
private theorem check70 : rowOK problem index 70 4 f70 = true := by decide +kernel
theorem excludes70 {ids : List Nat} (sol : ids∈fullSolutions problem) : 70 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 70 4 f70 check70 sol

private def f72 : List (Nat × Nat) := [(78,0),(79,0),(94,0),(95,0),(108,41),(109,41),(120,41),(121,41),(222,41),(223,41),(224,41),(225,41),(226,41),(227,41),(228,41),(229,41),(230,41),(231,41)]
private theorem check72 : rowOK problem index 72 11 f72 = true := by decide +kernel
theorem excludes72 {ids : List Nat} (sol : ids∈fullSolutions problem) : 72 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 72 11 f72 check72 sol

private def f79 : List (Nat × Nat) := [(72,0),(73,0),(88,37),(89,37),(90,37),(91,37),(92,37),(93,37),(94,0),(95,0),(96,37),(97,37),(98,37),(99,37),(100,37),(101,37),(102,37),(103,37)]
private theorem check79 : rowOK problem index 79 4 f79 = true := by decide +kernel
theorem excludes79 {ids : List Nat} (sol : ids∈fullSolutions problem) : 79 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 79 4 f79 check79 sol

private def f88 : List (Nat × Nat) := [(70,37),(71,41),(72,0),(73,0),(74,49),(75,49),(76,49),(77,49),(78,41),(79,37),(80,49),(81,49),(82,49),(83,49),(84,49),(85,49),(86,49),(87,49)]
private theorem check88 : rowOK problem index 88 3 f88 = true := by decide +kernel
theorem excludes88 {ids : List Nat} (sol : ids∈fullSolutions problem) : 88 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 88 3 f88 check88 sol

private def f94 : List (Nat × Nat) := [(70,37),(71,37),(72,0),(73,0),(74,49),(75,49),(76,49),(77,49),(78,0),(79,0),(80,49),(81,49),(82,49),(83,49),(84,49),(85,49),(86,49),(87,49)]
private theorem check94 : rowOK problem index 94 3 f94 = true := by decide +kernel
theorem excludes94 {ids : List Nat} (sol : ids∈fullSolutions problem) : 94 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 94 3 f94 check94 sol

private def f104 : List (Nat × Nat) := [(76,37),(77,41),(92,49),(93,53),(106,0),(107,0),(118,61),(119,61),(120,61),(121,61),(122,61),(123,61),(124,61),(125,61),(126,61),(127,61),(128,61),(129,61)]
private theorem check104 : rowOK problem index 104 6 f104 = true := by decide +kernel
theorem excludes104 {ids : List Nat} (sol : ids∈fullSolutions problem) : 104 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 104 6 f104 check104 sol

private def f106 : List (Nat × Nat) := [(24,19),(25,19),(52,29),(53,29),(138,65),(139,65),(162,65),(163,65),(184,65),(185,65),(204,65),(205,65),(232,65),(233,65),(234,65),(235,65),(236,65),(237,65),(238,65),(239,65),(240,65),(241,65),(242,65),(243,65),(244,65),(245,65),(246,65),(247,65),(248,65),(249,65)]
private theorem check106 : rowOK problem index 106 12 f106 = true := by decide +kernel
theorem excludes106 {ids : List Nat} (sol : ids∈fullSolutions problem) : 106 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 106 12 f106 check106 sol

private def f118 : List (Nat × Nat) := [(74,37),(75,41),(90,49),(91,53),(104,61),(105,65),(106,0),(107,0),(108,73),(109,73),(110,73),(111,73),(112,73),(113,73),(114,73),(115,73),(116,73),(117,73)]
private theorem check118 : rowOK problem index 118 5 f118 = true := by decide +kernel
theorem excludes118 {ids : List Nat} (sol : ids∈fullSolutions problem) : 118 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 118 5 f118 check118 sol

private def f130 : List (Nat × Nat) := [(12,19),(13,21),(14,29),(15,31),(16,0),(17,0),(18,21),(19,19),(20,81),(21,81),(22,81),(23,81),(24,81),(25,81),(26,81),(27,81),(28,81),(29,81),(30,81),(31,81),(32,81),(33,81),(34,81),(35,81),(36,81),(37,81),(38,81),(39,81),(40,81),(41,81)]
private theorem check130 : rowOK problem index 130 1 f130 = true := by decide +kernel
theorem excludes130 {ids : List Nat} (sol : ids∈fullSolutions problem) : 130 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 130 1 f130 check130 sol

private def f132 : List (Nat × Nat) := [(12,19),(13,19),(14,29),(15,29),(16,0),(17,0),(18,0),(19,0),(20,81),(21,81),(22,81),(23,81),(24,81),(25,81),(26,81),(27,81),(28,81),(29,81),(30,81),(31,81),(32,81),(33,81),(34,81),(35,81),(36,81),(37,81),(38,81),(39,81),(40,81),(41,81)]
private theorem check132 : rowOK problem index 132 1 f132 = true := by decide +kernel
theorem excludes132 {ids : List Nat} (sol : ids∈fullSolutions problem) : 132 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 132 1 f132 check132 sol

private def f156 : List (Nat × Nat) := [(12,21),(13,19),(14,31),(15,29),(16,21),(17,19),(18,0),(19,0),(20,91),(21,91),(22,91),(23,91),(24,91),(25,91),(26,91),(27,91),(28,91),(29,91),(30,91),(31,91),(32,91),(33,91),(34,91),(35,91),(36,91),(37,91),(38,91),(39,91),(40,91),(41,91)]
private theorem check156 : rowOK problem index 156 1 f156 = true := by decide +kernel
theorem excludes156 {ids : List Nat} (sol : ids∈fullSolutions problem) : 156 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 156 1 f156 check156 sol

private def f180 : List (Nat × Nat) := [(14,19),(15,21),(42,29),(43,31),(44,81),(45,85),(46,91),(47,95),(48,0),(49,0),(50,31),(51,29),(52,101),(53,101),(54,101),(55,101),(56,101),(57,101),(58,101),(59,101),(60,101),(61,101),(62,101),(63,101),(64,101),(65,101),(66,101),(67,101),(68,101),(69,101)]
private theorem check180 : rowOK problem index 180 2 f180 = true := by decide +kernel
theorem excludes180 {ids : List Nat} (sol : ids∈fullSolutions problem) : 180 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 180 2 f180 check180 sol

private def f182 : List (Nat × Nat) := [(14,19),(15,19),(42,29),(43,29),(44,81),(45,81),(46,91),(47,91),(48,0),(49,0),(50,0),(51,0),(52,101),(53,101),(54,101),(55,101),(56,101),(57,101),(58,101),(59,101),(60,101),(61,101),(62,101),(63,101),(64,101),(65,101),(66,101),(67,101),(68,101),(69,101)]
private theorem check182 : rowOK problem index 182 2 f182 = true := by decide +kernel
theorem excludes182 {ids : List Nat} (sol : ids∈fullSolutions problem) : 182 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 182 2 f182 check182 sol

private def f202 : List (Nat × Nat) := [(14,21),(15,19),(42,31),(43,29),(44,85),(45,81),(46,95),(47,91),(48,31),(49,29),(50,0),(51,0),(52,111),(53,111),(54,111),(55,111),(56,111),(57,111),(58,111),(59,111),(60,111),(61,111),(62,111),(63,111),(64,111),(65,111),(66,111),(67,111),(68,111),(69,111)]
private theorem check202 : rowOK problem index 202 2 f202 = true := by decide +kernel
theorem excludes202 {ids : List Nat} (sol : ids∈fullSolutions problem) : 202 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 202 2 f202 check202 sol

private def f222 : List (Nat × Nat) := [(70,41),(71,37),(72,41),(73,37),(74,65),(75,61),(76,77),(77,73),(78,0),(79,0),(80,121),(81,121),(82,121),(83,121),(84,121),(85,121),(86,121),(87,121)]
private theorem check222 : rowOK problem index 222 3 f222 = true := by decide +kernel
theorem excludes222 {ids : List Nat} (sol : ids∈fullSolutions problem) : 222 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 222 3 f222 check222 sol

private def f232 : List (Nat × Nat) := [(74,41),(75,37),(90,53),(91,49),(104,65),(105,61),(106,65),(107,61),(108,123),(109,121),(110,133),(111,133),(112,133),(113,133),(114,133),(115,133),(116,133),(117,133)]
private theorem check232 : rowOK problem index 232 5 f232 = true := by decide +kernel
theorem excludes232 {ids : List Nat} (sol : ids∈fullSolutions problem) : 232 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 232 5 f232 check232 sol

private def f272 : List (Nat × Nat) := [(84,37),(85,41),(100,49),(101,53),(114,61),(115,65),(126,73),(127,77),(228,121),(229,123),(276,0),(277,0),(298,203),(299,203),(328,203),(329,203),(330,203),(331,203)]
private theorem check272 : rowOK problem index 272 22 f272 = true := by decide +kernel
theorem excludes272 {ids : List Nat} (sol : ids∈fullSolutions problem) : 272 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 272 22 f272 check272 sol

private def f276 : List (Nat × Nat) := [(32,19),(33,19),(60,29),(61,29),(146,81),(147,81),(170,91),(171,91),(192,101),(193,101),(212,111),(213,111),(240,133),(241,133),(286,205),(287,205),(306,205),(307,205),(318,205),(319,205),(332,205),(333,205),(334,205),(335,205),(336,205),(337,205),(338,205),(339,205),(340,205),(341,205)]
private theorem check276 : rowOK problem index 276 23 f276 = true := by decide +kernel
theorem excludes276 {ids : List Nat} (sol : ids∈fullSolutions problem) : 276 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 276 23 f276 check276 sol

private def f280 : List (Nat × Nat) := [(34,19),(35,21),(62,29),(63,31),(148,81),(149,85),(172,91),(173,95),(194,101),(195,105),(214,111),(215,115),(242,133),(243,135),(288,0),(289,0),(308,213),(309,213),(320,213),(321,213),(334,213),(335,213),(342,213),(343,213),(344,213),(345,213),(346,213),(347,213),(348,213),(349,213)]
private theorem check280 : rowOK problem index 280 24 f280 = true := by decide +kernel
theorem excludes280 {ids : List Nat} (sol : ids∈fullSolutions problem) : 280 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 280 24 f280 check280 sol

private def f288 : List (Nat × Nat) := [(36,19),(37,19),(64,29),(65,29),(150,81),(151,81),(174,91),(175,91),(196,101),(197,101),(216,111),(217,111),(244,133),(245,133),(290,0),(291,0),(310,215),(311,215),(322,215),(323,215),(336,215),(337,215),(344,0),(345,0),(352,215),(353,215),(354,215),(355,215),(356,215),(357,215)]
private theorem check288 : rowOK problem index 288 26 f288 = true := by decide +kernel
theorem excludes288 {ids : List Nat} (sol : ids∈fullSolutions problem) : 288 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 288 26 f288 check288 sol

private def f291 : List (Nat × Nat) := [(34,19),(35,19),(62,29),(63,29),(148,81),(149,81),(172,91),(173,91),(194,101),(195,101),(214,111),(215,111),(242,133),(243,133),(288,0),(289,0),(308,213),(309,213),(320,213),(321,213),(334,213),(335,213),(342,213),(343,213),(344,0),(345,0),(346,213),(347,213),(348,213),(349,213)]
private theorem check291 : rowOK problem index 291 24 f291 = true := by decide +kernel
theorem excludes291 {ids : List Nat} (sol : ids∈fullSolutions problem) : 291 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 291 24 f291 check291 sol

private def f296 : List (Nat × Nat) := [(86,37),(87,41),(102,49),(103,53),(116,61),(117,65),(128,73),(129,77),(230,121),(231,123),(278,203),(279,205),(300,0),(301,0),(330,225),(331,225),(350,225),(351,225)]
private theorem check296 : rowOK problem index 296 25 f296 = true := by decide +kernel
theorem excludes296 {ids : List Nat} (sol : ids∈fullSolutions problem) : 296 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 296 25 f296 check296 sol

private def f300 : List (Nat × Nat) := [(38,19),(39,19),(66,29),(67,29),(152,81),(153,81),(176,91),(177,91),(198,101),(199,101),(218,111),(219,111),(246,133),(247,133),(292,213),(293,213),(312,227),(313,227),(324,227),(325,227),(338,227),(339,227),(346,227),(347,227),(354,227),(355,227),(358,227),(359,227),(360,227),(361,227)]
private theorem check300 : rowOK problem index 300 27 f300 = true := by decide +kernel
theorem excludes300 {ids : List Nat} (sol : ids∈fullSolutions problem) : 300 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 300 27 f300 check300 sol

private def f302 : List (Nat × Nat) := [(30,19),(31,21),(58,29),(59,31),(144,81),(145,85),(168,91),(169,95),(190,101),(191,105),(210,111),(211,115),(238,133),(239,135),(284,213),(285,215),(304,0),(305,0),(316,233),(317,233),(318,233),(319,233),(320,233),(321,233),(322,233),(323,233),(324,233),(325,233),(326,233),(327,233)]
private theorem check302 : rowOK problem index 302 21 f302 = true := by decide +kernel
theorem excludes302 {ids : List Nat} (sol : ids∈fullSolutions problem) : 302 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 302 21 f302 check302 sol

private def f304 : List (Nat × Nat) := [(40,19),(41,19),(68,29),(69,29),(154,81),(155,81),(178,91),(179,91),(200,101),(201,101),(220,111),(221,111),(248,133),(249,133),(294,213),(295,213),(314,0),(315,0),(326,0),(327,0),(340,237),(341,237),(348,237),(349,237),(356,237),(357,237),(360,237),(361,237),(362,237),(363,237)]
private theorem check304 : rowOK problem index 304 28 f304 = true := by decide +kernel
theorem excludes304 {ids : List Nat} (sol : ids∈fullSolutions problem) : 304 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 304 28 f304 check304 sol

private def f315 : List (Nat × Nat) := [(30,19),(31,19),(58,29),(59,29),(144,81),(145,81),(168,91),(169,91),(190,101),(191,101),(210,111),(211,111),(238,133),(239,133),(284,213),(285,213),(304,0),(305,0),(316,233),(317,233),(318,233),(319,233),(320,233),(321,233),(322,233),(323,233),(324,233),(325,233),(326,0),(327,0)]
private theorem check315 : rowOK problem index 315 21 f315 = true := by decide +kernel
theorem excludes315 {ids : List Nat} (sol : ids∈fullSolutions problem) : 315 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 315 21 f315 check315 sol

private def f316 : List (Nat × Nat) := [(28,19),(29,21),(56,29),(57,31),(142,81),(143,85),(166,91),(167,95),(188,101),(189,105),(208,111),(209,115),(236,133),(237,135),(282,213),(283,215),(302,233),(303,237),(304,0),(305,0),(306,243),(307,243),(308,243),(309,243),(310,243),(311,243),(312,243),(313,243),(314,237),(315,233)]
private theorem check316 : rowOK problem index 316 20 f316 = true := by decide +kernel
theorem excludes316 {ids : List Nat} (sol : ids∈fullSolutions problem) : 316 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 316 20 f316 check316 sol

private def f326 : List (Nat × Nat) := [(28,19),(29,19),(56,29),(57,29),(142,81),(143,81),(166,91),(167,91),(188,101),(189,101),(208,111),(209,111),(236,133),(237,133),(282,213),(283,213),(302,233),(303,233),(304,0),(305,0),(306,243),(307,243),(308,243),(309,243),(310,243),(311,243),(312,243),(313,243),(314,0),(315,0)]
private theorem check326 : rowOK problem index 326 20 f326 = true := by decide +kernel
theorem excludes326 {ids : List Nat} (sol : ids∈fullSolutions problem) : 326 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 326 20 f326 check326 sol

private def f328 : List (Nat × Nat) := [(80,37),(81,41),(96,49),(97,53),(110,61),(111,65),(122,73),(123,77),(224,121),(225,123),(272,203),(273,205),(274,225),(275,227),(276,0),(277,0),(278,251),(279,251)]
private theorem check328 : rowOK problem index 328 17 f328 = true := by decide +kernel
theorem excludes328 {ids : List Nat} (sol : ids∈fullSolutions problem) : 328 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 328 17 f328 check328 sol

private def f332 : List (Nat × Nat) := [(80,41),(81,37),(96,53),(97,49),(110,65),(111,61),(122,77),(123,73),(224,123),(225,121),(272,205),(273,203),(274,227),(275,225),(276,205),(277,203),(278,263),(279,263)]
private theorem check332 : rowOK problem index 332 17 f332 = true := by decide +kernel
theorem excludes332 {ids : List Nat} (sol : ids∈fullSolutions problem) : 332 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 332 17 f332 check332 sol

private def f342 : List (Nat × Nat) := [(26,19),(27,21),(54,29),(55,31),(140,81),(141,85),(164,91),(165,95),(186,101),(187,105),(206,111),(207,115),(234,133),(235,135),(280,213),(281,215),(282,233),(283,237),(284,243),(285,247),(286,263),(287,265),(288,0),(289,0),(290,215),(291,213),(292,273),(293,273),(294,273),(295,273)]
private theorem check342 : rowOK problem index 342 18 f342 = true := by decide +kernel
theorem excludes342 {ids : List Nat} (sol : ids∈fullSolutions problem) : 342 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 342 18 f342 check342 sol

private def f344 : List (Nat × Nat) := [(26,19),(27,19),(54,29),(55,29),(140,81),(141,81),(164,91),(165,91),(186,101),(187,101),(206,111),(207,111),(234,133),(235,133),(280,213),(281,213),(282,233),(283,233),(284,243),(285,243),(286,263),(287,263),(288,0),(289,0),(290,0),(291,0),(292,273),(293,273),(294,273),(295,273)]
private theorem check344 : rowOK problem index 344 18 f344 = true := by decide +kernel
theorem excludes344 {ids : List Nat} (sol : ids∈fullSolutions problem) : 344 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 344 18 f344 check344 sol

private def f350 : List (Nat × Nat) := [(82,37),(83,41),(98,49),(99,53),(112,61),(113,65),(124,73),(125,77),(226,121),(227,123),(274,203),(275,205),(296,225),(297,227),(298,251),(299,255),(300,0),(301,0)]
private theorem check350 : rowOK problem index 350 19 f350 = true := by decide +kernel
theorem excludes350 {ids : List Nat} (sol : ids∈fullSolutions problem) : 350 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 350 19 f350 check350 sol

private def f352 : List (Nat × Nat) := [(26,21),(27,19),(54,31),(55,29),(140,85),(141,81),(164,95),(165,91),(186,105),(187,101),(206,115),(207,111),(234,135),(235,133),(280,215),(281,213),(282,237),(283,233),(284,247),(285,243),(286,265),(287,263),(288,215),(289,213),(290,0),(291,0),(292,295),(293,295),(294,295),(295,295)]
private theorem check352 : rowOK problem index 352 18 f352 = true := by decide +kernel
theorem excludes352 {ids : List Nat} (sol : ids∈fullSolutions problem) : 352 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 352 18 f352 check352 sol

private def f358 : List (Nat × Nat) := [(82,41),(83,37),(98,53),(99,49),(112,65),(113,61),(124,77),(125,73),(226,123),(227,121),(274,205),(275,203),(296,227),(297,225),(298,255),(299,251),(300,227),(301,225)]
private theorem check358 : rowOK problem index 358 19 f358 = true := by decide +kernel
theorem excludes358 {ids : List Nat} (sol : ids∈fullSolutions problem) : 358 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 358 19 f358 check358 sol

private def f362 : List (Nat × Nat) := [(28,21),(29,19),(56,31),(57,29),(142,85),(143,81),(166,95),(167,91),(188,105),(189,101),(208,115),(209,111),(236,135),(237,133),(282,215),(283,213),(302,237),(303,233),(304,237),(305,233),(306,265),(307,263),(308,277),(309,273),(310,297),(311,295),(312,307),(313,305),(314,0),(315,0)]
private theorem check362 : rowOK problem index 362 20 f362 = true := by decide +kernel
theorem excludes362 {ids : List Nat} (sol : ids∈fullSolutions problem) : 362 ∉ ids :=
  row_excludes cleanOptions good_p2_5 index indexed 362 20 f362 check362 sol

def options : List Nat := [12,16,19,42,48,51,70,72,79,88,94,104,106,118,130,132,156,180,182,202,222,232,272,276,280,288,291,296,300,302,304,315,316,326,328,332,342,344,350,352,358,362]

theorem excluded {ids : List Nat} (sol : ids∈fullSolutions problem) :
    ∀ i ∈ options, i ∉ ids := by
  unfold options
  apply excludes_cons (excludes12 sol)
  apply excludes_cons (excludes16 sol)
  apply excludes_cons (excludes19 sol)
  apply excludes_cons (excludes42 sol)
  apply excludes_cons (excludes48 sol)
  apply excludes_cons (excludes51 sol)
  apply excludes_cons (excludes70 sol)
  apply excludes_cons (excludes72 sol)
  apply excludes_cons (excludes79 sol)
  apply excludes_cons (excludes88 sol)
  apply excludes_cons (excludes94 sol)
  apply excludes_cons (excludes104 sol)
  apply excludes_cons (excludes106 sol)
  apply excludes_cons (excludes118 sol)
  apply excludes_cons (excludes130 sol)
  apply excludes_cons (excludes132 sol)
  apply excludes_cons (excludes156 sol)
  apply excludes_cons (excludes180 sol)
  apply excludes_cons (excludes182 sol)
  apply excludes_cons (excludes202 sol)
  apply excludes_cons (excludes222 sol)
  apply excludes_cons (excludes232 sol)
  apply excludes_cons (excludes272 sol)
  apply excludes_cons (excludes276 sol)
  apply excludes_cons (excludes280 sol)
  apply excludes_cons (excludes288 sol)
  apply excludes_cons (excludes291 sol)
  apply excludes_cons (excludes296 sol)
  apply excludes_cons (excludes300 sol)
  apply excludes_cons (excludes302 sol)
  apply excludes_cons (excludes304 sol)
  apply excludes_cons (excludes315 sol)
  apply excludes_cons (excludes316 sol)
  apply excludes_cons (excludes326 sol)
  apply excludes_cons (excludes328 sol)
  apply excludes_cons (excludes332 sol)
  apply excludes_cons (excludes342 sol)
  apply excludes_cons (excludes344 sol)
  apply excludes_cons (excludes350 sol)
  apply excludes_cons (excludes352 sol)
  apply excludes_cons (excludes358 sol)
  apply excludes_cons (excludes362 sol)
  simp

#print axioms excluded
end Census.DeadOptions.P25
