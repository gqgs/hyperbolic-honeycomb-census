import DeadOptions
import trivial_search_p1_4

namespace Census.DeadOptions.P14
open TrivialMask TrivialChain.p1_4
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def f4 : List (Nat × Nat) := [(8,0),(9,0),(42,19),(43,19),(110,19),(111,19),(112,19),(113,19),(114,19),(115,19),(116,19),(117,19),(118,19),(119,19),(120,19),(121,19),(122,19),(123,19),(124,19),(125,19),(126,19),(127,19),(128,19),(129,19),(130,19),(131,19),(132,19),(133,19),(134,19),(135,19),(136,19),(137,19),(138,19),(139,19),(140,19),(141,19)]
private theorem check4 : rowOK problem index 4 7 f4 = true := by decide +kernel
theorem excludes4 {ids : List Nat} (sol : ids∈fullSolutions problem) : 4 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 4 7 f4 check4 sol

private def f8 : List (Nat × Nat) := [(10,0),(11,0),(44,21),(45,21),(112,0),(113,0),(142,21),(143,21),(144,21),(145,21),(146,21),(147,21),(148,21),(149,21),(150,21),(151,21),(152,21),(153,21),(154,21),(155,21),(156,21),(157,21),(158,21),(159,21),(160,21),(161,21),(162,21),(163,21),(164,21),(165,21),(166,21),(167,21),(168,21),(169,21),(170,21),(171,21)]
private theorem check8 : rowOK problem index 8 8 f8 = true := by decide +kernel
theorem excludes8 {ids : List Nat} (sol : ids∈fullSolutions problem) : 8 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 8 8 f8 check8 sol

private def f11 : List (Nat × Nat) := [(8,0),(9,0),(42,19),(43,19),(110,19),(111,19),(112,0),(113,0),(114,19),(115,19),(116,19),(117,19),(118,19),(119,19),(120,19),(121,19),(122,19),(123,19),(124,19),(125,19),(126,19),(127,19),(128,19),(129,19),(130,19),(131,19),(132,19),(133,19),(134,19),(135,19),(136,19),(137,19),(138,19),(139,19),(140,19),(141,19)]
private theorem check11 : rowOK problem index 11 7 f11 = true := by decide +kernel
theorem excludes11 {ids : List Nat} (sol : ids∈fullSolutions problem) : 11 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 11 7 f11 check11 sol

private def f40 : List (Nat × Nat) := [(12,19),(13,21),(46,0),(47,0),(114,29),(115,29),(144,29),(145,29),(172,29),(173,29),(174,29),(175,29),(176,29),(177,29),(178,29),(179,29),(180,29),(181,29),(182,29),(183,29),(184,29),(185,29),(186,29),(187,29),(188,29),(189,29),(190,29),(191,29),(192,29),(193,29),(194,29),(195,29),(196,29),(197,29),(198,29),(199,29)]
private theorem check40 : rowOK problem index 40 9 f40 = true := by decide +kernel
theorem excludes40 {ids : List Nat} (sol : ids∈fullSolutions problem) : 40 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 40 9 f40 check40 sol

private def f46 : List (Nat × Nat) := [(14,19),(15,19),(48,0),(49,0),(116,31),(117,31),(146,31),(147,31),(174,0),(175,0),(200,31),(201,31),(202,31),(203,31),(204,31),(205,31),(206,31),(207,31),(208,31),(209,31),(210,31),(211,31),(212,31),(213,31),(214,31),(215,31),(216,31),(217,31),(218,31),(219,31),(220,31),(221,31),(222,31),(223,31),(224,31),(225,31)]
private theorem check46 : rowOK problem index 46 10 f46 = true := by decide +kernel
theorem excludes46 {ids : List Nat} (sol : ids∈fullSolutions problem) : 46 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 46 10 f46 check46 sol

private def f49 : List (Nat × Nat) := [(12,19),(13,19),(46,0),(47,0),(114,29),(115,29),(144,29),(145,29),(172,29),(173,29),(174,0),(175,0),(176,29),(177,29),(178,29),(179,29),(180,29),(181,29),(182,29),(183,29),(184,29),(185,29),(186,29),(187,29),(188,29),(189,29),(190,29),(191,29),(192,29),(193,29),(194,29),(195,29),(196,29),(197,29),(198,29),(199,29)]
private theorem check49 : rowOK problem index 49 9 f49 = true := by decide +kernel
theorem excludes49 {ids : List Nat} (sol : ids∈fullSolutions problem) : 49 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 49 9 f49 check49 sol

private def f74 : List (Nat × Nat) := [(76,0),(77,0),(86,37),(87,37),(88,37),(89,37),(90,37),(91,37),(92,37),(93,37),(94,37),(95,37)]
private theorem check74 : rowOK problem index 74 4 f74 = true := by decide +kernel
theorem excludes74 {ids : List Nat} (sol : ids∈fullSolutions problem) : 74 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 74 4 f74 check74 sol

private def f76 : List (Nat × Nat) := [(16,19),(17,19),(50,29),(51,29),(118,41),(119,41),(148,41),(149,41),(176,41),(177,41),(202,41),(203,41),(226,41),(227,41),(228,41),(229,41),(230,41),(231,41),(232,41),(233,41),(234,41),(235,41),(236,41),(237,41),(238,41),(239,41),(240,41),(241,41),(242,41),(243,41),(244,41),(245,41),(246,41),(247,41),(248,41),(249,41)]
private theorem check76 : rowOK problem index 76 11 f76 = true := by decide +kernel
theorem excludes76 {ids : List Nat} (sol : ids∈fullSolutions problem) : 76 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 76 11 f76 check76 sol

private def f78 : List (Nat × Nat) := [(76,0),(77,0),(86,49),(87,53),(88,0),(89,0),(90,37),(91,37),(92,61),(93,61),(94,61),(95,61)]
private theorem check78 : rowOK problem index 78 4 f78 = true := by decide +kernel
theorem excludes78 {ids : List Nat} (sol : ids∈fullSolutions problem) : 78 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 78 4 f78 check78 sol

private def f80 : List (Nat × Nat) := [(76,0),(77,0),(86,49),(87,53),(88,37),(89,37),(90,0),(91,0),(92,73),(93,73),(94,73),(95,73)]
private theorem check80 : rowOK problem index 80 4 f80 = true := by decide +kernel
theorem excludes80 {ids : List Nat} (sol : ids∈fullSolutions problem) : 80 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 80 4 f80 check80 sol

private def f86 : List (Nat × Nat) := [(74,37),(75,41),(76,0),(77,0),(78,49),(79,49),(80,49),(81,49),(82,49),(83,49),(84,49),(85,49)]
private theorem check86 : rowOK problem index 86 3 f86 = true := by decide +kernel
theorem excludes86 {ids : List Nat} (sol : ids∈fullSolutions problem) : 86 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 86 3 f86 check86 sol

private def f88 : List (Nat × Nat) := [(74,37),(75,41),(76,0),(77,0),(78,0),(79,0),(80,37),(81,41),(82,61),(83,61),(84,61),(85,61)]
private theorem check88 : rowOK problem index 88 3 f88 = true := by decide +kernel
theorem excludes88 {ids : List Nat} (sol : ids∈fullSolutions problem) : 88 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 88 3 f88 check88 sol

private def f90 : List (Nat × Nat) := [(74,37),(75,41),(76,0),(77,0),(78,37),(79,41),(80,0),(81,0),(82,73),(83,73),(84,73),(85,73)]
private theorem check90 : rowOK problem index 90 3 f90 = true := by decide +kernel
theorem excludes90 {ids : List Nat} (sol : ids∈fullSolutions problem) : 90 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 90 3 f90 check90 sol

private def f96 : List (Nat × Nat) := [(80,37),(81,41),(90,49),(91,53),(98,0),(99,0),(104,61),(105,61),(106,61),(107,61),(108,61),(109,61)]
private theorem check96 : rowOK problem index 96 6 f96 = true := by decide +kernel
theorem excludes96 {ids : List Nat} (sol : ids∈fullSolutions problem) : 96 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 96 6 f96 check96 sol

private def f98 : List (Nat × Nat) := [(18,19),(19,19),(52,29),(53,29),(120,65),(121,65),(150,65),(151,65),(178,65),(179,65),(204,65),(205,65),(228,65),(229,65),(250,65),(251,65),(252,65),(253,65),(254,65),(255,65),(256,65),(257,65),(258,65),(259,65),(260,65),(261,65),(262,65),(263,65),(264,65),(265,65),(266,65),(267,65),(268,65),(269,65),(270,65),(271,65)]
private theorem check98 : rowOK problem index 98 12 f98 = true := by decide +kernel
theorem excludes98 {ids : List Nat} (sol : ids∈fullSolutions problem) : 98 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 98 12 f98 check98 sol

private def f104 : List (Nat × Nat) := [(78,37),(79,41),(88,49),(89,53),(96,61),(97,65),(98,0),(99,0),(100,73),(101,73),(102,73),(103,73)]
private theorem check104 : rowOK problem index 104 5 f104 = true := by decide +kernel
theorem excludes104 {ids : List Nat} (sol : ids∈fullSolutions problem) : 104 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 104 5 f104 check104 sol

private def f110 : List (Nat × Nat) := [(4,19),(5,21),(6,29),(7,31),(8,0),(9,0),(10,21),(11,19),(12,81),(13,81),(14,81),(15,81),(16,81),(17,81),(18,81),(19,81),(20,81),(21,81),(22,81),(23,81),(24,81),(25,81),(26,81),(27,81),(28,81),(29,81),(30,81),(31,81),(32,81),(33,81),(34,81),(35,81),(36,81),(37,81),(38,81),(39,81)]
private theorem check110 : rowOK problem index 110 1 f110 = true := by decide +kernel
theorem excludes110 {ids : List Nat} (sol : ids∈fullSolutions problem) : 110 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 110 1 f110 check110 sol

private def f112 : List (Nat × Nat) := [(4,19),(5,19),(6,29),(7,29),(8,0),(9,0),(10,0),(11,0),(12,81),(13,81),(14,81),(15,81),(16,81),(17,81),(18,81),(19,81),(20,81),(21,81),(22,81),(23,81),(24,81),(25,81),(26,81),(27,81),(28,81),(29,81),(30,81),(31,81),(32,81),(33,81),(34,81),(35,81),(36,81),(37,81),(38,81),(39,81)]
private theorem check112 : rowOK problem index 112 1 f112 = true := by decide +kernel
theorem excludes112 {ids : List Nat} (sol : ids∈fullSolutions problem) : 112 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 112 1 f112 check112 sol

private def f142 : List (Nat × Nat) := [(4,21),(5,19),(6,31),(7,29),(8,21),(9,19),(10,0),(11,0),(12,91),(13,91),(14,91),(15,91),(16,91),(17,91),(18,91),(19,91),(20,91),(21,91),(22,91),(23,91),(24,91),(25,91),(26,91),(27,91),(28,91),(29,91),(30,91),(31,91),(32,91),(33,91),(34,91),(35,91),(36,91),(37,91),(38,91),(39,91)]
private theorem check142 : rowOK problem index 142 1 f142 = true := by decide +kernel
theorem excludes142 {ids : List Nat} (sol : ids∈fullSolutions problem) : 142 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 142 1 f142 check142 sol

private def f172 : List (Nat × Nat) := [(6,19),(7,21),(40,29),(41,31),(42,81),(43,85),(44,91),(45,95),(46,0),(47,0),(48,31),(49,29),(50,101),(51,101),(52,101),(53,101),(54,101),(55,101),(56,101),(57,101),(58,101),(59,101),(60,101),(61,101),(62,101),(63,101),(64,101),(65,101),(66,101),(67,101),(68,101),(69,101),(70,101),(71,101),(72,101),(73,101)]
private theorem check172 : rowOK problem index 172 2 f172 = true := by decide +kernel
theorem excludes172 {ids : List Nat} (sol : ids∈fullSolutions problem) : 172 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 172 2 f172 check172 sol

private def f174 : List (Nat × Nat) := [(6,19),(7,19),(40,29),(41,29),(42,81),(43,81),(44,91),(45,91),(46,0),(47,0),(48,0),(49,0),(50,101),(51,101),(52,101),(53,101),(54,101),(55,101),(56,101),(57,101),(58,101),(59,101),(60,101),(61,101),(62,101),(63,101),(64,101),(65,101),(66,101),(67,101),(68,101),(69,101),(70,101),(71,101),(72,101),(73,101)]
private theorem check174 : rowOK problem index 174 2 f174 = true := by decide +kernel
theorem excludes174 {ids : List Nat} (sol : ids∈fullSolutions problem) : 174 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 174 2 f174 check174 sol

private def f200 : List (Nat × Nat) := [(6,21),(7,19),(40,31),(41,29),(42,85),(43,81),(44,95),(45,91),(46,31),(47,29),(48,0),(49,0),(50,111),(51,111),(52,111),(53,111),(54,111),(55,111),(56,111),(57,111),(58,111),(59,111),(60,111),(61,111),(62,111),(63,111),(64,111),(65,111),(66,111),(67,111),(68,111),(69,111),(70,111),(71,111),(72,111),(73,111)]
private theorem check200 : rowOK problem index 200 2 f200 = true := by decide +kernel
theorem excludes200 {ids : List Nat} (sol : ids∈fullSolutions problem) : 200 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 200 2 f200 check200 sol

private def f226 : List (Nat × Nat) := [(74,41),(75,37),(76,41),(77,37),(78,65),(79,61),(80,77),(81,73),(82,121),(83,121),(84,121),(85,121)]
private theorem check226 : rowOK problem index 226 3 f226 = true := by decide +kernel
theorem excludes226 {ids : List Nat} (sol : ids∈fullSolutions problem) : 226 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 226 3 f226 check226 sol

private def f250 : List (Nat × Nat) := [(78,41),(79,37),(88,53),(89,49),(96,65),(97,61),(98,65),(99,61),(100,131),(101,131),(102,131),(103,131)]
private theorem check250 : rowOK problem index 250 5 f250 = true := by decide +kernel
theorem excludes250 {ids : List Nat} (sol : ids∈fullSolutions problem) : 250 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 250 5 f250 check250 sol

private def f292 : List (Nat × Nat) := [(24,19),(25,21),(58,29),(59,31),(126,81),(127,85),(156,91),(157,95),(184,101),(185,105),(210,111),(211,115),(234,121),(235,123),(256,131),(257,133),(300,205),(301,205),(318,205),(319,205),(336,205),(337,205),(338,205),(339,205),(340,205),(341,205),(342,205),(343,205),(344,205),(345,205),(346,205),(347,205),(348,205),(349,205),(350,205),(351,205)]
private theorem check292 : rowOK problem index 292 21 f292 = true := by decide +kernel
theorem excludes292 {ids : List Nat} (sol : ids∈fullSolutions problem) : 292 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 292 21 f292 check292 sol

private def f296 : List (Nat × Nat) := [(26,19),(27,21),(60,29),(61,31),(128,81),(129,85),(158,91),(159,95),(186,101),(187,105),(212,111),(213,115),(236,121),(237,123),(258,131),(259,133),(302,0),(303,0),(320,215),(321,215),(338,215),(339,215),(352,215),(353,215),(354,215),(355,215),(356,215),(357,215),(358,215),(359,215),(360,215),(361,215),(362,215),(363,215),(364,215),(365,215)]
private theorem check296 : rowOK problem index 296 22 f296 = true := by decide +kernel
theorem excludes296 {ids : List Nat} (sol : ids∈fullSolutions problem) : 296 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 296 22 f296 check296 sol

private def f302 : List (Nat × Nat) := [(30,19),(31,19),(64,29),(65,29),(132,81),(133,81),(162,91),(163,91),(190,101),(191,101),(216,111),(217,111),(240,121),(241,121),(262,131),(263,131),(306,0),(307,0),(324,217),(325,217),(342,217),(343,217),(356,0),(357,0),(368,217),(369,217),(378,217),(379,217),(380,217),(381,217),(382,217),(383,217),(384,217),(385,217),(386,217),(387,217)]
private theorem check302 : rowOK problem index 302 24 f302 = true := by decide +kernel
theorem excludes302 {ids : List Nat} (sol : ids∈fullSolutions problem) : 302 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 302 24 f302 check302 sol

private def f307 : List (Nat × Nat) := [(26,19),(27,19),(60,29),(61,29),(128,81),(129,81),(158,91),(159,91),(186,101),(187,101),(212,111),(213,111),(236,121),(237,121),(258,131),(259,131),(302,0),(303,0),(320,215),(321,215),(338,215),(339,215),(352,215),(353,215),(354,215),(355,215),(356,0),(357,0),(358,215),(359,215),(360,215),(361,215),(362,215),(363,215),(364,215),(365,215)]
private theorem check307 : rowOK problem index 307 22 f307 = true := by decide +kernel
theorem excludes307 {ids : List Nat} (sol : ids∈fullSolutions problem) : 307 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 307 22 f307 check307 sol

private def f316 : List (Nat × Nat) := [(32,19),(33,21),(66,29),(67,31),(134,81),(135,85),(164,91),(165,95),(192,101),(193,105),(218,111),(219,115),(242,121),(243,123),(264,131),(265,133),(308,215),(309,217),(326,0),(327,0),(344,225),(345,225),(358,225),(359,225),(370,225),(371,225),(380,225),(381,225),(388,225),(389,225),(390,225),(391,225),(392,225),(393,225),(394,225),(395,225)]
private theorem check316 : rowOK problem index 316 25 f316 = true := by decide +kernel
theorem excludes316 {ids : List Nat} (sol : ids∈fullSolutions problem) : 316 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 316 25 f316 check316 sol

private def f326 : List (Nat × Nat) := [(36,19),(37,19),(70,29),(71,29),(138,81),(139,81),(168,91),(169,91),(196,101),(197,101),(222,111),(223,111),(246,121),(247,121),(268,131),(269,131),(312,215),(313,215),(330,0),(331,0),(348,227),(349,227),(362,227),(363,227),(374,227),(375,227),(384,227),(385,227),(392,0),(393,0),(398,227),(399,227),(402,227),(403,227),(404,227),(405,227)]
private theorem check326 : rowOK problem index 326 27 f326 = true := by decide +kernel
theorem excludes326 {ids : List Nat} (sol : ids∈fullSolutions problem) : 326 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 326 27 f326 check326 sol

private def f331 : List (Nat × Nat) := [(32,19),(33,19),(66,29),(67,29),(134,81),(135,81),(164,91),(165,91),(192,101),(193,101),(218,111),(219,111),(242,121),(243,121),(264,131),(265,131),(308,215),(309,215),(326,0),(327,0),(344,225),(345,225),(358,225),(359,225),(370,225),(371,225),(380,225),(381,225),(388,225),(389,225),(390,225),(391,225),(392,0),(393,0),(394,225),(395,225)]
private theorem check331 : rowOK problem index 331 25 f331 = true := by decide +kernel
theorem excludes331 {ids : List Nat} (sol : ids∈fullSolutions problem) : 331 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 331 25 f331 check331 sol

private def f334 : List (Nat × Nat) := [(34,19),(35,21),(68,29),(69,31),(136,81),(137,85),(166,91),(167,95),(194,101),(195,105),(220,111),(221,115),(244,121),(245,123),(266,131),(267,133),(310,215),(311,217),(328,225),(329,227),(346,237),(347,237),(360,237),(361,237),(372,237),(373,237),(382,237),(383,237),(390,237),(391,237),(396,237),(397,237),(398,237),(399,237),(400,237),(401,237)]
private theorem check334 : rowOK problem index 334 26 f334 = true := by decide +kernel
theorem excludes334 {ids : List Nat} (sol : ids∈fullSolutions problem) : 334 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 334 26 f334 check334 sol

private def f336 : List (Nat × Nat) := [(82,37),(83,41),(92,49),(93,53),(100,61),(101,65),(106,73),(107,77),(292,205),(293,207),(294,237),(295,239)]
private theorem check336 : rowOK problem index 336 17 f336 = true := by decide +kernel
theorem excludes336 {ids : List Nat} (sol : ids∈fullSolutions problem) : 336 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 336 17 f336 check336 sol

private def f340 : List (Nat × Nat) := [(82,37),(83,37),(92,49),(93,49),(100,61),(101,61),(106,73),(107,73),(292,205),(293,205),(294,237),(295,237)]
private theorem check340 : rowOK problem index 340 17 f340 = true := by decide +kernel
theorem excludes340 {ids : List Nat} (sol : ids∈fullSolutions problem) : 340 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 340 17 f340 check340 sol

private def f352 : List (Nat × Nat) := [(20,19),(21,21),(54,29),(55,31),(122,81),(123,85),(152,91),(153,95),(180,101),(181,105),(206,111),(207,115),(230,121),(231,123),(252,131),(253,133),(296,215),(297,217),(298,225),(299,227),(300,243),(301,247),(302,0),(303,0),(304,253),(305,253),(306,217),(307,215),(308,253),(309,253),(310,253),(311,253),(312,253),(313,253),(314,253),(315,253)]
private theorem check352 : rowOK problem index 352 18 f352 = true := by decide +kernel
theorem excludes352 {ids : List Nat} (sol : ids∈fullSolutions problem) : 352 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 352 18 f352 check352 sol

private def f356 : List (Nat × Nat) := [(20,19),(21,19),(54,29),(55,29),(122,81),(123,81),(152,91),(153,91),(180,101),(181,101),(206,111),(207,111),(230,121),(231,121),(252,131),(253,131),(296,215),(297,215),(298,225),(299,225),(300,243),(301,243),(302,0),(303,0),(304,253),(305,253),(306,0),(307,0),(308,253),(309,253),(310,253),(311,253),(312,253),(313,253),(314,253),(315,253)]
private theorem check356 : rowOK problem index 356 18 f356 = true := by decide +kernel
theorem excludes356 {ids : List Nat} (sol : ids∈fullSolutions problem) : 356 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 356 18 f356 check356 sol

private def f366 : List (Nat × Nat) := [(82,41),(83,37),(92,53),(93,49),(100,65),(101,61),(106,77),(107,73),(292,207),(293,205),(294,239),(295,237)]
private theorem check366 : rowOK problem index 366 17 f366 = true := by decide +kernel
theorem excludes366 {ids : List Nat} (sol : ids∈fullSolutions problem) : 366 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 366 17 f366 check366 sol

private def f378 : List (Nat × Nat) := [(20,21),(21,19),(54,31),(55,29),(122,85),(123,81),(152,95),(153,91),(180,105),(181,101),(206,115),(207,111),(230,123),(231,121),(252,133),(253,131),(296,217),(297,215),(298,227),(299,225),(300,247),(301,243),(302,217),(303,215),(304,265),(305,263),(306,0),(307,0),(308,273),(309,273),(310,273),(311,273),(312,273),(313,273),(314,273),(315,273)]
private theorem check378 : rowOK problem index 378 18 f378 = true := by decide +kernel
theorem excludes378 {ids : List Nat} (sol : ids∈fullSolutions problem) : 378 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 378 18 f378 check378 sol

private def f388 : List (Nat × Nat) := [(22,19),(23,21),(56,29),(57,31),(124,81),(125,85),(154,91),(155,95),(182,101),(183,105),(208,111),(209,115),(232,121),(233,123),(254,131),(255,133),(298,215),(299,217),(316,225),(317,227),(318,243),(319,247),(320,253),(321,257),(322,263),(323,265),(324,273),(325,275),(326,0),(327,0),(328,283),(329,283),(330,227),(331,225),(332,283),(333,283)]
private theorem check388 : rowOK problem index 388 19 f388 = true := by decide +kernel
theorem excludes388 {ids : List Nat} (sol : ids∈fullSolutions problem) : 388 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 388 19 f388 check388 sol

private def f392 : List (Nat × Nat) := [(22,19),(23,19),(56,29),(57,29),(124,81),(125,81),(154,91),(155,91),(182,101),(183,101),(208,111),(209,111),(232,121),(233,121),(254,131),(255,131),(298,215),(299,215),(316,225),(317,225),(318,243),(319,243),(320,253),(321,253),(322,263),(323,263),(324,273),(325,273),(326,0),(327,0),(328,283),(329,283),(330,0),(331,0),(332,283),(333,283)]
private theorem check392 : rowOK problem index 392 19 f392 = true := by decide +kernel
theorem excludes392 {ids : List Nat} (sol : ids∈fullSolutions problem) : 392 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 392 19 f392 check392 sol

private def f396 : List (Nat × Nat) := [(84,37),(85,41),(94,49),(95,53),(102,61),(103,65),(108,73),(109,77),(294,205),(295,207),(334,237),(335,239)]
private theorem check396 : rowOK problem index 396 20 f396 = true := by decide +kernel
theorem excludes396 {ids : List Nat} (sol : ids∈fullSolutions problem) : 396 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 396 20 f396 check396 sol

private def f400 : List (Nat × Nat) := [(84,37),(85,37),(94,49),(95,49),(102,61),(103,61),(108,73),(109,73),(294,205),(295,205),(334,237),(335,237)]
private theorem check400 : rowOK problem index 400 20 f400 = true := by decide +kernel
theorem excludes400 {ids : List Nat} (sol : ids∈fullSolutions problem) : 400 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 400 20 f400 check400 sol

private def f402 : List (Nat × Nat) := [(22,21),(23,19),(56,31),(57,29),(124,85),(125,81),(154,95),(155,91),(182,105),(183,101),(208,115),(209,111),(232,123),(233,121),(254,133),(255,131),(298,217),(299,215),(316,227),(317,225),(318,247),(319,243),(320,257),(321,253),(322,265),(323,263),(324,275),(325,273),(326,227),(327,225),(328,297),(329,293),(330,0),(331,0),(332,303),(333,303)]
private theorem check402 : rowOK problem index 402 19 f402 = true := by decide +kernel
theorem excludes402 {ids : List Nat} (sol : ids∈fullSolutions problem) : 402 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 402 19 f402 check402 sol

private def f406 : List (Nat × Nat) := [(84,41),(85,37),(94,53),(95,49),(102,65),(103,61),(108,77),(109,73),(294,207),(295,205),(334,239),(335,237)]
private theorem check406 : rowOK problem index 406 20 f406 = true := by decide +kernel
theorem excludes406 {ids : List Nat} (sol : ids∈fullSolutions problem) : 406 ∉ ids :=
  row_excludes cleanOptions good_p1_4 index indexed 406 20 f406 check406 sol

def options : List Nat := [4,8,11,40,46,49,74,76,78,80,86,88,90,96,98,104,110,112,142,172,174,200,226,250,292,296,302,307,316,326,331,334,336,340,352,356,366,378,388,392,396,400,402,406]

theorem excluded {ids : List Nat} (sol : ids∈fullSolutions problem) :
    ∀ i ∈ options, i ∉ ids := by
  unfold options
  apply excludes_cons (excludes4 sol)
  apply excludes_cons (excludes8 sol)
  apply excludes_cons (excludes11 sol)
  apply excludes_cons (excludes40 sol)
  apply excludes_cons (excludes46 sol)
  apply excludes_cons (excludes49 sol)
  apply excludes_cons (excludes74 sol)
  apply excludes_cons (excludes76 sol)
  apply excludes_cons (excludes78 sol)
  apply excludes_cons (excludes80 sol)
  apply excludes_cons (excludes86 sol)
  apply excludes_cons (excludes88 sol)
  apply excludes_cons (excludes90 sol)
  apply excludes_cons (excludes96 sol)
  apply excludes_cons (excludes98 sol)
  apply excludes_cons (excludes104 sol)
  apply excludes_cons (excludes110 sol)
  apply excludes_cons (excludes112 sol)
  apply excludes_cons (excludes142 sol)
  apply excludes_cons (excludes172 sol)
  apply excludes_cons (excludes174 sol)
  apply excludes_cons (excludes200 sol)
  apply excludes_cons (excludes226 sol)
  apply excludes_cons (excludes250 sol)
  apply excludes_cons (excludes292 sol)
  apply excludes_cons (excludes296 sol)
  apply excludes_cons (excludes302 sol)
  apply excludes_cons (excludes307 sol)
  apply excludes_cons (excludes316 sol)
  apply excludes_cons (excludes326 sol)
  apply excludes_cons (excludes331 sol)
  apply excludes_cons (excludes334 sol)
  apply excludes_cons (excludes336 sol)
  apply excludes_cons (excludes340 sol)
  apply excludes_cons (excludes352 sol)
  apply excludes_cons (excludes356 sol)
  apply excludes_cons (excludes366 sol)
  apply excludes_cons (excludes378 sol)
  apply excludes_cons (excludes388 sol)
  apply excludes_cons (excludes392 sol)
  apply excludes_cons (excludes396 sol)
  apply excludes_cons (excludes400 sol)
  apply excludes_cons (excludes402 sol)
  apply excludes_cons (excludes406 sol)
  simp

#print axioms excluded
end Census.DeadOptions.P14
