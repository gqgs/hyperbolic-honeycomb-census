import OneCapBulkVerified

namespace Census.OneCap.Bulk
open ResidueData
set_option maxHeartbeats 0
private theorem row_pass (b : ComponentId) (i : Row b) : rowCond b i = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_pass b i)).1).1
private theorem geo_pass (b : ComponentId) (i : Row b) : geoCond b i = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_pass b i)).1).2
private theorem path_pass (b : ComponentId) (i : Row b) : pathCond b i = true :=
  (Bool.and_eq_true_iff.mp (all_pass b i)).2

private theorem rowCondSpec (b : ComponentId) (i : Row b) : 
  (embed b i).val = start b+i.val ∧ vid b i (omitted b) = vid b (0 : Row b) (omitted b) ∧
  (∀ r, embed b (fastNext b i r) = nextRow (embed b i) r ∧ fastNext b (fastNext b i r) r = i) ∧
  (∀ r, 0 < factor b i r ∧ ∀ h, fourSum (fun k => frameMat (frame (embed b i)) h k *
    inputCorner (state (embed b i)) r k) = factor b i r * coordinate b i r h) :=
  of_decide_eq_true (row_pass b i)

private theorem geoCondSpec (b : ComponentId) (i : Row b) : ∀ (r : Fin 4) (v : Pid b r),
  if vid b i r = v then eval4 (score b i) (point b r v) = height b r v
  else eval4 (score b i) (point b r v) < height b r v :=
  of_decide_eq_true (geo_pass b i)

private theorem pathCondSpec (b : ComponentId) (i : Row b) : ∀ m : Fin 16, has m (omitted b) = true →
  (route b i m).foldl (fastNext b) i = anchor b (faceKey b i m) ∧
  ∀ r ∈ route b i m, has m r = false :=
  of_decide_eq_true (path_pass b i)

theorem embed_val (b : ComponentId) (i : Row b) : (embed b i).val = start b+i.val :=
  (rowCondSpec b i).1
theorem tipSame (b : ComponentId) (i j : Row b) : vid b i (omitted b) = vid b j (omitted b) :=
  ((rowCondSpec b i).2.1).trans ((rowCondSpec b j).2.1).symm
theorem next_edge (b : ComponentId) (i : Row b) (r : Fin 4) :
    embed b (fastNext b i r) = nextRow (embed b i) r := ((rowCondSpec b i).2.2.1 r).1
theorem next_back (b : ComponentId) (i : Row b) (r : Fin 4) :
    fastNext b (fastNext b i r) r = i := ((rowCondSpec b i).2.2.1 r).2
theorem factor_pos (b : ComponentId) (i : Row b) (r : Fin 4) :
    0 < factor b i r := ((rowCondSpec b i).2.2.2 r).1
theorem raw_column (b : ComponentId) (i : Row b) (r h : Fin 4) :
    fourSum (fun k => frameMat (frame (embed b i)) h k * inputCorner (state (embed b i)) r k) =
    factor b i r * coordinate b i r h := ((rowCondSpec b i).2.2.2 r).2 h

theorem scoreSelf (b : ComponentId) (i : Row b) (r : Fin 4) :
    eval4 (score b i) (coordinate b i r) = height b r (vid b i r) := by
  simpa only [if_pos rfl,coordinate] using (geoCondSpec b i r (vid b i r))
theorem scoreStrict (b : ComponentId) (i : Row b) (r : Fin 4) (v : Pid b r) (h : vid b i r ≠ v) :
    eval4 (score b i) (point b r v) < height b r v := by
  simpa only [if_neg h] using (geoCondSpec b i r v)
theorem route_allowed (b : ComponentId) (i : Row b) (m : Fin 16) (hm : has m (omitted b)=true) :
    ∀ r ∈ route b i m, has m r=false := (pathCondSpec b i m hm).2
theorem route_end (b : ComponentId) (i : Row b) (m : Fin 16) (hm : has m (omitted b)=true) :
    (route b i m).foldl (fastNext b) i = anchor b (faceKey b i m) :=
  (pathCondSpec b i m hm).1

#print axioms scoreStrict
#print axioms route_end
#print axioms raw_column
end Census.OneCap.Bulk
