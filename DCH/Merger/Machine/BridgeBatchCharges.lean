module

public import DCH.Merger.Machine.BridgeReplacementBatch
public import DCH.Merger.Machine.BridgeGeneralBudget

/-! Extract the actual successful searches of the finite and ray programs.
The direction and the active-window guard come from the native call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay Capture RayScan
open FiniteQueue (Ticket)
open scoped Classical

abbrev SearchList := List (Tagged×ExecutedSearch)
def charge (u : Tagged×ExecutedSearch) := searchCost u.2.departed.length
def Certified (W : Context) (I J : Inputs) (p : Point) (u : Tagged×ExecutedSearch) :=
  u.1∈requests I J p ∧ Assigned J u.1 u.2.finish ∧ activeTag (W.lo.map Cell.point) (W.hi.map Cell.point) u.1 ∧ Launched J W.bank u.2

theorem History.charges {W I J p h k qs jobs} (v : History W J h k qs jobs)
    (allowed : ∀q∈qs,q.tagged∈requests I J p) :
    jobs.length=qs.length ∧ ∃ls : SearchList,(ls.map Prod.fst).Sublist (qs.map Ticket.tagged) ∧
      (ls.map charge).sum=(jobs.map gapTime).sum ∧ ∀q∈ls,Certified W I J p q := by
  induction v with
  | nil => exact ⟨rfl,[],.slnil,rfl,by simp⟩
  | @cons h k t q w qs ws active write run rest ih =>
    obtain ⟨len,ls,sub,cost,all_⟩ := ih (fun a m => allowed a (.tail _ m))
    refine ⟨by simp [len],?_⟩
    cases w with
    | none => exact ⟨ls,sub.cons _,by simp [gapTime,cost],all_⟩
    | some e =>
      refine ⟨(q.tagged,e)::ls,sub.cons_cons _,by simp [charge,gapTime,cost],?_⟩
      intro a m;rcases List.mem_cons.mp m with rfl|m
      · exact ⟨allowed q List.mem_cons_self,(run e rfl).1,active.mp rfl,(run e rfl).2.1⟩
      · exact all_ a m

def rayTags (now : Ray→Option RayRow) (is : List Ray) := is.filterMap (fun i => (now i).map (directed i.2))

theorem Results.charges {W I J p now h k is jobs} (v : Results W I J p now h k is jobs) :
    ∃ls : SearchList,(ls.map Prod.fst).Sublist (rayTags now is) ∧
      (ls.map charge).sum=(jobs.map gapTime).sum ∧ ∀q∈ls,Certified W I J p q := by
  induction v with
  | nil => exact ⟨[],.slnil,rfl,by simp⟩
  | @cons h k t i w is ws result rest ih =>
    obtain ⟨ls,sub,cost,all_⟩ := ih
    cases sel : scheduledRow I J p i now with
    | none =>
      rw [RayScan.Result,sel] at result;rw [result.2]
      refine ⟨ls,?_,by simp [gapTime,cost],all_⟩
      cases m : now i <;> simp [rayTags,m] <;> first | exact sub | exact sub.cons _
    | some e =>
      obtain ⟨m,req⟩ := Option.filter_eq_some_iff.mp sel
      rw [RayScan.Result,sel] at result
      obtain ⟨_,_,_,_,_,_,active,_,moves⟩ := result
      have tags : rayTags now (i::is)=directed i.2 e::rayTags now is := by simp [rayTags,m]
      rw [tags];cases w with
      | none => exact ⟨ls,sub.cons _,by simp [gapTime,cost],all_⟩
      | some w =>
        refine ⟨(directed i.2 e,w)::ls,sub.cons_cons _,by simp [gapTime,charge,cost],?_⟩
        intro a ma;rcases List.mem_cons.mp ma with rfl|ma
        · exact ⟨of_decide_eq_true req,(moves w rfl).1,active.mp rfl,(moves w rfl).2.1⟩
        · exact all_ a ma

private theorem side_exclusive {S T : Finset Point} {left : Bool} {q : Point}
    (one : SideAt (UpperChain S) (UpperChain T) left q) (two : SideAt (UpperChain T) (UpperChain S) left q) : False := by
  obtain ⟨y,yEnd,_,_,yq⟩ := one
  obtain ⟨x,_,⟨⟨a,ma,ax⟩,b,mb,xb⟩,_,xq⟩ := two
  have lx := congrArg (fun p : Point => p.1) yq
  have rx := congrArg (fun p : Point => p.1) xq
  have col : y.1=x.1 := lx.symm.trans rx
  have end_ := ((endpoint_spec left y).mp yEnd).2
  cases left
  · exact xb.not_ge (col ▸ end_ b (upperVertices_subset _ (mem_upperChain.mp mb)))
  · exact ax.not_ge (col ▸ end_ a (upperVertices_subset _ (mem_upperChain.mp ma)))

theorem ray_tag_unique {J now} (current : Correct J now) {i j : Ray} {z : Tagged}
    (a : (now i).map (directed i.2)=some z) (b : (now j).map (directed j.2)=some z) : i=j := by
  obtain ⟨u,f⟩ := i;obtain ⟨v,g⟩ := j
  have lhs := sideHit_spec.mp ((current (u,f)).symm.trans a)
  have rhs := sideHit_spec.mp ((current (v,g)).symm.trans b)
  have pol : f=g := by cases f <;> cases g <;> simp_all
  subst g;by_cases eq : u=v
  · rw [eq]
  · cases u <;> cases v <;> first | contradiction | exact (side_exclusive lhs.2 rhs.2).elim

theorem ray_tags_once {J now} (current : Correct J now) {is : List Ray} (once : is.Nodup) : (rayTags now is).Nodup := by
  induction is with
  | nil => exact List.nodup_nil
  | cons i is ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp once
    cases m : (now i).map (directed i.2) with
    | none => simpa [rayTags,m] using ih rest
    | some z =>
      simp only [rayTags,List.filterMap_cons,m]
      refine List.nodup_cons.mpr ⟨?_,ih rest⟩
      intro hit;obtain ⟨j,mj,same⟩ := List.mem_filterMap.mp hit
      exact away ((ray_tag_unique current m same).symm ▸ mj)

theorem all_charges {W I J p now h k t qs fs rs} (finite_ : History W J h k qs fs)
    (rays : Results W I J p now k t allRays rs) (current : Correct J now)
    (once : (qs.map Ticket.tagged).Nodup) (allowed : ∀q∈qs,q.tagged∈requests I J p) :
    fs.length=qs.length ∧ ∃ls : SearchList,(ls.map Prod.fst).Nodup ∧
      (ls.map charge).sum=(fs.map gapTime).sum+(rs.map gapTime).sum ∧ ∀u∈ls,Certified W I J p u := by
  obtain ⟨len,as,am,ac,ca⟩ := finite_.charges allowed
  obtain ⟨bs,bm,bc,cb⟩ := Results.charges rays
  have separate : (as.map Prod.fst).Disjoint (bs.map Prod.fst) := by
    intro z za zb
    obtain ⟨q,_,f⟩ := List.mem_map.mp (am.subset za)
    obtain ⟨i,_,m⟩ := List.mem_filterMap.mp (bm.subset zb)
    obtain ⟨r,_,eq⟩ := Option.map_eq_some_iff.mp m
    have tags := congrArg Tagged.tag (eq.trans f.symm)
    change (if i.2 then EventTag.leftRay else EventTag.rightRay)=.finite at tags
    cases h : i.2 <;> simp [h] at tags
  refine ⟨len,as++bs,?_,by simp [ac,bc],fun q m => (List.mem_append.mp m).elim (ca q) (cb q)⟩
  rw [List.map_append,List.nodup_append];exact ⟨once.sublist am,(ray_tags_once current (by decide : allRays.Nodup)).sublist bm,fun _ ma _ mb eq => separate ma (eq ▸ mb)⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch
