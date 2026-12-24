module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSample
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutSnapshot
import Mathlib.Tactic

/-! Old graph and front-stage lanes both support cache enumeration. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


variable {s g : Heap} {east : Bool} {next_ : Word}


variable {W : ℕ} {m n : Mem W} {k : Reg W} {is : List (Fin W)} {i : Fin W}

variable {base : Heap} {tab : IncidentTable}

theorem make_links (rows : SpineFront.LaneRows h d (x.lane d))
    (pins : CutEndpoints x h)
    (valid : ∀ v ∈ x.lane d, ∀ i ∈ v.shortcut, i ∈ (x.cuts d).map Cut.addr) :
    Links x d h := by
  have lane : SortedLane x d := by
    refine ⟨rows.unique.of_map _,?_,valid,?_⟩
    · intro v m
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
      exact (rows.cells i hi).1
    intro c mc
    obtain ⟨a,b,br,_⟩ := pins d c mc
    exact ⟨_,_,br⟩
  refine ⟨⟨lane,rows.unique,?_,?_,?_⟩,?_,?_⟩
  · intro v m
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨_,lk,_,back⟩ := (rows.cells i hi).2.2.2
    exact ⟨_,lk,back⟩
  · intro pre v post cut
    have lt : pre.length < (x.lane d).length := by simp [cut]
    have eq : (x.lane d)[pre.length] = v := by simp [cut]
    obtain ⟨_,rd,_,go,ck,_,_,_,mark⟩ := (rows.cells _ lt).2.2.1
    rw [eq] at rd ck mark
    have tag := mark.imp (fun q => (⟨_,rd,q⟩ : Field h v.addr 7 (optPtr v.shortcut)))
      (fun ⟨s,m⟩ => And.intro (show Field h v.addr 7 (.scalar 1) from ⟨_,rd,s⟩) m)
    refine ⟨⟨_,rd,go.trans ?_⟩,⟨_,rd,ck⟩,tag⟩
    rw [DisjointCore.next,cut,List.map_append,List.getElem?_append_right (by simp)]
    simp [Ends.first,front,List.head?_eq_getElem?]
  · intro c m
    obtain ⟨a,b,br,_,lk,_,exit⟩ := pins d _ m
    exact ⟨_,_,br,_,lk,exit⟩
  · intro c m
    obtain ⟨a,b,br,_,lk,entry,_⟩ := pins d _ m
    exact ⟨_,_,br,_,lk,entry⟩
  intro pre v post cut
  have lt : pre.length < (x.lane d).length := by simp [cut]
  have eq : (x.lane d)[pre.length] = v := by simp [cut]
  obtain ⟨_,rd,_,_,_,go,_⟩ := (rows.cells _ lt).2.2.1
  rw [eq] at rd
  refine ⟨_,rd,go.trans ?_⟩
  rw [DisjointCore.prev,cut,←List.map_take,List.take_left]
  simp [Ends.first,front]

theorem old_rows (live : ViewGraph x r base g tab) (ov : SpineOverlay x g h) (d) :
    SpineFront.LaneRows h d (x.lane d) := by
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have all := nd.2.1.1.1.1
  rw [Data.all,List.map_append,List.nodup_append] at all
  refine ⟨?_,?_⟩
  · cases d
    · exact all.1
    exact all.2.1
  intro i lt
  have m := inAll (List.getElem_mem (l:=x.lane d) (n:=i) lt)
  have n := List.mem_toFinset.mpr m
  obtain ⟨side,tag,_,_,_,_,lk⟩ := (live.graph.lanes d).cells i lt
  have rd := Extract.view_read live ov m (live.placed.loc _ n _ lk)
  obtain ⟨_,cache,same⟩ := ov.rows _ _ (live.placed.cache _ n)
  refine ⟨side,tag,⟨_,rd,rfl,rfl,rfl,rfl,?_,rfl,?_⟩,⟨_,cache,?_,?_⟩⟩
  · exact congrArg TieBookWrapper.bit side
  · rw [viewLoc,Function.update_self]
    split
    · rename_i marked
      obtain ⟨e,pre,w,y,z,tail,pos,addr,fw,fy,fz⟩ := live.interior _ m marked
      have my : y ∈ x.lane e := by simp [pos]
      have same : y = (x.lane d)[i] := by
        by_contra ne
        exact ((live.graph.separate (inAll my) m).2 ne).1 addr
      have ed := (DisjointCoreFront.lane_side live.graph my).symm.trans
        ((congrArg Loc.side same).trans side)
      subst e
      exact .inr ⟨rfl,same ▸ (show SpineFront.Sheltered (x.lane d) y from
        ⟨pre,w,z,tail,pos,fw,fy,fz⟩)⟩
    exact .inl rfl
  · intro j low
    rw [(same j).resolve_right (fun q => low.not_ge q.1)]
    exact Function.update_of_ne (show j ≠ 7 by omega) ..
  exact (same 6).resolve_right fun q => Word.noConfusion q.2.1

theorem old_links (live : ViewGraph x r base g tab) (ov : SpineOverlay x g h) (d) :
    Links x d h := by
  apply make_links (old_rows live ov d) ov.endpoints
  intro v m i hi
  have f := live.graph.shortcut _ (inAll m) _ hi
  rwa [DisjointCoreFront.lane_side live.graph m] at f

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
