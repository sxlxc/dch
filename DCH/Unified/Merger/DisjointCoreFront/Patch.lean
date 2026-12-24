module
public import DCH.Unified.Merger.DisjointCoreFront.Edit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split)
open FingerTree24Mut (Step)
open InitLane PerturbCmp TaggedBridgeSearch
open MergerReplace.Search (atAddr model)

variable {d : Directory} {b low : Bool} {xs : List Point} {s : Mem}

/-- A flip takes its coordinates from the old scalar cache. -/
def Ready (d : Directory) (xs : List Point) (low : Bool) (s : Mem) : Prop :=
  if low then ∃ p, xs = [p] ∧ s.reg 4 = .ptr (d.base p) ∧ s.reg 5 = .scalar p.1 ∧
      s.reg 6 = .scalar p.2
  else ∃ ids, Packet10 d s.heap (s.reg 0) xs ids ∧ DirStored10 d s.heap xs.toFinset

def fill (b low : Bool) : Code :=
  .seq 8 (clear.toRoutine 8) (if low then push b .demoted else scan b)

theorem fill_runs (b : Bool) (input : Ready d xs low s) :
    ∃ t vs a, (fill b low).Runs s t (48*xs.length+7) (s.size+2*xs.length) ∧
      Split t.heap a s.heap ∧ Back d b a .nil vs.reverse ∧
      vs.map Loc.point = packet low b xs ∧ t.reg 3 = first vs := by
  let z := ((s.put 2 .nil).put 3 .nil).put 8 .nil
  have init : State d b s.heap [] z :=
    ⟨⟨∅,⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩,.nil _⟩,rfl,rfl,rfl⟩
  have start : (clear.toRoutine 8).Runs s z 5 s.size := (Step.sound _ _ rfl).1
  have sz : z.size = s.size := rfl
  cases low
  · obtain ⟨ids,pkt,dir⟩ := (show ∃ ids, Packet10 d s.heap (s.reg 0) xs ids ∧
        DirStored10 d s.heap xs.toFinset from input)
    obtain ⟨t,ws,run,st,pts,_⟩ :=
      scan_runs init dir (fun _ m => List.mem_toFinset.mpr m) (ids:=ids) (ps:=xs) pkt
    obtain ⟨a,split,back⟩ := st.rows
    exact ⟨t,ws.reverse,a,(Routine.seq_runs 8 start run).mono (by omega) (by omega),
      split,by rw [List.reverse_reverse];exact back,pts,st.start⟩
  · obtain ⟨p,rfl,base,x,y⟩ := (show ∃ p, xs = [p] ∧ s.reg 4 = .ptr (d.base p) ∧
        s.reg 5 = .scalar p.1 ∧ s.reg 6 = .scalar p.2 from input)
    obtain ⟨t,v,run,st,pt,_⟩ := push_runs (z:=⟨p,.demoted⟩) init base x y
    obtain ⟨a,split,back⟩ := st.rows
    exact ⟨t,[v],a,(Routine.seq_runs 8 start run).mono (by simp) (by simp [sz]),
      split,back,by simp [pt,packet],st.start⟩

def buildPatch (b low : Bool) : Code :=
  .seq 8 (fill b low) (.seq 8 (rCopy 3 0) buildSearch)

/-- The patch is detached. The original frame and all three new row
families are accounted for, including both directions of the cross-index. -/
structure PatchRows (d : Directory) (b low : Bool) (xs : List Point) (f : Heap) (t : Mem) : Prop where
  parts : ∃ (vs : List Loc) (ads : List ℕ) (a z g : Heap),
    vs.map Loc.point = packet low b xs ∧ (vs.map Loc.addr).Nodup ∧ ads.Nodup ∧
    ads.length = vs.length ∧ t.reg 10 = front ads ∧
    Split t.heap g (z ∪ f) ∧ z.Disjoint f ∧ a.Disjoint f ∧ a.keys = z.keys ∧
    Back d b a .nil vs.reverse ∧ Relink.Installed (a ∪ f) (z ∪ f) (vs.map Loc.addr) ads ∧
    locators.owns (first vs) z ∧ search.owns (t.reg 10) g ∧
    PtrChainTagged t.heap (atAddr ads) (fun i => .ptr (atAddr (vs.map Loc.addr) i))
      ⟨model (packet low b xs),fun _ _ => none⟩

theorem buildPatch_runs (b : Bool) (input : Ready d xs low s) :
    ∃ t, (buildPatch b low).Runs s t (87*xs.length+26) (s.size+3*xs.length+1) ∧
      PatchRows d b low xs s.heap t := by
  obtain ⟨u,vs,a,run,part,back,pts,top⟩ := fill_runs b input
  have nd : (vs.map Loc.addr).Nodup := by simpa using back.names.1
  let m := u.put 0 (u.reg 3)
  obtain ⟨t,k,g,ads,go,heap,sep,ed,head,uniq,len,own,path⟩ :=
    buildSearch_runs (s:=m) (vs:=vs) (by simpa [m,Store.put] using back.ready part) nd
      (by simp [m,Store.put,top,first])
  change Relink.Installed u.heap k _ _ at ed
  obtain ⟨z,split,live,keys⟩ := frame part back ed
  have sz : m.size = u.size := rfl
  have le := run.output_size
  have size : vs.length = xs.length := by simpa [packet] using congrArg List.length pts
  rw [part.eq,split.eq] at ed
  rw [pts] at path
  have final : Split t.heap g (z ∪ s.heap) :=
    ⟨heap.trans ((rows_union_comm sep).trans (by rw [split.eq])),
      by rw [← split.eq];exact rows_disjoint_comm sep⟩
  refine ⟨t,(Routine.seq_runs 8 run (Routine.seq_runs 8 (rCopy_runs u 3 0) go)).mono
    (by omega) (by omega),⟨vs,ads,a,z,g,pts,nd,uniq,len,head,final,split.sep,
      part.sep,keys.symm,back,ed,live,own,path⟩⟩

end DCH.Unified.Merger.DisjointCoreFront
