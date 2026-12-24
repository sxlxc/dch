module
public import DCH.Unified.Merger.DisjointCore.LaneScan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

def outer (b : Bool) : Tie.Layer := if b then .hidden else .outer
def inner (b : Bool) : Tie.Layer := if b then .gate else .inner

def clear : Micro := .seqList [.clear 2,.clear 3,.clear 8]

def build (b : Bool) : Code := .seq 8 (clear.toRoutine 8)
  (.seq 8 (guard b (outer b) false) (.seq 8 (guard b (inner b) false)
  (.seq 8 (scan b) (.seq 8 (guard b (inner b) true)
  (.seq 8 (guard b (outer b) true) (rCopy 3 0))))))

theorem build_runs (d : Directory) (I : Inputs) (b : Bool) (s : Mem) (ids : List ℕ)
    (dir : DirStored10 d s.heap I.points) (pkt : Packet10 d s.heap (s.reg 0) (I.side b) ids) :
    ∃ t h vs, (build b).Runs s t (48*(I.side b).length+189) (s.size+2*(I.side b).length+8) ∧
      Split t.heap h s.heap ∧ Back d b h .nil vs.reverse ∧ vs.map Loc.point = source I ∅ b ∧
      Prepared t.heap vs ∧ (vs.map Loc.addr).Nodup ∧ t.reg 0 = first vs ∧ t.reg 1 = s.reg 1 := by
  let z := ((s.put 2 .nil).put 3 .nil).put 8 .nil
  have init : State d b s.heap [] z :=
    ⟨⟨∅,⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩,.nil _⟩,rfl,rfl,rfl⟩
  have start : (clear.toRoutine 8).Runs s z 5 s.size := (Step.sound _ _ rfl).1
  obtain ⟨a,v,one,sa,pa,keep⟩ := guard_runs (outer b) false init
  obtain ⟨c,w,two,sc,pc,save⟩ := guard_runs (inner b) false sa
  have inputs : Packet10 d s.heap (c.reg 0) (I.side b) ids := by
    rw [save.1,keep.1];exact pkt
  have sub : ∀ p ∈ I.side b, p ∈ I.points := by
    cases b <;> simp [Inputs.side,Inputs.points] <;> tauto
  obtain ⟨q,ws,go,sq,pq,rg⟩ := scan_runs sc dir sub inputs
  obtain ⟨j,x,three,sj,pj,kj⟩ := guard_runs (inner b) true sq
  obtain ⟨t,y,four,st,pt,kt⟩ := guard_runs (outer b) true sj
  obtain ⟨h,split,back⟩ := st.rows
  have call := Routine.seq_runs 8 start (Routine.seq_runs 8 one (Routine.seq_runs 8 two
    (Routine.seq_runs 8 go (Routine.seq_runs 8 three (Routine.seq_runs 8 four (rCopy_runs t 3 0))))))
  have za := start.output_size
  have ca := one.output_size
  have qc := two.output_size
  have jq := go.output_size
  have tj := three.output_size
  have end_ := four.output_size
  refine ⟨_,h,(y::x::ws).reverse,call.mono (by omega) (by omega),split,
    by rw [List.reverse_reverse];exact back,?_,back.ready split,?_,?_,?_⟩
  · cases b <;> simp [pq,pt,pj,pa,pc,source,wrap,outer,inner,Inputs.side]
  · rw [List.map_reverse,List.nodup_reverse]
    exact back.names.1
  · exact (show (t.put 0 (t.reg 3)).reg 0 = t.reg 3 by simp [Store.put]).trans st.start
  simp +decide [Store.put,kt.2,kj.2,rg,save.2,keep.2,z]

end InitLane

end DCH.Unified.Merger.DisjointCore
