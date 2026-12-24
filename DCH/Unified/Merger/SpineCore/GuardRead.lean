module
public import DCH.Unified.Merger.SpineCore.PivotAnchor
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
open Cross (Stu Model)
open DisjointCoreFront (Across)
variable {τ : Params} {A I : Inputs} {x : Data} {b d mid rev halt : Bool}
  {c : Columns} {z : SiteData} {query : Point} {l r : List SiteData} {w : Word} {n : ℕ}
open ArchivePath (State Port)
variable {s t : State} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {v : Loc} {cur : Word}

abbrev Prog := Routine 124 10
abbrev Op := Step 124 10
abbrev Reserve := Word × Word × Word × Word × Word
def keep (s : State) : Reserve := (s.reg 21,s.reg 22,s.reg 23,s.reg 24,s.reg 31)
variable {save : Reserve}

structure Cursor (s : State) (v : Loc) (save : Reserve) (cur : Word) : Prop where
  site : s.reg 16 = cur
  addr : s.reg 17 = .ptr v.addr
  nil : s.reg 19 = .nil
  fields : keep s = save

structure World (x : Data) (τ : Params) (A : Inputs) (h : Heap) : Prop where
  data : ∃ root base g tab I c, ViewGraph x root base g tab ∧
    SpineOverlay x g h ∧ Model τ A I x c
  ok : Compare.Uniform x τ

def prepare (d : Bool) : Op := .seqList [.read 16 (if d then 3 else 2) 13,
  .read 13 1 1,.read 1 3 1,.read 17 2 0,.read 0 3 2]

theorem load_side (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (sp : Split s.heap h f) (a : Loc) (ma : a ∈ x.all) :
    ∃ row, s.heap.lookup a.cache = some row ∧ row 3 = TieBookWrapper.bit a.side := by
  obtain ⟨_,lk,fields⟩ := ov.read (live.placed.cache a (List.mem_toFinset.mpr ma))
  exact ⟨_,sp.read lk,fields 3 (by decide)⟩

theorem vertex_side (m : Model τ A I x c) (graph : Graph x root base)
    {a : BoundRec} {H : Finset Shortcut} {e : SiteEnd (Stu A b) (Stu A (!b)) H}
    (ma : a.vertex ∈ x.all) (hit : a.matches τ d e) : a.vertex.side = b := by
  have vert : a.vertex.eval τ ∈ upperVertices (Stu A b) := by
    cases e with
    | selected k => rw [hit.2.1];exact k.rays.vertex
    | equality i =>
      rw [hit.2.1]
      split
      · exact i.edge.1
      exact i.edge.2.1
  obtain ⟨j,mj⟩ : ∃ j, a.vertex ∈ x.lane j :=
    (List.mem_append.mp ma).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  exact (DisjointCoreFront.lane_side graph mj).trans
    (Cross.side_eq m (vertex_of_lane (m.cert.directions j) m.pad.legal mj) vert rfl)

theorem prepare_runs (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (sp : Split s.heap h f) (mz : z ∈ spine x) (mv : v ∈ x.all)
    (input : Cursor s v save (.ptr z.addr)) (d : Bool) :
    ∃ t, ((prepare d).toRoutine 19).Runs s t 16 s.size ∧ t.heap = s.heap ∧
      Cursor t v save (.ptr z.addr) ∧ t.reg 13 = .ptr (Pin.edge d z).addr ∧
      t.reg 0 = .ptr v.cache ∧ t.reg 1 = TieBookWrapper.bit (Pin.edge d z).vertex.side ∧
      t.reg 2 = TieBookWrapper.bit v.side := by
  obtain ⟨_,lk,lo,hi⟩ := Pin.siteView live ov.toMask mz
  have mb : Pin.edge d z ∈ [z.lo,z.hi] := by cases d <;> simp [Pin.edge]
  obtain ⟨⟨_,rd,_,ptr,_⟩,ma,_⟩ := (Compare.viewAccess live ov.toMask sp).bound z
    ((spine_scan x).sub mz) _ mb
  obtain ⟨_,one,u⟩ := load_side live ov sp _ ma
  obtain ⟨_,two,p⟩ := load_side live ov sp _ mv
  obtain ⟨_,_,row,cache,_⟩ := live.graph.baseRows mv
  have link := sp.read (Extract.view_read_mask live ov.toMask mv
    (live.placed.loc _ (List.mem_toFinset.mpr mv) _ row))
  let t := (((s.put 13 (.ptr (Pin.edge d z).addr)).put 1 (TieBookWrapper.bit
    (Pin.edge d z).vertex.side)).put 0 (.ptr v.cache)).put 2 (TieBookWrapper.bit v.side)
  have ev : (prepare d).exec s = some t := by
    cases d <;> simp [Pin.edge] at rd ptr one u <;>
      simp +decide [prepare,Step.seqList,Step.exec,Store.put,input.site,input.addr,sp.read lk,
        lo,hi,rd,ptr,one,u,link,viewLoc,DisjointCore.pinned,cache,two,p,t,Pin.edge]
  exact ⟨t,(Step.sound _ 19 ev).1.mono (by cases d <;> decide) le_rfl,rfl,⟨input.site,input.addr,input.nil,input.fields⟩,rfl,rfl,rfl,rfl⟩

end Seek

end DCH.Unified.Merger.SpineCore
