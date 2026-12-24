module
public import DCH.Unified.Merger.DisjointCoreFront.Neighbors
public import DCH.Unified.Merger.DisjointCoreFront.Incident
public import DCH.Unified.Merger.DisjointCoreFront.SiteFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split Row)
open SymbolicApply (CandStored SymShortcut)
open InitLane (Wide)
open FingerTree24Mut (Step)
open scoped Classical

variable {x : Data} {r : ℕ} {b : Bool} {h f : Heap} {v w : Loc} {a : Anchors}

def Candidate (x : Data) (v : Loc) (h : Heap) (ptr : Word) :=
  ptr = optPtr v.shortcut ∧ ∃ c : Option Cut,
    (∀ z ∈ c, z ∈ x.cuts v.side) ∧ c.map Cut.addr = v.shortcut ∧
    CandStored h ptr (c.map fun z => (z.addr,(⟨z.left.point,z.right.point⟩ : SymShortcut)))

variable {g : Heap} {tab : IncidentTable}

theorem candidate (live : LiveGraph x r h g tab) (m : v ∈ x.all) {s : Wide} (part : Split s.heap g f) :
    Candidate x v s.heap (optPtr v.shortcut) := by
  refine ⟨rfl,?_⟩
  cases e : v.shortcut with
  | none => exact ⟨none,by simp,rfl,rfl⟩
  | some i =>
    obtain ⟨z,n,rfl⟩ := List.mem_map.mp (live.graph.shortcut _ m i e)
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp n
    obtain ⟨left,right,lk⟩ := (live.graph.lanes v.side).cut k hk
    let c := (x.cuts v.side)[k]
    have keep (j) (mj : j ∈ c.ids) {row} (rd : h.lookup j = some row) :=
      part.read (live.cut_keep (List.mem_flatMap.mpr ⟨_,Cut.both n,mj⟩) rd)
    refine ⟨some _,?_,rfl,rfl,_,_,_,_,_,keep _ List.mem_cons_self lk,rfl,rfl,rfl,rfl,
      Cut.tagged (keep _ (by simp [c,Cut.ids]) left),
      Cut.tagged (keep _ (by simp [c,Cut.ids]) right)⟩
    simp

theorem links_at (g : Graph x r h) (m : v ∈ x.lane b) :
    ∃ row, h.lookup v.addr = some row ∧ row 6 = optPtr v.incident ∧
      row 7 = optPtr v.shortcut ∧ row 5 = .ptr v.node := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,_,_,_,lk⟩ := (g.lanes b).cells i hi
  exact ⟨_,lk,rfl,rfl,rfl⟩

def readNeighborhood : Step 35 10 := .seqList [
  .read 0 3 2,.read 0 1 3,.read 2 2 4,.read 4 7 4,.read 0 2 5,.read 5 7 5,.read 3 2 6,.read 6 7 6,
  .read 2 7 10,.read 0 7 11,.read 3 7 12,.read 2 5 13,.read 3 5 14]

structure Neighborhood (x : Data) (v w : Loc) (a : Anchors) (t : Wide) : Prop where
  low : t.reg 2 = a.loLoc
  high : t.reg 3 = a.hiLoc
  westSite : t.reg 4 = optPtr v.incident
  centerSite : t.reg 5 = optPtr a.pivot.incident
  eastSite : t.reg 6 = optPtr w.incident
  left : Candidate x v t.heap (t.reg 10)
  center : Candidate x a.pivot t.heap (t.reg 11)
  right : Candidate x w t.heap (t.reg 12)
  west : t.reg 13 = a.loSearch
  east : t.reg 14 = a.hiSearch

theorem readNeighborhood_runs {s : Wide} (live : LiveGraph x r h g tab) (part : Split s.heap g f)
    (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr) (n : Neighbors x b a v w) :
    ∃ t, (readNeighborhood.toRoutine 8).Runs s t 25 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧ Neighborhood x v w a t := by
  obtain ⟨pre,post,e⟩ := n.span
  have vm : v ∈ x.lane b := by simp [e]
  have wm : w ∈ x.lane b := by simp [e]
  have pm : a.pivot ∈ x.lane b := by simp [e]
  have links (q : Loc) (m : q ∈ x.lane b) :
      ∃ row, s.heap.lookup q.addr = some row ∧ row 2 = .ptr q.cache ∧
        row 7 = optPtr q.shortcut ∧ row 5 = .ptr q.node := by
    have all := List.mem_toFinset.mpr (inAll (x:=x) m)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes b).cells i hi
    exact ⟨_,part.read (live.placed.loc _ all _ lk),rfl,rfl,rfl⟩
  obtain ⟨_,lv,iv,cv,nv⟩ := links v vm
  obtain ⟨_,lw,iw,cw,nw⟩ := links w wm
  have pivot := part.read (live.placed.loc _ (List.mem_toFinset.mpr (inAll pm)) _ rd.loc)
  have cache (q : Loc) (m : q ∈ x.lane b) :=
    part.read (live.placed.cache _ (List.mem_toFinset.mpr (inAll m)))
  let u := ((((s.put 2 (.ptr v.addr)).put 3 (.ptr w.addr)).put 4 (optPtr v.incident)).put 5
    (optPtr a.pivot.incident)).put 6 (optPtr w.incident)
  let t := ((((u.put 10 (optPtr v.shortcut)).put 11 (optPtr a.pivot.shortcut)).put 12
    (optPtr w.shortcut)).put 13 (.ptr v.node)).put 14 (.ptr w.node)
  have run : readNeighborhood.exec s = some t := by
    simp +decide [readNeighborhood,Step.seqList,Step.exec,Store.put,cur,pivot,pinned,cached,cacheRow,
      cache v vm,cache w wm,cache _ pm,
      Anchors.row,locRow,n.lo,n.hi,lv,lw,iv,cv,nv,iw,cw,nw,t,u]
  exact ⟨_,(Step.sound _ _ run).1,rfl,rfl,rfl,rfl,n.lo.symm,n.hi.symm,rfl,rfl,rfl,
    candidate (s:=s) live (inAll vm) part,candidate (s:=s) live (inAll pm) part,
    candidate (s:=s) live (inAll wm) part,n.left.symm,n.right.symm⟩

end DCH.Unified.Merger.DisjointCoreFront
