module
public import DCH.Unified.Merger.SpineCore.Contacts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

variable {s : State} {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {v : Loc} {i a b : Port} {τ : Params} {J : Inputs} {c : Columns}

def Adjacent (h : Heap) (owner p q : Word) :=
  (owner = .nil ∧ p = .nil ∧ q = .nil) ∨
    ∃ j row, owner = .ptr j ∧ h.lookup j = some row ∧ row 6 = p ∧ row 7 = q

def inspectOwner (i a b : Port) : Step 124 10 :=
  .ifEq i 0 (.seq (.clear a) (.clear b)) (.seq (.read i 6 a) (.read i 7 b))

theorem inspect_exec (geo : Geometry τ J x h c) (sp : Split s.heap h f)
    (nil : s.reg 0 = .nil) {j : Option ℕ} (ptr : s.reg i = optPtr j)
    (valid : ∀ k ∈ j, ∃ o ∈ owners x, o.addr = k) (ia : i ≠ a) :
    ∃ p q, (inspectOwner i a b).exec s = some ((s.put a p).put b q) ∧ Adjacent h (s.reg i) p q := by
  cases j with
  | none =>
    exact ⟨.nil,.nil,by simp [inspectOwner,Step.exec,ptr,nil,optPtr],.inl ⟨ptr,rfl,rfl⟩⟩
  | some k =>
    obtain ⟨o,m,rfl⟩ := valid k rfl
    obtain ⟨z,m,n⟩ := List.mem_filterMap.mp m
    obtain ⟨_,_,_,_,_,_,_,_,_,row,lk,_⟩ := geo.owners z m o n
    exact ⟨row 6,row 7,by simp [inspectOwner,Step.exec,Store.put,ia,ptr,nil,optPtr,sp.read lk],
      .inr ⟨_,_,ptr,lk,rfl,rfl⟩⟩

def fetch : Step 124 10 := .seqList [
  .clear 0,.read 2 3 1,.read 2 1 3,.read 2 6 16,.read 16 0 4,.read 16 1 5]

theorem fetch_exec {a : Anchors} {lo hi : Loc} {d : Bool}
    (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (near : DisjointCoreFront.Neighbors x d a lo hi) (sp : Split s.heap h f)
    (ptr : s.reg 2 = .ptr a.pivot.addr) :
    ∃ t, fetch.exec s = some t ∧ t.heap = s.heap ∧ t.reg 0 = .nil ∧
      t.reg 1 = .ptr lo.addr ∧ t.reg 2 = .ptr a.pivot.addr ∧ t.reg 3 = .ptr hi.addr ∧
      t.reg 4 = optPtr (tab a.pivot).contactLeft ∧ t.reg 5 = optPtr (tab a.pivot).contactRight ∧
      t.reg 31 = s.reg 31 := by
  obtain ⟨pre,post,eq⟩ := near.span
  have lt : pre.length+1 < (x.lane d).length := by simp [eq]
  have atP : (x.lane d)[pre.length+1] = a.pivot := by simp [eq,List.getElem_append_right]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [atP] at lk
  have m : a.pivot ∈ x.all := inAll (b:=d) (by simp [eq])
  have loc := view_read live ov m (live.placed.loc _ (List.mem_toFinset.mpr m) _ lk)
  obtain ⟨row,rd,left,right⟩ := (viewed live ov m).2
  let u := (((s.put 0 .nil).put 1 (.ptr lo.addr)).put 3 (.ptr hi.addr)).put 16 (.ptr (tab a.pivot).addr)
  refine ⟨(u.put 4 (optPtr (tab a.pivot).contactLeft)).put 5 (optPtr (tab a.pivot).contactRight),
    ?_,rfl,rfl,rfl,ptr,rfl,rfl,rfl,rfl⟩
  have before : prev ((x.lane d).map Loc.addr) (pre.length+1) = .ptr lo.addr := by
    rw [prev,eq,List.map_append,List.map_cons,←List.singleton_append,
      ←List.append_assoc,show pre.length+1 = (pre.map Loc.addr ++ [lo.addr]).length by simp,
      List.take_left]
    simp [optPtr]
  have after : next ((x.lane d).map Loc.addr) (pre.length+1) = .ptr hi.addr := by
    rw [next,eq,List.map_append,List.getElem?_append_right (by simp;omega)]
    simp [optPtr,show pre.length+1+1-pre.length = 2 by omega]
  rw [before,after] at loc
  simp +decide [fetch,Step.seqList,Step.exec,Store.put,ptr,sp.read loc,sp.read rd,left,right,u,
    viewLoc,pinned,locRow]


end Extract

end DCH.Unified.Merger.SpineCore
