module
public import DCH.Unified.Merger.SpineFront.OwnerRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath Extract
open FingerTree24Mut (Step)
def raw : List Port := [40,41,42,43,44,45]
def sample : Step 124 10 := .seqList [
  .clear 0,.read 2 2 4,.read 2 5 46,.read 2 3 6,.read 2 1 7,
  .read 6 6 8,.read 2 6 9,.read 7 6 10,
  .read 9 0 40,.read 9 1 41,.read 8 2 42,.read 9 2 43,.read 9 3 44,.read 10 3 45]

variable {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {a : Anchors} {lo hi : Loc} {b : Bool} {s : State}

theorem sample_exec (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (sp : Split s.heap h f)
    (ptr : s.reg 2 = .ptr a.pivot.addr) :
    ∃ t, sample.exec s = some t ∧ t.heap = s.heap ∧ t.reg 0 = .nil ∧ t.reg 31 = s.reg 31 ∧
      t.reg 4 = .ptr a.pivot.cache ∧ t.reg 46 = .ptr a.pivot.node ∧ t.reg 9 = .ptr (tab a.pivot).addr ∧
      (∀ j ∈ raw, OwnerInput x (t.reg j)) ∧
      ∀ i, Word.ptr i ∈ raw.map t.reg ↔ i ∈ (damageOwners x lo a.pivot hi).image OwnerRec.addr := by
  obtain ⟨pre,post,eq⟩ := near.span
  have lt : pre.length+1 < (x.lane b).length := by simp [eq]
  have atP : (x.lane b)[pre.length+1] = a.pivot := by simp [eq,List.getElem_append_right]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes b).cells _ lt
  rw [atP] at lk
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
  have ml : lo ∈ x.all := inAll (b:=b) (by simp [eq])
  have mr : hi ∈ x.all := inAll (b:=b) (by simp [eq])
  have loc := view_read live ov mp (live.placed.loc _ (List.mem_toFinset.mpr mp) _ lk)
  have before : prev ((x.lane b).map Loc.addr) (pre.length+1) = .ptr lo.addr := by
    rw [prev,eq,List.map_append,List.map_cons,←List.singleton_append,
      ←List.append_assoc,show pre.length+1 = (pre.map Loc.addr ++ [lo.addr]).length by simp,
      List.take_left]
    simp [optPtr]
  have after : next ((x.lane b).map Loc.addr) (pre.length+1) = .ptr hi.addr := by
    rw [next,eq,List.map_append,List.getElem?_append_right (by simp;omega)]
    simp [optPtr,show pre.length+1+1-pre.length = 2 by omega]
  rw [before,after] at loc
  obtain ⟨_,ll,_,il,cl⟩ := (viewed live ov ml).1
  obtain ⟨_,lr,_,ir,cr⟩ := (viewed live ov mr).1
  obtain ⟨_,rl,fl⟩ := ov.read (live.placed.rows lo (List.mem_toFinset.mpr ml))
  obtain ⟨_,rp,fp⟩ := ov.read (live.placed.rows a.pivot (List.mem_toFinset.mpr mp))
  obtain ⟨_,rr,fr⟩ := ov.read (live.placed.rows hi (List.mem_toFinset.mpr mr))
  let u := ((((s.put 0 .nil).put 4 (.ptr a.pivot.cache)).put 46 (.ptr a.pivot.node)).put 6 (.ptr lo.addr)).put 7 (.ptr hi.addr)
  let w := ((u.put 8 (.ptr (tab lo).addr)).put 9 (.ptr (tab a.pivot).addr)).put 10 (.ptr (tab hi).addr)
  let t := (((((w.put 40 (incidentRow (tab a.pivot) 0)).put 41 (incidentRow (tab a.pivot) 1)).put
    42 (incidentRow (tab lo) 2)).put 43 (incidentRow (tab a.pivot) 2)).put
    44 (incidentRow (tab a.pivot) 3)).put 45 (incidentRow (tab hi) 3)
  have ev : sample.exec s = some t := by
    simp +decide [sample,Step.seqList,Step.exec,Store.put,ptr,sp.read loc,viewLoc,pinned,locRow,
      sp.read ll,sp.read lr,il,ir,sp.read rl,sp.read rp,sp.read rr,fl 2 (by decide),
      fp 0 (by decide),fp 1 (by decide),fp 2 (by decide),fp 3 (by decide),fr 3 (by decide),t,w,u]
  let v : InitLane.Wide := ⟨fun _ => .nil,s.heap⟩
  let y := loaded v (tab lo) (tab a.pivot) (tab hi)
  have same : raw.map t.reg = ownerWords y DisjointCoreWindow.ports := rfl
  have hit (i) : Word.ptr i ∈ raw.map t.reg ↔
      i ∈ (damageOwners x lo a.pivot hi).image OwnerRec.addr := by
    rw [same,port_mem,←loaded_img (a:=a) live.origin.choose_spec.1 v ml mp mr]
  refine ⟨_,ev,rfl,rfl,rfl,rfl,rfl,rfl,?_,hit⟩
  intro j m
  have n := List.mem_map_of_mem (f:=t.reg) m
  rw [same] at n
  obtain ⟨k,_,e⟩ := List.mem_map.mp n
  obtain ⟨_|i,word⟩ := loaded_opt v (tab lo) (tab a.pivot) (tab hi) k
  · exact .inl (e.symm.trans word)
  have eq : t.reg j = .ptr i := e.symm.trans word
  obtain ⟨o,mo,rfl⟩ := Finset.mem_image.mp ((hit i).mp (eq ▸ List.mem_map_of_mem m))
  exact .inr ⟨_,owners_mem mo,eq⟩

end Crossing

end DCH.Unified.Merger.SpineFront
