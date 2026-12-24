module
public import DCH.Unified.Merger.SpineFront.OwnerRead
import Mathlib.Tactic

/-! Save the two old mixed-edge contacts and four affected source records before
the owner index is cleared. A record can occur in several input slots. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath Extract
open FingerTree24Mut (Step)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev Bank := Store 32 10
abbrev Words := Fin 32 → Word

def slot (j : Fin 6) (k : Fin 4) : Fin 32 := ⟨8+4*j.val+k.val,by omega⟩

def prep : Step 32 10 := .seqList [
  .read 0 5 1,.read 0 3 2,.read 0 1 3,.read 2 6 4,.read 0 6 5,.read 3 6 6,
  .read 5 0 11,.read 5 1 15,.read 4 2 19,.read 5 2 23,.read 5 3 27,.read 6 3 31,
  .read 2 5 2,.read 3 5 3,.clear 4]

variable {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {a : Anchors} {lo hi : Loc} {b : Bool} {s t : Bank} {v : Loc}
  {I : Inputs} {K : Finset Point} {u : Name}

theorem locator (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (m : v ∈ x.all) : ∃ r, h.lookup v.addr = some r ∧ r 5 = .ptr v.node ∧
      r 6 = .ptr (tab v).addr := by
  obtain ⟨d,md⟩ : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp md
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells k hk
  exact ⟨_,view_read live ov m (live.placed.loc _ (List.mem_toFinset.mpr m) _ lk),rfl,rfl⟩

structure Nodes (w : Words) (lo p hi : Loc) : Prop where
  center : w 1 = .ptr p.node
  left : w 2 = .ptr lo.node
  right : w 3 = .ptr hi.node
  zero : w 4 = .nil

theorem prep_exec (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (sp : Split s.heap h f)
    (ptr : s.reg 0 = .ptr a.pivot.addr) :
    ∃ t, prep.exec s = some t ∧ t.heap = s.heap ∧ Nodes t.reg lo a.pivot hi ∧
      (∀ j, t.reg (slot j 3) = .nil ∨ ∃ o ∈ damageOwners x lo a.pivot hi, t.reg (slot j 3) = .ptr o.addr) ∧
      ∀ o ∈ damageOwners x lo a.pivot hi, ∃ j, t.reg (slot j 3) = .ptr o.addr := by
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
  obtain ⟨_,ll,cl,il⟩ := locator live ov ml
  obtain ⟨_,lr,cr,ir⟩ := locator live ov mr
  obtain ⟨_,rl,fl⟩ := ov.read (live.placed.rows lo (List.mem_toFinset.mpr ml))
  obtain ⟨_,rp,fp⟩ := ov.read (live.placed.rows a.pivot (List.mem_toFinset.mpr mp))
  obtain ⟨_,rr,fr⟩ := ov.read (live.placed.rows hi (List.mem_toFinset.mpr mr))
  let u := ((s.put 1 (.ptr a.pivot.node)).put 2 (.ptr lo.addr)).put 3 (.ptr hi.addr)
  let w := ((u.put 4 (.ptr (tab lo).addr)).put 5 (.ptr (tab a.pivot).addr)).put 6 (.ptr (tab hi).addr)
  let t := (((((w.put 11 (incidentRow (tab a.pivot) 0)).put 15 (incidentRow (tab a.pivot) 1)).put
    19 (incidentRow (tab lo) 2)).put 23 (incidentRow (tab a.pivot) 2)).put
    27 (incidentRow (tab a.pivot) 3)).put 31 (incidentRow (tab hi) 3)
  let out := ((t.put 2 (.ptr lo.node)).put 3 (.ptr hi.node)).put 4 .nil
  have ev : prep.exec s = some out := by
    simp +decide [prep,Step.seqList,Step.exec,Store.put,ptr,sp.read loc,viewLoc,pinned,locRow,
      sp.read ll,sp.read lr,il,ir,cl,cr,sp.read rl,sp.read rp,sp.read rr,fl 2 (by decide),
      fp 0 (by decide),fp 1 (by decide),fp 2 (by decide),fp 3 (by decide),fr 3 (by decide),out,t,w,u]
  let v : InitLane.Wide := ⟨fun _ => .nil,s.heap⟩
  let y := loaded v (tab lo) (tab a.pivot) (tab hi)
  have at_ (j : Fin 6) : out.reg (slot j 3) = y.reg (ownerPort j) := by fin_cases j <;> rfl
  have hit (i) : Word.ptr i ∈ ownerWords y DisjointCoreWindow.ports ↔
      i ∈ (damageOwners x lo a.pivot hi).image OwnerRec.addr := by
    rw [port_mem,←loaded_img (a:=a) live.origin.choose_spec.1 v ml mp mr]
  refine ⟨_,ev,rfl,⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro j
    rw [at_]
    obtain ⟨_|i,word⟩ := loaded_opt v (tab lo) (tab a.pivot) (tab hi) j
    · exact .inl word
    have mem : j ∈ DisjointCoreWindow.ports := by fin_cases j <;> decide
    obtain ⟨o,mo,rfl⟩ := Finset.mem_image.mp ((hit i).mp (List.mem_map.mpr ⟨_,mem,word⟩))
    exact .inr ⟨o,mo,word⟩
  intro o m
  obtain ⟨j,_,eq⟩ := List.mem_map.mp ((hit o.addr).mpr (Finset.mem_image.mpr ⟨o,m,rfl⟩))
  exact ⟨j,(at_ j).trans eq⟩

end DCH.Unified.Merger.PhysMergerFinal.Cost
