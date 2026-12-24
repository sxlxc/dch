module
public import DCH.Unified.Merger.SpineFront.Slab
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract
open FingerTree24Mut (Step)
abbrev Machine := Store 140 10
abbrev low (s : Machine) := s.base (R:=124) (K:=16)
abbrev bank (s : Machine) := s.extra (R:=124) (K:=16)

def readCandidates : Step 140 10 := .seqList [
  .copy 1 124,.copy 2 125,.read 2 3 126,.read 2 1 127,
  .read 126 6 128,.read 2 6 129,.read 127 6 130,
  .read 126 7 131,.read 2 7 132,.read 127 7 133,
  .read 129 0 134,.read 129 1 135,.read 128 2 136,.read 129 2 137,.read 129 3 138,.read 130 3 139]

def damaged (w : Fin 16 → Word) :=
  (addressSet (w 10) ∪ addressSet (w 11)) ∪
    ((addressSet (w 12) ∪ addressSet (w 13)) ∪ (addressSet (w 14) ∪ addressSet (w 15)))

structure Candidates (w : Fin 16 → Word) (x : Data) (lo pivot hi : Loc) (pkt : Word) : Prop where
  packet : w 0 = pkt
  pivotPtr : w 1 = .ptr pivot.addr
  before : w 2 = .ptr lo.addr
  after : w 3 = .ptr hi.addr
  west : w 7 = optPtr lo.shortcut
  center : w 8 = optPtr pivot.shortcut
  east : w 9 = optPtr hi.shortcut
  exactOwners : damaged w = (damageOwners x lo pivot hi).image OwnerRec.addr

variable {s : Machine} {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {a : Anchors} {lo hi : Loc} {b : Bool}

theorem readCandidates_runs (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (plain : Decoded h lo a.pivot hi)
    (sp : Split s.heap h f)
    (ptr : s.reg 2 = .ptr a.pivot.addr) :
    ∃ t, (readCandidates.toRoutine 0).Runs s t 32 s.size ∧ low t = low s ∧
      Candidates (bank t) x lo a.pivot hi (s.reg 1) := by
  obtain ⟨pre,post,eq⟩ := near.span
  have lt : pre.length+1 < (x.lane b).length := by simp [eq]
  have atP : (x.lane b)[pre.length+1] = a.pivot := by simp [eq,List.getElem_append_right]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes b).cells _ lt
  rw [atP] at lk
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
  have ml : lo ∈ x.all := inAll (b:=b) (by simp [eq])
  have mr : hi ∈ x.all := inAll (b:=b) (by simp [eq])
  have loc := hot_read live ov mp (plain _ (by simp)) lk
  have before : prev ((x.lane b).map Loc.addr) (pre.length+1) = .ptr lo.addr := by
    rw [prev,eq,List.map_append,List.map_cons,←List.singleton_append,
      ←List.append_assoc,show pre.length+1 = (pre.map Loc.addr ++ [lo.addr]).length by simp,
      List.take_left]
    simp [optPtr]
  have after : next ((x.lane b).map Loc.addr) (pre.length+1) = .ptr hi.addr := by
    rw [next,eq,List.map_append,List.getElem?_append_right (by simp;omega)]
    simp [optPtr,show pre.length+1+1-pre.length = 2 by omega]
  rw [before,after] at loc
  obtain ⟨_,ll,_,il,cl⟩ := (vertexAt live ov ml (plain _ (by simp))).loc
  obtain ⟨_,lr,_,ir,cr⟩ := (vertexAt live ov mr (plain _ (by simp))).loc
  obtain ⟨_,rl,fl⟩ := ov.read (live.placed.rows lo (List.mem_toFinset.mpr ml))
  obtain ⟨_,rp,fp⟩ := ov.read (live.placed.rows a.pivot (List.mem_toFinset.mpr mp))
  obtain ⟨_,rr,fr⟩ := ov.read (live.placed.rows hi (List.mem_toFinset.mpr mr))
  let u := (((s.put 124 (s.reg 1)).put 125 (.ptr a.pivot.addr)).put 126 (.ptr lo.addr)).put 127 (.ptr hi.addr)
  let v := ((u.put 128 (.ptr (tab lo).addr)).put 129 (.ptr (tab a.pivot).addr)).put 130 (.ptr (tab hi).addr)
  let w := ((v.put 131 (optPtr lo.shortcut)).put 132 (optPtr a.pivot.shortcut)).put 133 (optPtr hi.shortcut)
  let t := (((((w.put 134 (incidentRow (tab a.pivot) 0)).put 135 (incidentRow (tab a.pivot) 1)).put
    136 (incidentRow (tab lo) 2)).put 137 (incidentRow (tab a.pivot) 2)).put
    138 (incidentRow (tab a.pivot) 3)).put 139 (incidentRow (tab hi) 3)
  have ev : readCandidates.exec s = some t := by
    simp +decide [readCandidates,Step.seqList,Step.exec,Store.put,ptr,sp.read loc,pinned,locRow,
      sp.read ll,sp.read lr,il,ir,cl,cr,sp.read rl,sp.read rp,sp.read rr,fl 2 (by decide),
      fp 0 (by decide),fp 1 (by decide),fp 2 (by decide),fp 3 (by decide),fr 3 (by decide),t,w,v,u]
  have run := (Step.sound _ 0 ev).1
  rw [show readCandidates.allocs = 0 by decide,Nat.add_zero] at run
  refine ⟨t,run.mono (by decide) le_rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · unfold low Store.base
    congr 1
    funext i
    simp only [t,w,v,u,Store.put]
    have dis (j : Fin 140) (m : 124 ≤ j.val) : Fin.castAdd 16 i ≠ j := by
      intro e;have h := congrArg Fin.val e; simp only [Fin.val_castAdd] at h;omega
    simp (disch := apply dis;decide) only [Function.update_of_ne]
  change (addressSet (optPtr (tab a.pivot).contactLeft) ∪ addressSet (optPtr (tab a.pivot).contactRight)) ∪
    ((addressSet (optPtr (tab lo).sourceLeft) ∪ addressSet (optPtr (tab a.pivot).sourceLeft)) ∪
     (addressSet (optPtr (tab a.pivot).sourceRight) ∪ addressSet (optPtr (tab hi).sourceRight))) = _
  have l := live.owners _ ml
  have m := live.owners _ mp
  have r := live.owners _ mr
  simp only [addressSet_opt,m.left,m.right,l.before,m.before,m.after,r.after,
    damageOwners,incidentOwners,crossingOwners,Finset.image_union]

end DCH.Unified.Merger.SpineFront
