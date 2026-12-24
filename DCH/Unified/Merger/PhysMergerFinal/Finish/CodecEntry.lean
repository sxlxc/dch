module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecGone
import Mathlib.Tactic

/-! Reading incidence slots and neighbor addresses requires no pointer at the deep marker. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

structure Picks (w : Fin 16 → Word) (x : Data) (lo pivot hi : Loc) (pkt : Word) : Prop where
  packet : w 0 = pkt
  pivotPtr : w 1 = .ptr pivot.addr
  before : w 2 = .ptr lo.addr
  after : w 3 = .ptr hi.addr
  exactOwners : damaged w = (damageOwners x lo pivot hi).image OwnerRec.addr

theorem Inside.read {s : Machine} (inside : Inside root I J K G u b flip p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg 2 = .ptr a.pivot.addr) :
    ∃ t, (readCandidates.toRoutine 0).Runs s t 32 s.size ∧ low t = low s ∧
      Picks (bank t) x lo a.pivot hi (s.reg 1) := by
  obtain ⟨_,_,_,_,_,_,post_⟩ := inside.slab
  obtain ⟨_,_,tab,live,ov⟩ := post_.full inside.complete
  have near := post_.near
  have lay := inside.layout
  have ends := inside.ends
  have mask := inside.packed
  obtain ⟨pre,post,eq⟩ := near.span
  have lt : pre.length+1 < (x.lane b).length := by simp [eq]
  have atP : (x.lane b)[pre.length+1] = a.pivot := by simp [eq,List.getElem_append_right]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes b).cells _ lt
  rw [atP] at lk
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
  have ml : lo ∈ x.all := inAll (b:=b) (by simp [eq])
  have mr : hi ∈ x.all := inAll (b:=b) (by simp [eq])
  have loc := loc_read live ov mp (live.placed.loc _ (List.mem_toFinset.mpr mp) _ lk)
  have before : prev ((x.lane b).map Loc.addr) (pre.length+1) = .ptr lo.addr := by
    rw [prev,eq,List.map_append,List.map_cons,←List.singleton_append,
      ←List.append_assoc,show pre.length+1 = (pre.map Loc.addr ++ [lo.addr]).length by simp,
      List.take_left]
    simp [optPtr]
  have after : next ((x.lane b).map Loc.addr) (pre.length+1) = .ptr hi.addr := by
    rw [next,eq,List.map_append,List.getElem?_append_right (by simp;omega)]
    simp [optPtr,show pre.length+1+1-pre.length = 2 by omega]
  rw [before,after] at loc
  obtain ⟨left,ll,_,il,_⟩ := (vertex live ov ml).loc
  obtain ⟨right,lr,_,ir,_⟩ := (vertex live ov mr).loc
  obtain ⟨_,rl,fl⟩ := ov.read (live.placed.rows lo (List.mem_toFinset.mpr ml))
  obtain ⟨_,rp,fp⟩ := ov.read (live.placed.rows a.pivot (List.mem_toFinset.mpr mp))
  obtain ⟨_,rr,fr⟩ := ov.read (live.placed.rows hi (List.mem_toFinset.mpr mr))
  let u := (((s.put 124 (s.reg 1)).put 125 (.ptr a.pivot.addr)).put 126 (.ptr lo.addr)).put 127 (.ptr hi.addr)
  let v := ((u.put 128 (.ptr (tab lo).addr)).put 129 (.ptr (tab a.pivot).addr)).put 130 (.ptr (tab hi).addr)
  obtain ⟨row,read,_,_⟩ := (of_layout (x:=x) (root:=root) (h:=h) lay ends).cell b
    (pre++[lo]) a.pivot (hi::post) (by simp [eq])
  have rowEq := Option.some.inj (read.symm.trans loc)
  let mark (i) (z : Row) := compress (Deep x) i z 7
  let w := ((v.put 131 (mark lo.addr left)).put 132 (mark a.pivot.addr row)).put 133
    (mark hi.addr right)
  let t := (((((w.put 134 (incidentRow (tab a.pivot) 0)).put 135 (incidentRow (tab a.pivot) 1)).put
    136 (incidentRow (tab lo) 2)).put 137 (incidentRow (tab a.pivot) 2)).put
    138 (incidentRow (tab a.pivot) 3)).put 139 (incidentRow (tab hi) 3)
  have actual := sp.read (mask.read read)
  have prev : row 3 = .ptr lo.addr := by rw [rowEq];rfl
  have nxt : row 1 = .ptr hi.addr := by rw [rowEq];rfl
  have center : row 6 = .ptr (tab a.pivot).addr := by rw [rowEq];rfl
  have ev : readCandidates.exec s = some t := by
    simp +decide [readCandidates,Step.seqList,Step.exec,Store.put,ptr,actual,
      sp.read (mask.read ll),sp.read (mask.read lr),il,ir,prev,nxt,center,
      sp.read (mask.read rl),sp.read (mask.read rp),sp.read (mask.read rr),
      fl 2 (by decide),fp 0 (by decide),fp 1 (by decide),fp 2 (by decide),fp 3 (by decide),
      fr 3 (by decide),t,w,v,u,mark,compress_other (k:=0) (by decide),
      compress_other (k:=1) (by decide),compress_other (k:=2) (by decide),
      compress_other (k:=3) (by decide),compress_other (k:=6) (by decide)]
  have run := (Step.sound _ 0 ev).1
  rw [show readCandidates.allocs = 0 by decide,Nat.add_zero] at run
  refine ⟨t,run.mono (by decide) le_rfl,?_,rfl,rfl,rfl,rfl,?_⟩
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

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
