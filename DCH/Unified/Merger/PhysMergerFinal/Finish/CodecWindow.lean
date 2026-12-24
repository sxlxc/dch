module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDamage
import Mathlib.Tactic

/-! The upper hull is padded on both sides of every retiring locator. Save both neighbors before releasing the row. -/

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

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}


variable {win_ : DisjointCoreBack.Hull.Window}

structure Interval (x : Data) (root i : ℕ) (h : Heap) (win : DisjointCoreBack.Hull.Window) : Prop where
  rootAt : win.root = root
  pivot : ∃ r, h.lookup i = some r ∧ r 8 = .ptr win.pre ∧ r 9 = .ptr win.post
  head : ∃ r, h.lookup root = some r ∧ r 8 = win.head
  old : ∃ l r, x.hull.map Loc.addr = l ++ win.pre :: i :: win.post :: r
  top : win.head = front (x.hull.map Loc.addr)

private theorem padded_cut (logic : Logical x I K u) (m : p ∈ I.visible) :
    ∃ (l r : List ℕ) (a c : ℕ),
      x.hull.map Loc.addr = l ++ a :: u p :: c :: r := by
  obtain ⟨a,b,c,d,e,f,_,_,eq⟩ := logic.publicOrder
  obtain ⟨l,r,shape⟩ := List.append_of_mem m
  rw [eq,shape,List.map_append,List.map_cons,←List.append_assoc,List.append_assoc _ (u p :: _),
    List.cons_append]
  generalize nl : [a.addr,b.addr,c.addr] ++ l.map u = left
  generalize nr : r.map u ++ [d.addr,e.addr,f.addr] = right
  cases left using List.reverseRecOn with
  | nil => simp at nl
  | append_singleton left a =>
    cases right with
    | nil => simp at nr
    | cons b right => exact ⟨left,right,a,b,by
        simpa using congrArg₂ (· ++ ·) nl (congrArg (List.cons (u p)) nr)⟩

private theorem neighbors {l r : List ℕ} {a c : ℕ}
    (nd : (x.hull.map Loc.addr).Nodup)
    (shape : x.hull.map Loc.addr = l ++ a :: v.addr :: c :: r)
    {z t : Word} (ports : x.hullLinks v z t) :
    z = .ptr a ∧ t = .ptr c := by
  let ids := x.hull.map Loc.addr
  have shape' : ids = (l ++ [a]) ++ v.addr :: c :: r := by simp [shape,ids]
  have mem : v.addr ∈ ids := by simp [shape']
  rw [Data.hullLinks,ite_eq_left mem] at ports
  have hi : (l ++ [a]).length < ids.length := by simp [shape']
  have idx := nd.idxOf_getElem _ hi
  have pt : ids[(l ++ [a]).length] = v.addr := by simp [shape']
  change ids.idxOf ids[(l ++ [a]).length] = _ at idx
  rw [pt] at idx
  have prev_ : prev ids (ids.idxOf v.addr) = .ptr a := by
    rw [idx,prev,shape',List.take_left,List.getLast?_concat];rfl
  have next_ : DisjointCore.next ids (ids.idxOf v.addr) = .ptr c := by
    rw [idx,DisjointCore.next,shape',List.getElem?_append_right (by omega)]
    simp [optPtr]
  exact ⟨ports.1.trans prev_,ports.2.trans next_⟩


theorem Inside.window (w : Inside root I J K G u b flip p pkt h g x a lo hi) :
    ∃ win, Interval x root (u p) g win := by
  obtain ⟨_,_,_,_,_,_,before⟩ := w.slab
  obtain ⟨_,_,_,live,ov⟩ := before.input
  obtain ⟨l,r,j,k,shape⟩ := padded_cut before.logical w.call.pivot.1
  have nd := live.graph.simple
  refine ⟨⟨root,j,k,front (x.hull.map Loc.addr)⟩,rfl,?_,⟨_,w.packed.read before.header,
    compress_other (by decide)⟩,⟨l,r,shape⟩,rfl⟩
  obtain ⟨pre,post,cut⟩ := before.near.span
  have present : a.pivot ∈ x.lane b := by simp [cut]
  have mv := inAll present
  obtain ⟨i,hi,at_⟩ := List.mem_iff_getElem.mp present
  obtain ⟨_,_,_,z,t,ports,rd⟩ := (live.graph.lanes b).cells i hi
  rw [at_] at ports rd
  obtain ⟨lo,hi⟩ := neighbors nd (l:=l) (r:=r) (a:=j) (c:=k)
    (v:=a.pivot) (by rw [before.pivot];exact shape) ports
  rw [←before.pivot]
  exact ⟨_,w.packed.read (Extract.view_read live ov mv (live.placed.loc _ (List.mem_toFinset.mpr mv) _ rd)),
    (compress_other (by decide)).trans lo,(compress_other (by decide)).trans hi⟩


def capture : Step (140+R_win) 10 := .seqList [
  .copy (main 0) (main 2),.read (main 0) 8 (main 6),.read (main 0) 9 (main 7),
  .read (main 9) 8 (main 8)]

theorem capture_runs (sp : Split s.heap g f) (old : Interval x root (u p) g win_)
    (ptr : s.reg (main 0) = .ptr (u p)) (top : s.reg (main 9) = .ptr root) :
    ∃ v, (capture.toRoutine (main 19)).Runs s v 7 s.size ∧ v.heap = s.heap ∧
      v.reg (main 1) = s.reg (main 1) ∧ v.reg (main 2) = .ptr (u p) ∧
      v.reg (main 6) = .ptr win_.pre ∧ v.reg (main 7) = .ptr win_.post ∧
      v.reg (main 8) = win_.head ∧ v.reg (main 9) = .ptr root := by
  obtain ⟨_,rd,left,right⟩ := old.pivot
  obtain ⟨_,lk,head⟩ := old.head
  let v := (((s.put (main 2) (.ptr (u p))).put (main 6) (.ptr win_.pre)).put
    (main 7) (.ptr win_.post)).put (main 8) win_.head
  have ev : capture.exec s = some v := by
    simp +decide [capture,Step.seqList,Step.exec,Store.put,ptr,top,sp.read rd,sp.read lk,left,
      right,head,v]
  refine ⟨v,(Step.sound _ _ ev).1,rfl,?_⟩
  simp +decide [v,Store.put,top]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
