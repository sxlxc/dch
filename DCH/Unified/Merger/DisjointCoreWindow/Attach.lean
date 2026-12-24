module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontRows
public import DCH.Unified.Merger.DisjointCoreWindow.Survivors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open TieBookWrapper (Mem)

structure Attached (D : Directory) (b : Bool) (xs : List Point) (lo hi : Loc)
    (h f : Heap) (s t : Wide) : Prop where
  layout : ∃ v : Wide, ∃ (vs : List Loc) (ads : List ℕ) (ys : List (Loc × IncidentRec)) (w : Heap) (e : Option Endpoints),
    let u := v.base (R:=16) (K:=19)
    PatchRows D b false xs (h ∪ f) u ∧ vs.map Loc.point = packet false b xs ∧
    PatchAccess u (h ∪ f) vs ads ∧ IncidentLane.Book v.heap s.heap (s.reg 4) ys ∧
    ys.map Prod.fst = vs.reverse ∧ Split s.heap w (h ∪ f) ∧ w.keys.card = 4 * xs.length ∧
    Ends s w (vs.map Loc.addr) ads e ∧ Split t.heap (linked (w ∪ h) (pins lo) (pins hi) e) f

variable {D : Directory} {b : Bool} {xs : List Point} {s t : Wide} {lo hi : Loc}
  {a : Anchors} {u : IncidentRec} {h f : Heap}

theorem attach_runs (made : Replaced D xs a u h f s t)
    (dis : (stripped a u h).Disjoint f)
    (left : (pins lo).live (stripped a u h)) (right : (pins hi).live (stripped a u h))
    (src : (pins lo).atPorts t 22 17) (dst : (pins hi).atPorts t 23 18) :
    ∃ z, (linkPacket.toRoutine 8).Runs t z 20 t.size ∧
      Attached D a.pivot.side xs lo hi (stripped a u h) f t z ∧
      z.heap.keys = t.heap.keys ∧ (∀ j : Fin 35, j ≠ 6 → j ≠ 7 → z.reg j = t.reg j) := by
  obtain ⟨v,rows,res,idx⟩ := made.built
  obtain ⟨w,sp,sz,sub⟩ := idx.frame rows
  obtain ⟨vs,ads,ys,pts,acc,bk,order⟩ := idx.rows
  obtain ⟨e,ends⟩ := acc.ends (t:=t) bk order res.head sub
  have frame : Split t.heap (w ∪ stripped a u h) f :=
    ⟨sp.eq.trans Finmap.union_assoc.symm,
      rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp sp.sep).2,dis⟩⟩
  have inc {p : Pair} (m : p.live (stripped a u h)) : p.live (w ∪ stripped a u h) :=
    ⟨Finmap.mem_union.mpr (.inr m.1),Finmap.mem_union.mpr (.inr m.2)⟩
  obtain ⟨z,run,out,keep⟩ := linkPacket_runs frame (fun _ m => Finmap.mem_union.mpr (.inl m))
    ends res.index.nil (inc left) (inc right) src dst
  refine ⟨z,run,⟨v,vs,ads,ys,w,e,rows,pts,acc,bk,order,sp,sz,ends,out⟩,?_,keep⟩
  rw [frame.eq,out.eq]
  ext
  simp only [Finmap.mem_keys,Finmap.mem_union]
  rw [← Finmap.mem_keys,linked_keys,Finmap.mem_keys,Finmap.mem_union]

end DCH.Unified.Merger.DisjointCoreWindow
