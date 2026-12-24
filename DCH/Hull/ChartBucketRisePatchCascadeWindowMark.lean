module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRetire
public import DCH.Hull.ChartSlotOwnerStep
import Mathlib.Tactic

/-! Store a persistent chunk marker in the third spare owner field. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

/-- A fresh report needs exactly one tag per point. The tag is the
owner of the last point, hence a live row and not a packet address.
Owner fields 0 and 1 locate the primary occurrence, 2 and 4 are reserved
for historical visibility and the return link to the ticket. -/
structure Labelled (g : Point → ℕ) (book : Rows 6) (piece : Piece) : Prop where
  label : ∀p∈piece.points,∃row,book.lookup (g p)=some row ∧ row 3=.ptr (g piece.last)

structure Mark (g : Point → ℕ) (ps : List Point) (tag : Word) (book next : Rows 6) : Prop where
  keys : next.keys=book.keys
  rows : ∀i,next.lookup i=if i∈ps.map g then
    (book.lookup i).map (fun v => Function.update v 3 tag) else book.lookup i

theorem Mark.keep (e : Mark g ps tag book next) : Blocks.Rewrite book next (ps.map g) := by
  refine ⟨e.keys,fun i off => (e.rows i).trans (ite_eq_right off),?_⟩
  intro i v hit
  rw [e.rows,hit];split <;> exact ⟨_,rfl,rfl⟩

theorem Mark.prepend (old : book.lookup (g p)=some x)
    (changed : Mark g ps tag (book.insert (g p) (Function.update x 3 tag)) after) :
    Mark g (p::ps) tag book after := by
  have patch : Blocks.Rewrite book (book.insert (g p) (Function.update x 3 tag)) [g p] :=
    Blocks.Rewrite.patch old rfl
  refine ⟨changed.keys.trans patch.keys,?_⟩
  intro i;rw [changed.rows]
  by_cases same : i=g p
  · subst i; simp [old]
  · simp [same,Finmap.lookup_insert_of_ne _ same]

def Stack (c : Config) (w : Rows 6) : Word → List Point → Prop
  | a,[] => a=.nil
  | a,p::ps => ∃i row,a=.ptr i ∧ w.lookup i=some row ∧ row 1=incidence c p ∧ Stack c w (row 0) ps

def stamp : Note := .seq (ops [.read 0 1 1,.read 1 3 1,.write 1 3 8,.read 0 0 0]) flag
def stampAll : Code37 := .repeatWhile test 0 (stamp.code 0)

theorem stamp_runs (ok : Layout book w frame s) (on_ : Guard s)
    (src : Stack c w (s.reg 0) (p::ps))
    (addr : Origin c g frame p) (here : g p∈book) :
    ∃t v,(stamp.code 0).Runs s t 11 s.size ∧
      Layout (book.insert (g p) (Function.update v 3 (s.reg 8))) w frame t ∧
      book.lookup (g p)=some v ∧ Held s t ∧ Guard t ∧ Stack c w (t.reg 0) ps := by
  obtain ⟨i,v,ptr,hit,line,rest⟩ := src
  obtain ⟨r,cell,ref⟩ := addr
  obtain ⟨z,found⟩ := Finmap.mem_iff.mp here
  let k := book.insert (g p) (Function.update z 3 (s.reg 8))
  let t : Desk := ⟨((s.put 1 (.ptr (g p))).put 0 (v 0)).reg,k ∪ (w ∪ frame)⟩
  have edit : Blocks.Rewrite book k [g p] := Blocks.Rewrite.patch found rfl
  have lay : Layout k w frame t := ⟨rfl,edit.away ok.apart,ok.dis⟩
  have hh : (s.heap.insert (g p) (Function.update z 3 (s.reg 8))).lookup i=some v := by
    rw [ok.heap,Finmap.insert_union];exact lay.saved hit
  have ev : (ops [.read 0 1 1,.read 1 3 1,.write 1 3 8,.read 0 0 0]).exec s=some t := by
    simp [ops,Script.exec,Atom.exec,Store.put,ptr,ok.saved hit,line,incidence,
      ok.resident cell,ref,ok.lookup found,hh,t,k,←Finmap.insert_union,←ok.heap]
  have test_ := marked_exec t on_.1
  have run : stamp.exec s=some (marked t) := by rw [stamp,Script.exec,ev];exact test_.1
  refine ⟨_,_,(stamp.sound 0 run).1,⟨lay.heap,lay.apart,lay.dis⟩,found,?_,test_.2,rest⟩
  intro j hj
  have ne (i : Fin 37) (lt : i.val<4) : j≠i := fun eq => (Nat.not_lt_of_ge hj) (eq.symm ▸ lt)
  simp [t,marked,Store.put,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide))]

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
