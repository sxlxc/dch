module

public import DCH.Hull.ChartSlotSoloSegment
import Mathlib.Tactic

/-! Align the private sibling source with the existing child occurrences. The reverse window starts immediately before the first surviving successor and stops at the predecessor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
variable {L R A B : List Cell}
open Merger.Physical.SharedHandle.Retained (read_live)

theorem Window.of_links (old : q.Ready H)
    (xs : ∀x∈X,x∈q.siblings)
    (ys : ∀y∈Y,Merger.Physical.SourceSplice.HasPayload H y ∧ y.base=d.base y.point)
    (shell : Links H 8 (X.map Cell.addr) stop)
    (child : Links H 8 (Y.map Cell.addr) tail)
    (off : ∀x∈X,Word.ptr x.addr≠stop)
    (eq : X.map Cell.point=Y.map Cell.point) : Window q d H stop tail X Y := by
  induction X generalizing Y with
  | nil =>
    cases Y
    · exact .nil
    · cases eq
  | cons x X ih =>
    cases Y with
    | nil => simp at eq
    | cons y Y =>
      obtain ⟨pt,rest⟩ := List.cons.inj eq
      obtain ⟨e,he,oc,_,loc⟩ := Model.indexed old (xs x List.mem_cons_self)
      have mem := (Model.kept.mp he).1
      have back := (old.refs e mem).2.1 _ _ oc
      have active := read_live (old.refs e mem).2.2.1
      obtain ⟨payload,base⟩ := ys y List.mem_cons_self
      refine .cons ⟨by rw [loc];exact back,shell.1,payload,child.1,pt.symm,base.trans
        (congrArg d.base pt.symm),by rw [loc];exact List.mem_map_of_mem mem,
        (Model.shell old (q.sub.subset (xs _ List.mem_cons_self))).2.1,loc.symm ▸ active⟩
        (off _ List.mem_cons_self) ?_
      exact ih (fun _ h => xs _ (.tail _ h)) (fun _ h => ys _ (.tail _ h)) shell.2 child.2
        (fun _ h => off _ (.tail _ h)) rest

theorem aligned (old : q.Ready H) (child : Thread H node Y)
    (bases : ∀y∈Y,y.base=d.base y.point)
    (a : Segment q.siblings L R q.revealed) (b : Segment Y L R q.revealed) :
    Window q d H a.beforeWord b.beforeWord a.part.reverse b.part.reverse :=
  Window.of_links old a.middle (fun y h =>
    ⟨Merger.Physical.SourceSplice.Chain.hasPayload child.cells (b.middle _ h),bases _ (b.middle _ h)⟩)
    (a.window (q.thread old)) (b.window child) (a.outside (q.thread old))
    (by rw [List.map_reverse,List.map_reverse,a.points,b.points])

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
