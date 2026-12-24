module

public import DCH.Hull.ChartSlotOwnerPinSoloPlace
import Mathlib.Tactic

/-! One tagged erase computes the two-level deletion, publishes the exact ordered report and repairs every surviving owner pin. The same trace restores the full primary layout and pays for every owner write. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}
variable {xs ys left : List Merger.Physical.Cell} {q : Merger.Physical.Cell} {stop : Word}

open JoinDelete (newlyVisible)

def reserve_ (I : Merger.Inputs) := 1114*(I.left.length+I.right.length-I.visible.length)

theorem Result.report_eq (out : Result big at_ s t K) :
    report S T side p=newlyVisible (removedLines v p live) ((removedLines v p live).erase p) := by
  have remaining := at_.remaining big
  rw [erased_target] at remaining
  have lines : (removedLines v p live).erase p=(if side then S else T) :=
    ((BlockState.primary hs).erase_set _ _ (target_member v p live)).symm.trans remaining
  obtain ⟨_,_,_,_,accepted,_⟩ := out.actual
  refine accepted.reply.2.2.symm.trans ?_
  rw [Merger.Inputs.report,Upper.visible,Upper.visible,newlyVisible,lines]
  unfold removedLines
  rw [at_.lines]

structure Pinned (big : 256≤j) (at_ : At v p live db m fork side)
    (g : Point → ℕ) (book next : Rows 6) (t : Desk) (K : Rows 9) : Prop where
  before : ∃s u,Result big at_ s u K ∧ Unchanged u t
  written : ∃left xs ys q,Slice big at_ t K left xs ys q ∧
    Planted g xs (t.reg 8) book next ∧
    xs.map Merger.Physical.Cell.point=newlyVisible (removedLines v p live) ((removedLines v p live).erase p)
  positions : Pins (v.erase p big live).ret db g next m K d

def pinned : Code37 := .seq 0 execute repin

set_option maxRecDepth 4096 in
theorem pinned_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (arg : s.reg 33=incidence c p)
    (seen : Visible v p live) (bottom : ¬rankZero v p live)
    (issued : At v p live db m fork side) (fr : Context issued T₀)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live) :
    let I := inputsAt false S T
    let I' := I.replace side p []
    let L := I.report I'
    let price := 1114*L.length+2074
    ∃t z K nextMate next,pinned.Runs s t price (s.size+8*L.length) ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      Lift.Layout c (v.erase p big live).ret d db ids t m z K nextMate (some fb) ∧
      Kept H w mate K z nextMate ∧ Pinned big issued g book next t K ∧
      t.reg 33=incidence c p ∧ t.reg 34=s.reg 34 ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      price+reserve_ I'=reserve_ I+2074 := by
  obtain ⟨u,z,K,μ,call,ready,keep,closed,line,stack,top,bot,⟨a,out,_,prior⟩,budget⟩ :=
    execute_runs v p big live s ok eq dis apart old origin arg seen bottom issued
  obtain ⟨left,xs,ys,q,sl⟩ := out.slice
  have lay := out.layout fr prior ready closed keep
  obtain ⟨t,next,walk,done_,edit,same⟩ := sl.repin lay ready apart dir
  obtain ⟨heap,free,apart'⟩ := done_.assemble
  have both := Routine.seq_runs 0 call walk
  have new_ := sl.pins fr (out.copies fr).1 old dir edit
  refine ⟨t,z,K,μ,next,both.mono ?_ (max_le le_rfl call.output_size),heap,free,apart',
    same.reuse lay,keep,⟨⟨a,u,out,same⟩,⟨left,xs,ys,q,sl.move same,?_,sl.points.trans out.report_eq⟩,
      new_⟩,(same 33 (by decide) (by decide)).trans line,(same 34 (by decide) (by decide)).trans stack,
      (same 35 (by decide) (by decide)).trans top,
        (same 36 (by decide) (by decide)).trans bot,?_⟩
  · dsimp only [report];omega
  · rw [same 8 (by decide) (by decide)];exact edit
  · unfold Join.potential at budget
    unfold reserve_;omega

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
