module

public import DCH.Hull.ChartSlotOwnerPinSoloEnter
import Mathlib.Tactic

/-! A single packed run from the tagged entry through rank discovery, owner and occurrence lookup, downward traversal, both merger calls and ordered publication. -/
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

/-- The report writer uses register eight. Recover the selected rank from
the stable incidence and owner cells without walking the rank list again. -/
def reload : Script 37 6 := ops [.read 33 3 8,.read 8 0 8]

theorem reload_runs (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (lay : Layout book w frame s) (old : Pins v db g book m H d)
    (origin : Origin c g frame p) (arg : s.reg 33=incidence c p) (seen : Visible v p live) :
    ∃x,(reload.code 0).Runs s x 4 s.size ∧ Chosen s x ∧
      x.reg 8=.ptr (db.addr (Slot.target v p live)) := by
  obtain ⟨_,_,state⟩ := ok.ranks
  obtain ⟨line,read,addr⟩ := origin
  obtain ⟨target,found,slot⟩ := old.position state _ (Slot.target_active v p live) _ seen
  let x := s.put 8 (target 0)
  have ev : reload.exec s=some x := by
    simp [reload,ops,Script.exec,Atom.exec,Store.put,arg,incidence,lay.resident read,
      addr,lay.lookup found,x]
  exact ⟨x,(reload.sound 0 ev).1,⟨rfl,fun i _ ne => Function.update_of_ne ne ..⟩,
    by simpa [x,Store.put] using slot⟩

def execute : Code37 := .seq 0 (reload.code 0) (enterVia Join.trace)

set_option maxRecDepth 4096 in
theorem execute_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (arg : s.reg 33=incidence c p)
    (seen : Visible v p live) (bottom : ¬rankZero v p live)
    (issued : At v p live db m fork side) :
    let I := inputsAt false S T
    let I' := I.replace side p []
    let L := I.report I'
    let price := 1092*L.length+2055
    ∃t z K next,execute.Runs s t price (s.size+8*L.length) ∧
      Descent.Ready t K next z (book ∪ frame) ∧ Kept H w mate K z next ∧ Closed K ∧
      t.reg 33=incidence c p ∧ t.reg 34=s.reg 34 ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      (∃a,Result big issued a t K ∧ a.heap=s.heap ∧
        Lift.Layout c v d db ids a m w H mate (some fb)) ∧
      price+Join.potential I'=Join.potential I+2055 := by
  let I := inputsAt false S T
  let I' := I.replace side p []
  let L := I.report I'
  have lay : Layout book w frame s := Layout.opened eq dis apart
  obtain ⟨x,run,hold,ptr⟩ := reload_runs v p live s ok lay old origin arg seen
  have size : x.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
  have handle : x.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans arg
  obtain ⟨a,call,heap,kept,entry⟩ := openOccurrence_runs v p live x (hold.reuse ok).ranks
    (hold.layout lay) old origin handle ptr seen
  have use_ : Chosen x a := ⟨heap,fun i h _ => kept i h⟩
  have pos : Positive v p big live db m H d a := ⟨seen,bottom,entry,traversal v p big live seen⟩
  obtain ⟨t,z,K,next,go,ready,retain,closed,out,budget⟩ :=
    issued.enter pos (use_.reuse (hold.reuse ok)) (heap.trans (hold.heap.trans eq)) dis
  unfold execute
  generalize Join.trace=code at go ⊢
  have walk := Routine.seq_runs 0 call go
  have full := Routine.seq_runs 0 run walk
  have smaller : a.size=s.size := (congrArg (fun h : Rows 6 => h.keys.card) heap).trans size
  obtain ⟨_,_,_,_,_,fixed⟩ := out.actual
  have saved (i : Fin 37) (h : i∈[33,34,35,36]) : t.reg i=s.reg i := by
    have ge : 33 ≤ i.val := by simp only [List.mem_cons,List.not_mem_nil,or_false] at h;omega
    rw [fixed.2 i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢;tauto),
      kept i (by omega),hold.same i (by omega) (by omega)]
  exact ⟨t,z,K,next,full.mono (by omega) (by omega),ready,retain,closed,
    (saved 33 (by decide)).trans arg,saved 34 (by decide),saved 35 (by decide),saved 36 (by decide),
    ⟨a,out,heap.trans hold.heap,use_.reuse (hold.reuse ok)⟩,by omega⟩

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
