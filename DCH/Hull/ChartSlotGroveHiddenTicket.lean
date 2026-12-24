module

public import DCH.Hull.ChartSlotGroveDeferred
public import DCH.Hull.ChartSlotOwnerPinDispatch
public import DCH.Hull.ChartSlotPublishUnlink
import Mathlib.Tactic

/-! The hidden branch issues one ticket retirement. The primary nine-field image, rank rows and entire owner book remain unchanged. -/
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

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}

set_option maxRecDepth 4096 in
theorem registeredHidden_runs (v : Tagged hs hp j) (p : Point) (big live)
    (high : Routine 37 6)
    (old : Holds c v d db ids s m w H mate r book g td xs)
    (one : TicketTree.Unique td v.book) (mem : a∈td.ids) (coord : td.coord a=p)
    (ptr : s.reg 38=.ptr a) (miss : ¬Visible v p live) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t fb z frame,(registeredChoice high).Runs s t 45 (s.size+1) ∧ t.reg 37=s.reg 37 ∧
      r=some fb ∧ Layout c b d db ids (desk t) m z H mate (some fb) ∧
      s.heap=w ∪ (book ∪ frame) ∧ w.Disjoint (book ∪ frame) ∧ book.Disjoint frame ∧
      t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
      Preserves w z ∧ ReadyQueue c z fb (t.reg 19) job.journal.ret ∧
      Owner.Pins b db g book m H d := by
  obtain ⟨fb,rfl⟩ := old.cuts live
  obtain ⟨u,start,same,count,layout,handle⟩ := old.follow_runs one mem coord ptr live
  have prior := old.ranks
  obtain ⟨frame,heap,split_,dis⟩ := Lines.partition prior.read prior.cells.kept prior.apart
  obtain ⟨stored,_⟩ := Lines.project prior.stored heap prior.off prior.cells.apart
  have keep : Preserves frame (desk u).heap := by
    change Preserves frame u.heap
    rw [same];exact preserves_frame heap split_ dis
  obtain ⟨l,z,run,wait,post,apart,ext,top,bot,cards,queue⟩ :=
    eraseAndPublish_hidden (Owner.mainBranch high) v p big live (desk u) layout.ranks
      (same.trans heap) split_ layout.points stored.registry keep fb handle prior.tag miss
  have safe : Spared H w mate H z mate := ⟨(outside_more ext H mate).spare⟩
  obtain ⟨h,fixed,cuts⟩ := layout.cuts
  have ok : Layout c (v.erase p big live).ret d db ids l m z H mate (some fb) :=
    ⟨wait,⟨h,fixed.kept safe,cuts.change top bot⟩,cards⟩
  let t : Bench := l.extend (u.extra (R:=37) (K:=2))
  have bank := (Owner.remove high).bank_runs (u.extra (R:=37) (K:=2)) run
  unfold desk at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 start bank
  have restored : desk t=l := Store.base_extend _ _
  refine ⟨t,fb,z,frame,full.mono (by omega) ?_,?_,rfl,restored.symm ▸ ok,heap,split_,dis,
    post,apart,ext,queue,prior.old.hidden p big live miss⟩
  · have size := start.output_size
    change max s.size (u.size+1)≤_
    omega
  · change t.extra (R:=37) (K:=2) 0=_
    change t.reg (Fin.natAdd 37 (0 : Fin 2))=_
    simp only [t,Store.extend,Fin.addCases_right]
    exact count

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
