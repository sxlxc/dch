module

public import DCH.Hull.ChartSlotPublishFollow
public import DCH.Hull.ChartSlotPublishRestore
import Mathlib.Tactic

/-! Branch on the stored block rank. The hidden and singleton branches finish the command queue. A higher visible block returns the physical arguments for recursive deletion. -/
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

def registeredErase : Code39 := .seq 0 (follow.code 0) (Owner.dispatchPinned.bank 2)

def registeredChoice (high : Routine 37 6) : Code39 :=
  .seq 0 (follow.code 0) ((Owner.remove high).bank 2)

set_option maxRecDepth 4096 in
theorem registeredChoice_runs (v : Tagged hs hp j) (p : Point) (big live)
    (high : Routine 37 6) (permitted : Owner.Allows high v p live)
    (old : Holds c v d db ids s m w H mate r book g td xs)
    (one : TicketTree.Unique td v.book) (mem : a∈td.ids) (coord : td.coord a=p)
    (ptr : s.reg 38=.ptr a) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t,(registeredChoice high).Runs s t (8*j+147) (s.size+5) ∧ t.reg 37=s.reg 37 ∧
      ((∃fb k z K mate' frame, r=some fb ∧ Layout c b d db ids (desk t) k z K mate' (some fb) ∧
        s.heap=w ∪ (book ∪ frame) ∧ w.Disjoint (book ∪ frame) ∧ book.Disjoint frame ∧
        t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
        Spared H w mate K z mate' ∧ ReadyQueue c z fb (t.reg 19) job.journal.ret ∧ Owner.Pins b db g book k K d ∧
        (Visible v p live → Owner.rankZero v p live)) ∨
       (Owner.Positive v p big live db m H d (desk t) ∧
        Layout c v d db ids (desk t) m w H mate r ∧ t.heap=s.heap ∧ t.reg 33=incidence c p)) := by
  obtain ⟨fb,rfl⟩ := old.cuts live
  obtain ⟨u,start,same,count,layout,handle⟩ := old.follow_runs one mem coord ptr live
  have prior := old.ranks
  obtain ⟨frame,heap,split_,dis⟩ := Lines.partition prior.read prior.cells.kept prior.apart
  obtain ⟨stored,read⟩ := Lines.project prior.stored heap prior.off prior.cells.apart
  have origin : Owner.Origin c g frame p := by
    obtain ⟨active,⟨row,rd,back,_⟩,_⟩ := prior.cells.all_ p (live_tickets v p live)
    rw [Owner.Origin,prior.tag]
    exact ⟨row,(read _ (loc_mem _ active none)).trans rd,back⟩
  have keep : Preserves frame (desk u).heap := by
    change Preserves frame u.heap
    rw [same];exact preserves_frame heap split_ dis
  obtain ⟨l,run,result⟩ := Owner.dispatchChoice_runs v p big live high permitted (desk u) layout
    (same.trans heap) split_ dis prior.old origin stored.registry keep handle prior.tag
  let t : Bench := l.extend (u.extra (R:=37) (K:=2))
  have bank := (Owner.remove high).bank_runs (u.extra (R:=37) (K:=2)) run
  unfold desk at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 start bank
  have restored : desk t=l := Store.base_extend _ _
  refine ⟨t,full.mono (by omega) ?_,?_,?_⟩
  · have size := start.output_size
    change max s.size (u.size+5)≤_
    omega
  · change t.extra (R:=37) (K:=2) 0=_
    change t.reg (Fin.natAdd 37 (0 : Fin 2))=_
    simp only [t,Store.extend,Fin.addCases_right]
    exact count
  · rw [restored]
    rcases result with ⟨k,z,K,mate',ok,post,apart,spare,queue,pins,bottom⟩|⟨upper,lay,eq,arg⟩
    · exact .inl ⟨fb,k,z,K,mate',frame,rfl,ok,heap,split_,dis,post,apart,spare,queue,pins,bottom⟩
    · exact .inr ⟨upper,lay,eq.trans same,arg⟩

set_option maxRecDepth 4096 in
theorem registeredErase_runs (v : Tagged hs hp j) (p : Point) (big live)
    (old : Holds c v d db ids s m w H mate r book g td xs)
    (one : TicketTree.Unique td v.book) (mem : a∈td.ids) (coord : td.coord a=p)
    (ptr : s.reg 38=.ptr a) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t,registeredErase.Runs s t (8*j+147) (s.size+5) ∧ t.reg 37=s.reg 37 ∧
      ((∃fb k z K mate' frame, r=some fb ∧ Layout c b d db ids (desk t) k z K mate' (some fb) ∧
        s.heap=w ∪ (book ∪ frame) ∧ w.Disjoint (book ∪ frame) ∧ book.Disjoint frame ∧
        t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
        Spared H w mate K z mate' ∧ ReadyQueue c z fb (t.reg 19) job.journal.ret ∧ Owner.Pins b db g book k K d ∧
        (Visible v p live → Owner.rankZero v p live)) ∨
       (Owner.Positive v p big live db m H d (desk t) ∧
        Layout c v d db ids (desk t) m w H mate r ∧ t.heap=s.heap ∧ t.reg 33=incidence c p)) :=
  registeredChoice_runs v p big live (Owner.openOccurrence.code 0) (fun _ => .inr rfl)
    old one mem coord ptr

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
