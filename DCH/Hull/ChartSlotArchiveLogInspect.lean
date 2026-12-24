module

public import DCH.Hull.ChartSlotGroveRegister
import Mathlib.Tactic

/-! Read the active incidence, visibility and rank before dispatching on the reclamation path. -/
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

open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {td : TicketTree.Directory} {links : Buckets.Lines.Links} {fo : Option FallbackRow}
  {ks : List ℕ} {a₀ : ℕ} {u x : Bench}


variable {fb : Fallback} {k : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}

def signal : Note := ops [.assignment (.copy 1 2),.assignment (.clear 3)]
def signalHigh : Code37 := .seq 0 probe (signal.code 0)
def signalBranch : Code37 := eraseEntry (signal.code 0) signalHigh
def classify : Code39 := .seq 0 (follow.code 0) (signalBranch.bank 2)
def sent (s : Desk) := (s.put 2 (s.reg 1)).put 3 .nil

theorem signal_runs (s : Desk) : (signal.code 0).Runs s (sent s) 4 s.size :=
  (signal.sound 0 (show signal.exec s=some (sent s) from rfl)).1

theorem signalBranch_runs (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (big : 256≤j) (s : Desk) (old : Lift.Layout c v d db ids s m w H mate (some fb))
    (region : s.heap=w ∪ (book ∪ frame)) (apart : w.Disjoint (book ∪ frame)) (dis : book.Disjoint frame)
    (pins : Pins v db g book m H d) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (handle : s.reg 33=incidence c p) (tag : c.tag p=v.book.tag p) :
    ∃t,signalBranch.Runs s t (8*j+27) s.size ∧ Chosen (unpacked s (ownerAt c v p)) t ∧
      t.reg 3=.nil ∧ (Visible v p live → (t.reg 2=t.reg 8 ↔ rankZero v p live)) := by
  let z := unpacked s (ownerAt c v p)
  have keep (x : Desk) (good : Chosen z x) : Chosen z (sent x) := by
    refine ⟨good.heap,?_⟩
    intro i hi ne
    have two : i≠2 := by omega
    have three : i≠3 := by omega
    simp [sent,Store.put,two,three,good.same i hi ne]
  by_cases seen : Visible v p live
  · obtain ⟨_,_,state⟩ := old.ranks
    obtain ⟨y,run,held,_,check⟩ := probe_runs v p live big z (marked_layout old).ranks
      (Owner.Layout.opened region apart dis) (pins.position state) origin handle seen
    have go := Routine.seq_runs 0 run (signal_runs y)
    have all_ := eraseEntry_runs v p live s stored reads handle (old.points _ live).active
      tag (signal.code 0) signalHigh (t:=sent y) (by rw [ite_eq_left seen];exact go)
    refine ⟨sent y,all_.mono (by omega) ?_,keep y held,rfl,fun _ => ?_⟩
    · have h : y.size≤s.size := run.output_size
      change max s.size (max s.size y.size)≤_
      omega
    · change y.reg 1=y.reg 8 ↔ _
      simpa [atZero,Comparison.target] using check
  have all_ := eraseEntry_runs v p live s stored reads handle (old.points _ live).active
    tag (signal.code 0) signalHigh (t:=sent z) (by rw [ite_eq_right seen];exact signal_runs z)
  exact ⟨_,all_.mono (by omega) (max_le le_rfl le_rfl),keep z ⟨rfl,fun _ _ _ => rfl⟩,rfl,
    fun h => (seen h).elim⟩


theorem follow_preserved (old : Holds c v d db ids u m w H mate fo book g td ks)
    (one : TicketTree.Unique td v.book) (mem : a₀∈td.ids) (coord : td.coord a₀=p)
    (ptr : u.reg 38=.ptr a₀) (live : p∈v.data.live) :
    ∃y,(follow.code 0).Runs u y 3 u.size ∧ y.heap=u.heap ∧ Retained u y ∧
      Lift.Layout c v d db ids (desk y) m w H mate fo ∧ y.reg 33=incidence c p := by
  have contact := old.contacts.connection old.ranks.cells one mem coord (live_tickets v p live)
  obtain ⟨_,l,_,_,rd,back,read,handle,_⟩ := contact.cell
  let y := (u.put 33 (.ptr l)).put 33 (incidence c p)
  have ev : follow.exec u=some y := by
    simp [follow,Script.exec,Atom.exec,ptr,rd,back,read,handle,y,incidence,old.ranks.tag,Store.put]
  refine ⟨y,(follow.sound 0 ev).1,rfl,⟨by funext i;fin_cases i <;> rfl,rfl,rfl,rfl⟩,?_,rfl⟩
  exact old.ranks.layout.retag (fun _ _ => rfl) (fun _ h => ⟨h,rfl⟩)
    (by funext i;fin_cases i <;> rfl) rfl rfl

theorem classify_runs (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (old : Holds c v d db ids u m w H mate fo book g td ks)
    (one : TicketTree.Unique td v.book) (mem : a₀∈td.ids) (coord : td.coord a₀=p)
    (ptr : u.reg 38=.ptr a₀) :
    ∃t,classify.Runs u t (8*j+31) u.size ∧ t.heap=u.heap ∧ Retained u t ∧
      (t.reg 9=t.reg 3 ↔ ¬Visible v p live) ∧
      (Visible v p live → (t.reg 2=t.reg 8 ↔ rankZero v p live)) := by
  obtain ⟨fb,rfl⟩ := old.cuts live
  obtain ⟨x,start,same,held,layout,handle⟩ := follow_preserved old one mem coord ptr live
  let initial := old.ranks
  obtain ⟨frame,heap,split_,dis⟩ := Buckets.Lines.partition initial.read initial.cells.kept initial.apart
  obtain ⟨stored,read⟩ := Buckets.Lines.project initial.stored heap initial.off initial.cells.apart
  have origin := (Solo.directory initial read (live_tickets v)).origins _ live
  have keep : Preserves frame (desk x).heap := by
    change Preserves frame x.heap
    rw [same];exact preserves_frame heap split_ dis
  obtain ⟨y,check,hold,clear,ok⟩ := signalBranch_runs v p live big (desk x) layout
    (same.trans heap) split_ dis initial.old origin stored.registry keep handle (congrFun initial.tag p)
  let t : Bench := y.extend (x.extra (R:=37) (K:=2))
  have bank := signalBranch.bank_runs (x.extra (R:=37) (K:=2)) check
  unfold desk at bank
  rw [Store.extend_base] at bank
  have size : x.size≤u.size := start.output_size
  refine ⟨t,(Routine.seq_runs 0 start bank).mono (by omega) (max_le le_rfl size),
    hold.heap.trans same,⟨?_,?_,?_,held.number⟩,?_,ok⟩
  · rw [←held.same]
    change handles (ports (desk (y.extend _)))=_
    rw [desk,Store.base_extend]
    exact hold.handles_eq.trans (by funext i;fin_cases i <;> rfl)
  · exact (hold.same 35 (by decide) (by decide)).trans held.top
  · exact (hold.same 36 (by decide) (by decide)).trans held.bottom
  change y.reg 9=y.reg 3 ↔ _
  have eq : y.reg 9=ownerAt c v p := hold.same 9 (by decide) (by decide)
  rw [eq,clear,←owner_visible c v p live]
  simp

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
