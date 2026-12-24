module

public import DCH.Hull.ChartSlotOwnerPinSoloCost
public import DCH.Hull.ChartSlotPublishUnlink
import Mathlib.Tactic

/-! Follow a registered ticket through the singleton-side deletion and reconnect both directions of the owner index after the physical edits. -/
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
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {td : TicketTree.Directory} {links : Buckets.Lines.Links} {fo : Option FallbackRow}
  {ks : List ℕ} {a₀ : ℕ} {u x : Bench}

theorem directory (ok : WithLinks c v d db ids u m w H mate fo book g links)
    (read : ∀l∈storage c.registry,frame.lookup l=u.heap.lookup l)
    {S : Finset Point} (inside : ∀q∈S,q∈v.book.domain) :
    Owner.Directory c g book frame S := by
  refine ⟨ok.cells.injective.mono (fun q h => inside q h),?_,
    fun q h => (ok.cells.all_ q (inside q h)).live⟩
  intro q h
  obtain ⟨on_,⟨row,rd,handle,_⟩,_⟩ := ok.cells.all_ q (inside q h)
  have addr : Buckets.Lines.name c v.book q∈storage c.registry := loc_mem _ on_ none
  rw [Owner.Origin,ok.tag]
  exact ⟨row,(read _ addr).trans rd,handle⟩

theorem relink (ok : WithLinks c v d db ids u m w H mate fo book g links)
    (cut : fo=some fb) (num : x.reg 37=u.reg 37)
    (layout : Lift.Layout c (v.erase p big live).ret d db ids (desk x) m z K nextMate (some fb))
    (old : u.heap=w ∪ (book ∪ frame)) (prior : w.Disjoint (book ∪ frame))
    (dis : book.Disjoint frame) (eq : x.heap=z ∪ (next ∪ frame))
    (apart : z.Disjoint (next ∪ frame)) (free : next.Disjoint frame)
    (pins : Pins (v.erase p big live).ret db g next m K d)
    (change : Planted g xs slot book next) :
    WithLinks c (v.erase p big live).ret d db ids x m z K nextMate (some fb) next g links := by
  obtain ⟨stored,_⟩ := Buckets.Lines.project ok.stored old ok.off ok.cells.apart
  have keep := preserves_frame eq apart free
  have owners : Preserves next x.heap := by
    rw [eq];exact Writer.preserve (Buckets.First.retain _ _) (Buckets.First.recover apart)
  have cells := restore_cells ok.cells stored (preserves_frame old prior dis) keep owners change
  refine ⟨layout,ok.tag,num.symm ▸ ok.count,?_,?_,((Finmap.disjoint_union_right ..).mp apart).1,
    pins,cells,restore_stored stored keep,cut ▸ ok.names⟩
  · rw [eq];exact Buckets.First.retain _ _
  intro i hi mem
  exact apart _ hi (Finmap.mem_union.mpr (.inr
    (IntervalTree.BucketMemory.Native.storage_live stored.registry mem)))

private theorem guarded_cost {j n x y : ℕ} (paid : n+y≤x+496*j+3195) :
    3+1+(8*j+14+1+(n+1)+8)+y≤x+504*j+3230 := by omega

private theorem guarded_space {j n x y u room : ℕ} (size : x≤u) (same : y=x)
    (small : room≤12*j+13*n+26) :
    max u (max x (max x (max y (y+room))))≤u+12*j+13*n+26 := by omega

def registered : Code39 := registeredChoice complete

set_option maxRecDepth 4096 in
theorem registered_runs (v : Tagged hs hp j) (p : Point) (big live)
    (old : Holds c v d db ids u m w H mate fo book g td ks)
    (one : TicketTree.Unique td v.book) (mem : a₀∈td.ids) (coord : td.coord a₀=p)
    (ptr : u.reg 38=.ptr a₀) (seen : Visible v p live) (bottom : ¬rankZero v p live)
    (issued : At v p live db m fork side) (fr : Context issued T₀) (small : Short v p live) :
    let I := inputsAt false S T
    let I' := I.replace side p []
    let n := (report S T side p).length
    let job := Journal.emitErase v p big live
    ∃t z K μ next frame fb time,registered.Runs u t time (u.size+12*j+13*n+26) ∧
      time+credit I' ≤ credit I+504*j+3230 ∧ t.reg 37=u.reg 37 ∧ fo=some fb ∧
      u.heap=w ∪ (book ∪ frame) ∧ w.Disjoint (book ∪ frame) ∧ book.Disjoint frame ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      WithLinks c (v.erase p big live).ret d db ids t m z K μ (some fb) next g v.data.idx.db.links ∧
      Kept H w mate K z μ ∧ next.keys=book.keys ∧
      ReadyQueue c (fixedRows K z μ) fb (t.reg 19) job.journal.ret ∧
      ∃a,Trip big issued g book next a (desk t) K := by
  obtain ⟨fb,rfl⟩ := old.cuts live
  obtain ⟨x,start,same,count,layout,handle⟩ := old.follow_runs one mem coord ptr live
  let initial := old.ranks
  obtain ⟨frame,heap,split_,dis⟩ := Buckets.Lines.partition initial.read initial.cells.kept initial.apart
  obtain ⟨stored,read⟩ := Buckets.Lines.project initial.stored heap initial.off initial.cells.apart
  have origin := (directory initial read (live_tickets v)).origins _ live
  have dir := directory initial read (live_tickets (v.erase p big live).ret)
  have keep : Preserves frame (desk x).heap := by
    change Preserves frame x.heap
    rw [same];exact preserves_frame heap split_ dis
  let opened := unpacked (desk x) (ownerAt c v p)
  have before : Lift.Layout c v d db ids opened m w H mate (some fb) := marked_layout layout
  have region : Owner.Layout book w frame opened := Owner.Layout.opened (same.trans heap) split_ dis
  obtain ⟨_,_,state⟩ := layout.ranks
  obtain ⟨y,test_,hold,_,check⟩ := probe_runs v p live big opened before.ranks region
    (initial.old.position state) origin handle seen
  have negative : atZero.target y=some false := check.trans (by simp [bottom])
  have sizeY : y.size=x.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
  have arg : y.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans handle
  obtain ⟨l,z,K,μ,next,run,post,free,apart,lay,held,pins,queue,path⟩ :=
    complete_runs v p big live y (hold.reuse before) (hold.heap.trans (same.trans heap)) split_ dis
      initial.old origin arg initial.tag seen bottom issued fr dir small
  have jump := Routine.branch_runs (P:=Owner.leaf) (Q:=complete) negative run
  have enter := Routine.seq_runs 0 test_ jump
  have guarded := eraseEntry_runs v p live (desk x) stored.registry keep handle
    (layout.points _ live).active (congrFun initial.tag p) retireTicket (mainBranch complete)
    (t:=l) (by rw [ite_eq_left seen];exact enter)
  let t : Bench := l.extend (x.extra (R:=37) (K:=2))
  have bank := (Owner.remove complete).bank_runs (x.extra (R:=37) (K:=2)) guarded
  unfold desk at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 start bank
  have restored : desk t=l := Store.base_extend _ _
  have num : t.reg 37=u.reg 37 := by
    change t.extra (R:=37) (K:=2) 0=_
    change t.reg (Fin.natAdd 37 (0 : Fin 2))=_
    simp only [t,Store.extend,Fin.addCases_right]
    exact count
  obtain ⟨_,change,_⟩ := path.rewrites
  obtain ⟨charge,peak⟩ := path.prices small
  have update := relink (x:=t) initial rfl num (by rw [restored];exact lay) heap split_ dis
    post free apart pins change
  have size : x.size≤u.size := start.output_size
  refine ⟨t,z,K,μ,next,frame,fb,_,full.mono le_rfl ?_,?_,num,rfl,heap,split_,dis,post,free,apart,
    update,held,change.keys,queue,y,?_⟩
  · exact guarded_space size sizeY peak
  · exact guarded_cost charge
  · rw [restored];exact path

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
