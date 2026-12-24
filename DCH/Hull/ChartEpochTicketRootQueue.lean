module

public import DCH.Hull.ChartEpochTicketRootReturn
public import DCH.Hull.ChartSlotGroveEnqueue
public import DCH.Hull.ChartSlotOwnerPinSoloFrame
import Mathlib.Tactic

/-! Carry the same physical descent, return and occurrence addresses into publication. The output points at the actual journal on the heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

variable {scope : Option (Finset ℕ)}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ}

open Slot.Primary
open SingletonEdit.Join (potential)
variable {big : 256≤j} {live : p∈a.data.live}


open Grove.Upward
open JoinDelete.ReplyPath (remaining)
variable {n price : ℕ} {ys : List (Finset Point)} {u : Memory K 6}

def Bank.EmittedRoot (Y : Bank W) (a : State hs hp j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (t out : Memory K 6) (frame : Rows 6) (c : Config) (f : Fleet)
    (scope : Option (Finset ℕ)) (A : ArchiveRows)
    (n : ℕ) (ys : List (Finset Point)) (price : ℕ) :=
  let b := (a.erase p big live).ret
  ∃v addr td dir table ids x w H mate r book g k u inner z,
    W.Entry b v addr td b.book ⟨t.extra,k⟩ scope ∧
    Holds c a dir table ids u x w H mate (some r) book g td v.live ∧
    u.heap=k ∪ frame ∧ k.Disjoint frame ∧
    Protected A k c f w book H mate td v.live (some r) ∧
    Residents (hp:=hp) c f a.data.idx k w book td v.live ∧
    (Y.gather out).reg 37=u.reg 37 ∧ u.heap=w ∪ (book ∪ inner) ∧ w.Disjoint (book ∪ inner) ∧
    Buckets.Lines.Outside c k w book td v.live ∧
    Owner.Directory c g book inner b.data.live ∧
    Owner.RoutedTree a p big live c dir table ids x w z H mate r g book inner (desk (Y.gather t)) ∧
    (∀i,(∀l,Y.saved l≠i) → out.extra i=t.extra i) ∧
    ∃desk₁ node cell M μ z₁ nextBook finalRows,
      (desk (Y.gather t)).reg 1=.ptr node ∧
      Grove.Trail hs x.keys dir p H node cell (n+1) (Owner.removedLines a p live) ∧
      Shipment hs x.keys dir p H node cell (Owner.removedLines a p live)
        n (desk (Y.gather t)) desk₁ M ys price ∧
      (Grove.Prepare.Operand.Index.TerminalClosure hs x.keys dir p →
        ∃Y,Grove.Family hs x.keys ∅ dir M ((BlockState.primary hs).erase
          (a.data.frame.epoch.head.blocks.get (Slot.target a p live)) p).ret node Y) ∧
      Lift.Kept H z mate M z₁ μ ∧ Lift.Closed M ∧
      Owner.Solo.Enqueued a p big live c dir table M μ r node g book nextBook inner z₁ finalRows desk₁
        (desk (Y.gather out))

/-- The full repair is inside the positive-rank arm of the visibility test.
The other two arms leave their own journals for the common executor. -/
def repairArm : Code37 := .seq 0 Owner.routeTree (.seq 0 roundPacket Owner.Solo.requeue)

def Bank.dispatched (Y : Bank W) := handoff W.erase (Y.branchWith repairArm)

def Bank.toQueue (Y : Bank W) : Routine (9+K) 6 :=
  .seq (port 0) Y.toRoot (Y.callDesk Owner.Solo.requeue)

set_option maxRecDepth 4096 in
theorem Bank.ReturnedRoot.enqueue
    (res : Y.ReturnedRoot a p big live s t frame c f scope A n ys price)
    (small : Owner.Solo.Short a p live) :
    let r := (Grove.packet (Owner.removedLines a p live) p).length
    let m := (Owner.Solo.changed a p big live).length
    ∃u,(Y.callDesk Owner.Solo.requeue).Runs t u (22*r+48*(j+1)+189*m+148) (t.size+5*m+2) ∧
      Y.LocalRun Owner.Solo.requeue t u (22*r+48*(j+1)+189*m+148) (t.size+5*m+2) ∧
      (∀i,(∀l,Y.saved l≠i) → u.extra i=t.extra i) ∧
      Y.EmittedRoot a p big live s u frame c f scope A n ys price := by
  obtain ⟨⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,ready,node,cell,M,z₁,μ,ptr,_,_,_,trail,
    returned,kept,closed,receipt,restored⟩,cnt,held⟩ := res
  obtain ⟨b,next,rows,run,done_⟩ :=
    Owner.Solo.requeue_runs ready (Grove.Cleanup.single receipt) returned kept names moved.ranks.tag small
  obtain ⟨u,call,inline,same,count,hold⟩ := Y.callDesk_runs Owner.Solo.requeue t run
  refine ⟨u,call,inline,hold,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,
    heap,away,safe,fleet,count.trans (cnt.trans num),before,off,remote,names,ready,
    fun i hi => (hold i hi).trans (held i hi),desk (Y.gather t),node,cell,M,μ,z₁,next,rows,
    ptr,trail,receipt,restored,kept,closed,?_⟩
  rw [same]
  exact done_

set_option maxRecDepth 4096 in
theorem Bank.Staged.toQueue (big : 256≤j) (live : p∈a.data.live)
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A (BlockImage.satisfies (Grove.Cover a)))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (arg : Argument s p)
    (seen : Visible a p live) (many : Deep a p live)
    (small : Owner.Solo.Short a p live) :
    let S := Owner.removedLines a p live
    let l := (Owner.Solo.prior a p live).length
    let r := (Grove.packet S p).length
    let m := (Owner.Solo.changed a p big live).length
    ∃u s₀ n xs time,
      Y.dispatched.Runs s u ((Epoch.Registry.rate+48)*(j+1)+8*j+35*l+189*m+255+time+22*r)
        (s.size+l+14*Grove.Upward.reports p xs+2*r+5*m+2) ∧
      Y.EmittedRoot a p big live s₀ u frame c f scope A n xs time ∧ 2^(n+1)≤a.data.count ∧
      (∀i,(∀d,Y.saved d≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → u.extra i=s.extra i) ∧
      (∀i∈c.area f,s₀.heap.lookup i=h.lookup i) ∧
      xs.length=n+1 ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆S) ∧
      time+22*r+7000*remaining p xs+13922*r ≤ prepaid S xs+296 := by
  obtain ⟨t,s₀,n,xs,time,start,⟨more,first,path⟩,returned,width,protected_,same,len,sub,bill⟩ :=
    prior.toRoot big live eq dis arg seen many
  obtain ⟨u,_,last,hold,done_⟩ := returned.enqueue small
  have size := start.output_size
  have combined := more retireTicket _ _ _ _ (Routine.seq_runs 0 path.runs last.runs)
  have result : Y.writeDesk s₀ (desk (Y.gather u))=u := by
    have once := Y.write_twice s₀ (desk (Y.gather t)) (desk (Y.gather u))
    rw [path.result,last.result] at once
    exact once.symm
  rw [result] at combined
  refine ⟨u,s₀,n,xs,time,combined.mono ?_ (by omega),
    done_,width,fun i hi ho hl hp ha => (hold i hi).trans (protected_ i hi ho hl hp ha),
    same,len,sub,by omega⟩
  rw [Nat.add_mul]
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
