module

public import DCH.Hull.ChartEpochTicketRootPending
public import DCH.Hull.ChartEpochTicketGrove
public import DCH.Hull.ChartSlotOwnerPinSoloEntry
import Mathlib.Tactic

/-! The handoff to publication preserves the secondary index and protects the live archive. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

def rootRoom (p : Point) (ys : List (Finset Point)) (l r m : ℕ) :=
  l+14*reports p ys+2*r+5*m+2

set_option maxRecDepth 4096 in
theorem Marked.begin_root (start : Marked a s h c f A (Mixed.forest a))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : Visible a p live)
    (many : Deep a p live) (small : Owner.Solo.Short a p live) :
    let S := Owner.removedLines a p live
    let l := (Owner.Solo.prior a p live).length
    let r := (Slot.Primary.Grove.packet S p).length
    let m := (Owner.Solo.changed a p big live).length
    let b := (a.erase p big live).ret
    ∃u after ys time B fb,bank.dispatched.Runs s u
        ((Epoch.Registry.rate+48)*(j+1)+8*j+35*l+189*m+255+time+22*r)
        (s.size+rootRoom p ys l r m) ∧
      u.heap=after ∪ frame ∧ after.Disjoint frame ∧ u.extra (operand 105 1)=c.root ∧
      Isolated b a.data.idx (emitErase a p big live).journal.ret u after c f B fb
        (BlockImage.satisfies (Mixed.forest b)) ∧
      c.space after f≤c.space h f+rootRoom p ys l r m ∧
      2^ys.length≤a.data.count ∧ (∀U∈ys,p∈UpperChain U ∧ U⊆S) ∧
      time+22*r+7000*remaining p ys+13922*r ≤ prepaid S ys+296 := by
  obtain ⟨scope,prior⟩ := start.stored
  obtain ⟨u,s₀,n,ys,time,run,delivered,width,regs,area,len,sub,bill⟩ :=
    prior.toQueue big live eq dis arg seen many small
  obtain ⟨after,heap,sep,same,cmds⟩ := delivered.buffer
  have read : Preserves A.rows after := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,protect,_⟩ := cmds.original.queue
    exact protect.read
  have index : LocalIndex c after f a.data.idx (u.extra (operand 105 2)) A := by
    rw [protected_operands regs 2]
    exact start.index.move start.serving.read read (fun i hi => (same i hi).trans (area i hi))
  obtain ⟨B,fb,isolated⟩ := isolate cmds index
  have bound := run.mono le_rfl (show _≤s.size+rootRoom p ys (Owner.Solo.prior a p live).length
    (Slot.Primary.Grove.packet (Owner.removedLines a p live) p).length (Owner.Solo.changed a p big live).length from by
      unfold rootRoom;omega)
  exact ⟨u,after,ys,time,B,fb,bound,heap,sep,(protected_operands regs 1).trans start.root,
    isolated,prior.equipped.growth eq heap sep cmds.original.joint.live bound.output_size,
    by rw [len];exact width,sub,bill⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
