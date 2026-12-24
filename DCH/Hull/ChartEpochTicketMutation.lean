module

public import DCH.Hull.ChartEpochTicketImage
public import DCH.Hull.ChartSlotPublishTail
import Mathlib.Tactic

/-! Match the post-edit resident state to the single symbolic erase in the journal. The untouched queue and all pointers into the primary survive. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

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

variable {A : ArchiveRows}
variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

theorem Registered.refresh {keep : BlockImage j → Prop} {e : IntervalTree.Registry.Native.Extra}
    (prior : Registered Y a idx cs ⟨s.extra,h⟩ c f A keep) (regs : Y.Kept s t)
    {next : IndexState hp}
    (step : Transition c.registry e c.pages c.page c.point h k f g next.db)
    (valid : Valid hp.toVerticalHeap c.point next.db) (distinct : Distinct c.point next.db) :
    Registered Y a next cs ⟨t.extra,k⟩ (Buckets.Batch.atExtra c e) g A keep := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,tracked,lay,off,contacts,
    sep,fixed,saved,tail⟩ := prior.queue
  obtain ⟨new_,separate,remote,read⟩ :=
    lay.refresh off sep tracked.live (regs.handles h k) step
  have ticket : Contacts a.book k owner td := contacts.transfer (fun l hl =>
    read _ (.inl (Finset.mem_union_left _ hl)))
  refine ⟨step.joint,step.aligned,valid,distinct,v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,
    tracked.survive (k:=k) regs read,new_,separate,ticket,remote,fixed.change step,saved,?_⟩
  change ReadyQueue _ _ _ (t.extra _) _
  rw [regs.primary];exact tail.retag ⟨rfl,fun _ hit => ⟨hit,rfl⟩⟩

theorem Registered.survive {keep : BlockImage j → Prop} (prior : Registered Y a idx cs ⟨s.extra,h⟩ c f A keep) (regs : S.Fixed s t)
    {next : IndexState hp}
    (step : Transition c.registry c.extra c.pages c.page c.point h k f g next.db)
    (valid : Valid hp.toVerticalHeap c.point next.db) (distinct : Distinct c.point next.db) :
    Registered Y a next cs ⟨t.extra,k⟩ c g A keep :=
  prior.refresh regs.kept step valid distinct

theorem Registered.erase {keep : BlockImage j → Prop} (prior : Registered Y a idx cs ⟨s.extra,h⟩ c f A keep) (regs : S.Fixed s t)
    (step : Transition c.registry c.extra c.pages c.page c.point h k f g
      (BucketMemory.erase hp.toVerticalHeap c.point idx.db l).ret) :
    let next := (one a idx (.erase l)).ret.data
    Registered Y a next cs ⟨t.extra,k⟩ c g A keep ∧
      Transition c.registry c.extra c.pages c.page c.point h k f g next.db := by
  have ok := BucketMemory.erase_ok _ _ _ prior.valid prior.distinct l
  have eq : (one a idx (.erase l)).ret.data={idx with db :=
      (BucketMemory.erase hp.toVerticalHeap c.point idx.db l).ret} := by
    rw [prior.naming.2.1];rfl
  rw [eq]
  exact ⟨prior.survive regs step ok.1 ok.2.1,step⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
