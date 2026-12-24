module

public import DCH.Hull.ChartEpochTicketServing
public import DCH.Parametric.RecordSeekRebase
import Mathlib.Tactic

/-! Extend the book at constant machine cost for the old pages. The page representation is reused without traversing the tree. -/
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
/-- All named comparison keys of the prior index survive interning. -/
structure SameKeys (c d : Config) (idx : Buckets.Epoch) : Prop where
  root : Root.named c.tag idx.tree.root=Root.named d.tag idx.tree.root
  site : ∀u,Site.named c.tag (idx.tree.extents u)=Site.named d.tag (idx.tree.extents u)
  bound : names c.tag idx.bounds=names d.tag idx.bounds

theorem SameKeys.intern (a : State hs baseHeap j) (p : Point)
    (first : c.tag=a.book.tag) (last : d.tag=(a.book.intern p).ret.tag) :
    SameKeys c d a.data.idx := by
  have agree : ∀q∈a.book.domain,c.tag q=d.tag q := by
    rw [first,last]
    exact fun q hq => ((a.book.intern_ok p).1.tag _ hq).symm
  have eq := Mutable.support_eq (RecordCatalog.scope a.data).2 agree
  exact ⟨congrArg (fun m => m.tree.root) eq,fun u => congrArg (fun m => m.tree.extents u) eq,
    congrArg (fun m => m.bounds) eq⟩

theorem SameKeys.lookup (keys : SameKeys c d idx) (update : Admission c d f h k)
    (old : Buckets.Locate.Index c q idx fb side) (prior : Routing c base f idx) :
    Buckets.Locate.Index d q idx fb side := by
  have addr : Buckets.Locate.addr c=Buckets.Locate.addr d := by
    unfold Buckets.Locate.addr
    rw [update.page]
  constructor
  · have start := old.hierarchy
    rw [keys.root] at start
    cases eq : idx.tree.root with
    | empty => rw [eq] at start;exact start
    | live n t =>
      rw [eq] at start
      obtain ⟨slot,held⟩ := start
      refine ⟨slot,?_⟩
      rw [←addr]
      exact HierarchySeekMachine.Stored.retag (t:=t) held
  · intro u hu
    rw [update.page,update.head u (prior.active u hu)]
    exact old.links u hu

/-- Every read used for navigation is either on a stable page or
outside the mutable region altogether. -/
structure RetainedRows (c d : Config) (f : Fleet) (base next : Rows 6) : Prop where
  kept : ∀i∈base.keys,i∈c.pages ∨ i∉c.area f → next.lookup i=base.lookup i
  off : ∀i∈base.keys,i∉c.area f → i∉d.area f
  header : ∀i∈c.pages,next.lookup (f i).header=base.lookup (f i).header

theorem RetainedRows.routing (transfer : RetainedRows c d f base next)
    (keys : SameKeys c d idx) (update : Admission c d f h k) (old : Routing c base f idx) :
    Routing d next f idx := by
  obtain ⟨rows,tree,read,out⟩ := old.rows
  have live (i) (hi : i∈rows.keys) : i∈base.keys := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    simpa using (show i∈(Arena.project base).keys from Finmap.mem_of_lookup_eq_some (read _ _ rd))
  refine ⟨⟨rows,?_,?_,?_⟩,fun i hi => (update.active i).mpr (old.active i hi)⟩
  · rw [update.page,update.root,←keys.root]
    exact tree
  · intro i v rd
    have mem : i∈rows.keys := Finmap.mem_of_lookup_eq_some rd
    rw [Arena.project_lookup,transfer.kept i (live i mem) (out i mem),←Arena.project_lookup]
    exact read _ _ rd
  · intro i hi
    rw [update.pages]
    exact (out i hi).imp_right (transfer.off i (live i hi))

theorem RetainedRows.stable (transfer : RetainedRows c d f base next)
    (keys : SameKeys c d idx) (update : Admission c d f h k) (prior : Routing c base f idx)
    (old : Buckets.Stream.Stable c base f idx fb side) :
    Buckets.Stream.Stable d next f idx fb side := by
  obtain ⟨q,tree,read,out⟩ := old.footprint
  have live := Buckets.Payload.kept read
  refine ⟨q,keys.lookup update tree prior,?_,?_⟩
  · intro i v rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    exact (transfer.kept i (live hi) (out i hi)).trans (read _ _ rd)
  · intro i hi
    rw [update.pages]
    exact (out i hi).imp_right (transfer.off i (live hi))

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
