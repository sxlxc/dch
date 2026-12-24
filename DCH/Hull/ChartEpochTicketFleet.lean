module

public import DCH.Hull.ChartEpochTicketImage
import Mathlib.Tactic

/-! The resident directory precedes the command stream. Ticket lookup, roster splicing and rank retirement preserve its precise memory footprint. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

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

variable {td te : TicketTree.Directory} {xs ys : List ℕ} {w book z : Rows 6}

structure Residents (c : Config) (f : Fleet) (idx : IndexState hp) (h w book : Rows 6)
    (td : TicketTree.Directory) (xs : List ℕ) : Prop where
  joint : Joint c.registry c.extra c.pages c.page c.point h idx.db.links f
  align : Aligned c.registry c.page f idx.db
  valid : Valid hp.toVerticalHeap c.point idx.db
  distinct : Distinct c.point idx.db
  away : Remote c f w book td xs

theorem Residents.uptake (prior : Residents c f idx h w book td xs)
    (ext : Epoch.Registry.Uptake h k xs ys td te) :
    Residents c f idx k w book te ys := by
  have stable (l) (hl : l∈c.area f) :=
    ext.outside l (prior.joint.live hl)
      (fun mem => prior.away l (.inr (.inr (.inl mem))) hl)
      (fun mem => prior.away l (.inr (.inr (.inr mem))) hl)
  refine ⟨prior.joint.mono (fun l hl => (stable _ hl).1),prior.align,prior.valid,prior.distinct,?_⟩
  intro l live inside
  rcases live with x|x|x|x
  · exact prior.away _ (.inl x) inside
  · exact prior.away _ (.inr (.inl x)) inside
  · exact (stable l inside).2.1 x
  · exact (stable l inside).2.2 x

def Bank.Equipped (Y : Bank W) (a : State hs hp j) (m : Store K 6) (c : Config) (f : Fleet) (scope : Option (Finset ℕ) := none)
    (guarded : ArchiveRows := {}) :=
  ∃v addr td dir table ids x w H mate r book g,
    W.Entry a v addr td a.book m scope ∧
    Holds c a dir table ids (Y.view m) x w H mate r book g td v.live ∧
    Protected guarded m.heap c f w book H mate td v.live r ∧
    Residents (hp:=hp) c f a.data.idx m.heap w book td v.live

theorem Bank.Equipped.ready {A : ArchiveRows} (ok : Y.Equipped a m c f scope A) : Y.Ready a m scope := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,_⟩ := ok
  exact ⟨v,addr,td,entry,c,dir,table,ids,x,w,H,mate,r,book,g,old⟩

def BlockImage.satisfies (P : Shape j) (b : BlockImage j) :=
  P b.dir b.table b.header b.blocks

/-- The image predicate and ticket table refer to one common store. -/
def Bank.Staged (Y : Bank W) (a : State hs hp j) (m : Store K 6) (c : Config) (f : Fleet)
    (scope : Option (Finset ℕ)) (A : ArchiveRows) (keep : BlockImage j → Prop) :=
  ∃v addr td dir table ids x w H mate r book g,
    W.Entry a v addr td a.book m scope ∧
    Holds c a dir table ids (Y.view m) x w H mate r book g td v.live ∧
    Protected A m.heap c f w book H mate td v.live r ∧
    Residents (hp:=hp) c f a.data.idx m.heap w book td v.live ∧
    keep ⟨dir,table,ids,x,w,H,mate,book,g⟩

theorem Bank.Staged.equipped {A : ArchiveRows} {keep : BlockImage j → Prop}
    (ok : Y.Staged a m c f scope A keep) : Y.Equipped a m c f scope A := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,prior,fixed,held,_⟩ := ok
  exact ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,prior,fixed,held⟩

theorem Bank.Equipped.staged {A : ArchiveRows} (ok : Y.Equipped a m c f scope A) :
    Y.Staged a m c f scope A (BlockImage.satisfies (anyShape j)) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,prior,fixed,held⟩ := ok
  exact ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,prior,fixed,held,trivial⟩

theorem Residents.retire {inner_ full_ end_ : Rows 6} (prior : Residents c f idx h w book td xs)
    (entry : full_=h ∪ frame) (dis : h.Disjoint frame)
    (old : full_=w ∪ (book ∪ inner_)) (new_ : end_=z ∪ (book ∪ inner_))
    (split_ : z.Disjoint (book ∪ inner_))
    (post : end_=k ∪ frame) :
    Residents c f idx k z book td xs ∧ (∀i∈c.area f,k.lookup i=h.lookup i) := by
  have before (i) (hit : i∈c.area f) : i∉w := fun m => prior.away i (.inl m) hit
  have inside (i) (hit : i∈c.area f) : i∈book ∪ inner_ := by
    have mem : i∈full_ := by rw [entry];exact Finmap.mem_union.mpr (.inl (prior.joint.live hit))
    rw [old,Finmap.mem_union] at mem
    exact mem.resolve_left (before i hit)
  have away (i) (hit : i∈c.area f) : i∉z := fun hz => split_ _ hz (inside i hit)
  have kept (i) (hi : i∈c.area f) : k.lookup i=h.lookup i := by
    have same : end_.lookup i=full_.lookup i := by
      rw [old,new_,Finmap.lookup_union_right (away i hi),Finmap.lookup_union_right (before i hi)]
    rw [post,Finmap.lookup_union_left_of_not_in (dis i (prior.joint.live hi)),entry,
      Finmap.lookup_union_left (prior.joint.live hi)] at same
    exact same
  refine ⟨⟨prior.joint.mono kept,prior.align,prior.valid,prior.distinct,?_⟩,kept⟩
  intro i hi hit
  exact hi.elim (away _ hit) (fun m => prior.away i (.inr m) hit)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
