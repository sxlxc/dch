module

public import DCH.Hull.ChartEpochTicketProtected
import Mathlib.Tactic

/-! Joint representation of the pending primary queue and registered resident trees, including their disjoint regions. -/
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

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

/-- The primary image held fixed while the secondary index consumes a journal.
It includes the physical directory and the packing map to the six-field heap. -/
structure BlockImage (j : ℕ) where
  dir : JoinDelete.Physical.Directory
  table : Slot.Table (epochHeight j)
  ids : List ℕ
  header : Rows 6
  rows : Rows 6
  blocks : Rows 9
  mate : ℕ → ℕ
  book : Rows 6
  owner : Point → ℕ

structure Registered (Y : Bank W) (a : State hs hp j) (idx : IndexState hp)
    (cs : List SCall) (m : Store K 6) (c : Config) (f : Fleet)
    (guarded : ArchiveRows := {}) (keep : BlockImage j → Prop := fun _ => True) : Prop where
  joint : Joint c.registry c.extra c.pages c.page c.point m.heap idx.db.links f
  align : Aligned c.registry c.page f idx.db
  valid : Valid hp.toVerticalHeap c.point idx.db
  distinct : Distinct c.point idx.db
  queue : ∃v addr td dir table ids x w H mate fb book owner,
    Tracked W a v addr td m ∧
    WithLinks c a dir table ids (Y.view m) x w H mate (some fb) book owner idx.db.links ∧
    Outside c m.heap w book td v.live ∧ Contacts a.book m.heap owner td ∧
    Remote c f w book td v.live ∧ Protected guarded m.heap c f w book H mate td v.live (some fb) ∧
    keep ⟨dir,table,ids,x,w,H,mate,book,owner⟩ ∧ ReadyQueue c w fb (m.reg (Y.saved 19)) cs

variable {A : ArchiveRows} {keep : BlockImage j → Prop}

theorem Registered.forget (old : Registered Y a idx cs m c f A keep) :
    Registered Y a idx cs m c f A := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,tracked,lay,off,contacts,
    sep,fixed,_,tail⟩ := old.queue
  exact ⟨old.joint,old.align,old.valid,old.distinct,v,addr,td,dir,table,ids,x,w,H,mate,fb,book,
    owner,tracked,lay,off,contacts,sep,fixed,trivial,tail⟩

theorem Registered.pending (old : Registered Y a idx cs m c f A) :
    Y.Pending a idx.db.links cs m := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,tracked,lay,off,contacts,
    _,_,_,tail⟩ := old.queue
  exact ⟨v,addr,td,c,dir,table,ids,x,w,H,mate,fb,book,owner,tracked,lay,off,contacts,tail⟩

theorem Registered.naming (old : Registered Y a idx cs m c f A keep) :
    c.tag=a.book.tag ∧ c.point=a.book.decode ∧ c.exponent=j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,lay,_⟩ := old.queue
  exact ⟨lay.tag,lay.names.decode,lay.names.level⟩

theorem Registered.shift (old : Registered Y a idx (cmd::cs) ⟨s.extra,h⟩ c f A keep)
    (cursor : G.cursor=Y.saved 19) (ptr : s.extra G.cursor=.ptr i) (rd : h.lookup i=some r) :
    let u := G.loaded s i r
    Registered Y a idx cs ⟨u.extra,h⟩ c f A keep ∧
      ∃w fb,IntervalTree.BucketMemory.Native.Historical.Preserves w h ∧
        fb.Valid c.tag ∧ w.lookup i=some r ∧ CommandArgs c w fb r cmd ∧
        Disjoint w.keys (c.area f) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,tracked,lay,off,contacts,
    sep,fixed,saved,l,row,at_,read,args,tail⟩ := old.queue
  rw [cursor] at ptr
  have eq : i=l := Word.ptr.inj (ptr.symm.trans at_)
  subst l
  cases Option.some.inj (rd.symm.trans (lay.read _ _ read))
  obtain ⟨_,regs,_⟩ := G.loaded_ports s i r
  refine ⟨⟨old.joint,old.align,old.valid,old.distinct,v,addr,td,dir,table,ids,x,w,H,mate,fb,
    book,owner,?_,?_,off,contacts,sep,fixed,saved,?_⟩,w,fb,lay.read,(lay.names.saved fb rfl).2,read,args,
    Finset.disjoint_left.mpr (fun l hl => sep l (.inl hl))⟩
  · rw [regs,cursor];exact tracked.shift Y (r 0)
  · rw [regs,cursor];exact Y.keep_layout lay (r 0)
  · dsimp only; rw [regs,cursor,Function.update_self];exact tail

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
