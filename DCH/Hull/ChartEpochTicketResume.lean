module

public import DCH.Hull.ChartEpochTicketHidden
public import DCH.Hull.ChartEpochTicketCompose
public import DCH.Hull.ChartEpochTicketBlank
import Mathlib.Tactic

/-! Between journal calls the registry uses a local allocation list. Clearing its head starts a new list inside the same heap. Global reclamation is the enclosing allocator's responsibility. -/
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

open Merger.Physical.BridgeCode (Atom)

def Bank.Active (Y : Bank W) (a : State hs hp j) (m : Store K 6) (c : Config) (f : Fleet)
    (guarded : ArchiveRows := {}) :=
  ∃scope,Y.Equipped a m c f scope guarded

def resume (W : Epoch.Registry.Wiring K) : Atom (9+K) 6 :=
  .assignment (.clear (slot W.header.arena))

def resumed (W : Epoch.Registry.Wiring K) (s : Memory K 6) :=
  s.put (slot W.header.arena) .nil

theorem resume_runs (W : Epoch.Registry.Wiring K) (s : Memory K 6) :
    (resume W).code.Runs s (resumed W s) 1 s.size :=
  (Atom.sound (show (resume W).exec s=some (resumed W s) from rfl)).1

theorem resumed.keep (W : Epoch.Registry.Wiring K) (s : Memory K 6)
    (j : Fin K) (ne : j≠W.header.arena) : (resumed W s).extra j=s.extra j :=
  Function.update_of_ne (by simpa [slot] using ne) _ _

theorem Tracked.restart (track : Tracked W a v addr td ⟨s.extra,h⟩) :
    let z : Roster.Image a := {v with all_:=[]}
    W.Entry a z addr td a.book ⟨(resumed W s).extra,h⟩ (some h.keys) := by
  have index := track.indexed
  have tree (i : Fin 24) := resumed.keep W s _ (W.arena i)
  refine ⟨⟨?_,?_,track.roster,trivial,List.nodup_nil,?_,?_,?_⟩,
    ⟨index.index,index.unique,index.matches_,index.separate,index.names.below,index.names.read⟩,
    track.book.transfer index.index (tree 0) (tree 16) (tree 17)⟩
  · change Header.Level ((resumed W s).extra W.header.level) _
    rw [resumed.keep W s _ W.distinct.level.2.2];exact track.level
  · change Header.Count ((resumed W s).extra W.header.live) _
    rw [resumed.keep W s _ W.distinct.chain];exact track.count
  · simp [Arena.covered]
  · exact (resumed.keep W s _ W.distinct.heads).trans track.first
  · exact Function.update_self ..

/-- The block image is taken from the very same witnesses as the ticket
directory and owner pins. -/
def Bank.Housed (Y : Bank W) (a : State hs hp j) (m : Store K 6) (c : Config) (f : Fleet)
    (A : ArchiveRows) (keep : BlockImage j → Prop) :=
  ∃scope,Y.Staged a m c f scope A keep

theorem Bank.Housed.active {A : ArchiveRows} {keep : BlockImage j → Prop}
    (ok : Y.Housed a m c f A keep) : Y.Active a m c f A := by
  obtain ⟨scope,start⟩ := ok
  exact ⟨scope,start.equipped⟩

theorem Registered.resume_with {A : ArchiveRows} {keep : BlockImage j → Prop} (ok : Registered Y a a.data.idx [] ⟨s.extra,h⟩ c f A keep) :
    Y.Housed a ⟨(resumed W s).extra,h⟩ c f A keep ∧ (resumed W s).extra (Y.saved 19)=.nil := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,tracked,lay,away,cells,
    remote,fixed,saved,_⟩ := ok.queue
  have eq : Y.view ⟨(resumed W s).extra,h⟩=Y.view ⟨s.extra,h⟩ := by
    exact congrArg (fun r => Store.mk r h) (funext (fun i => resumed.keep W s _ (Y.release i)))
  refine ⟨⟨some h.keys,_,addr,td,dir,table,ids,x,w,H,mate,some fb,book,owner,tracked.restart,
    ⟨?_,away,cells⟩,fixed,⟨ok.joint,ok.align,ok.valid,ok.distinct,remote⟩,saved⟩,
    (resumed.keep W s _ (Y.release 19)).trans ok.stop⟩
  rw [eq];exact lay

theorem Registered.resume {A : ArchiveRows} (ok : Registered Y a a.data.idx [] ⟨s.extra,h⟩ c f A) :
    Y.Active a ⟨(resumed W s).extra,h⟩ c f A ∧ (resumed W s).extra (Y.saved 19)=.nil :=
  ⟨ok.resume_with.1.active,ok.resume_with.2⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
