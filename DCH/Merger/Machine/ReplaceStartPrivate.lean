module

public import DCH.Merger.Machine.ReplaceStartProtected

/-! The initial archive owns a separate set of addresses. A directory
stamp may target only a fresh archive record or a public crossing.
This suffices to keep the two original lists and their locators intact. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

theorem Anchor.master (a : base_) : dir∈h.keys := by
  obtain ⟨_,rep⟩ := a.links
  exact Retained.read_live (rep.events.rays.cache (false,false))

theorem Anchor.room (a : base_) (m : q∈u.coords) (g : Bool) : u.room q g∈h.keys := by
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,md⟩ : ∃d,c∈u.source d :=
    (List.mem_append.mp mc).elim (fun x => ⟨false,x⟩) (fun x => ⟨true,x⟩)
  obtain ⟨atlas,rep⟩ := a.links
  have slots := rep.arcs.slots d c md
  cases e : atlas.data c.point g with
  | none => exact Retained.read_live (slots.empty g e)
  | some x => exact Retained.read_live (slots.used g x e).edit

theorem Anchor.event (a : base_) (m : z∈I.eventSet) :
    addr z∈h.keys ∧ addr z≠dir ∧ addr z∉u.owned ∧ ∀q∈I.points,∀f,u.room q f≠addr z := by
  obtain ⟨_,rep⟩ := a.links
  exact rep.events.allocated a.legal a.gp a.ex z m

theorem Anchor.injective (a : base_) : Set.InjOn addr I.eventSet := by
  obtain ⟨_,rep⟩ := a.links
  exact rep.events.finite.unique

theorem Anchor.private_ (a : base_) (fresh : i∉h.keys) (m : i∈k.keys) :
    ArchiveRow k I u.owned u.room dir addr i :=
  ⟨m,fun e => fresh (a.primary.rows e),
    fun _ mx g eq => fresh (eq ▸ a.room (a.primary.coordinates.mpr mx) g),
    fun eq => fresh (eq ▸ a.master),fun _ mz eq => fresh (eq ▸ (a.event mz).1)⟩

theorem Anchor.new (a : base_) (al : Allocated h k ids) (m : i∈ids) :
    ArchiveRow k I u.owned u.room dir addr i :=
  a.private_ (separate_nodes al i m) (al.listed i m)

theorem Anchor.extend (a : base_) (al : Allocated h k ids) : Anchor u I dir addr k :=
  a.keep ⟨fun _ m => retained al (a.primary.rows m),retained al a.master,
    fun _ m g f _ => (retained al (a.room m g)).word f,
    fun _ m f _ => (retained al (a.event m).1).word f⟩

theorem clear_alloc (b : u.Clear h) (al : Allocated h k ids) : u.Clear k :=
  fun _ m d g => allocated_read al (b _ m d g)

variable {xs : Stamps}

def Outside (u : Layout) (I : Inputs) (dir : ℕ) (xs : Stamps) :=
  ∀i∈xs.map Prod.snd,i∉u.owned ∧ i≠dir ∧ ∀q∈I.points,∀g,u.room q g≠i

theorem Anchor.stamp (a : base_) (w : EqualityIndex.Stamped h k xs)
    (safe : Outside u I dir xs) :
    Anchor u I dir addr k ∧ (u.Clear h → u.Clear k) := by
  have slots (x) (m : x∈u.coords) (g) : Keeps h k (u.room x g) :=
    untouched w (fun hit => (safe _ hit).2.2 _ (a.primary.coordinates.mp m) g rfl)
  exact ⟨a.keep ⟨fun _ m => untouched w (fun e => (safe _ e).1 m),
    untouched w (fun hit => (safe _ hit).2.1 rfl),fun _ m g f _ => (slots _ m g).word f,
    fun _ _ _ ne => w.2.2 _ _ (.inr ne)⟩,
    fun clear x m d g => ((slots x m true).word _).trans (clear x m d g)⟩

theorem preserved (a : row_ i) (live : i∈k.keys) : ArchiveRow k I u.owned u.room dir addr i :=
  ⟨live,a.reserved,a.apart,a.dirOff,a.events⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
