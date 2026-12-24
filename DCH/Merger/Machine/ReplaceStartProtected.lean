module

public import DCH.Merger.Machine.ReplaceStartProvision

/-! The permanent reads needed by bridge repair. New equality
links may change the four cache fields in outgoing rooms and field
eight of each finite event. All source rows remain unchanged. -/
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

structure Anchor (u : Layout) (I : Inputs) (dir : ℕ) (addr : Tagged→ℕ) (h : Storage) : Prop where
  primary : u.Primary I h
  links : u.Represented I h dir addr
  next : ∀z∈I.eventSet,read h (addr z) 1=some .nil
  legal : I.Legal
  gp : GeneralPosition I.points
  ex : exclusive I

structure Safe (u : Layout) (I : Inputs) (dir : ℕ) (addr : Tagged→ℕ) (h k : Storage) : Prop where
  sources : ∀i∈u.owned,Keeps h k i
  master : Keeps h k dir
  rooms : ∀q∈u.coords,∀g,∀f : Fin 9,g=false ∨ f.val<4 →
    read k (u.room q g) f=read h (u.room q g) f
  events : ∀z∈I.eventSet,∀f : Fin 9,f≠8 → read k (addr z) f=read h (addr z) f

local notation "stays" => Safe u I dir addr h k

theorem Safe.primary (s : stays) (p : u.Primary I h) : u.Primary I k := by
  have tab := Reclaim.sources (root:=u.root) (l:=u.l) (r:=u.r) (A:=u.A) (B:=u.B) (es:=u.es) s.sources
  apply p.stable
  refine ⟨?_,tab.body,tab.handle⟩
  intro i m f _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact tab.entry.word f
  · exact tab.left.word f
  · exact tab.right.word f

theorem Safe.arcs (s : stays) (p : u.Primary I h)
    {atlas : Atlas I u.source} (st : atlas.Stored h u.locateAt u.room) :
    atlas.Stored k u.locateAt u.room := by
  refine ⟨?_,fun _ _ m => (s.primary p).backlink m⟩
  intro d c m
  have old := st.slots d c m
  have x := p.source_mem m
  have rd (g) (f : Fin 9) (lt : f.val<4) := s.rooms _ x g f (.inr lt)
  refine ⟨((s.sources _ (p.position x).1).word 7).trans old.first,
    (rd _ 3 (by decide)).trans old.second,fun g n => (rd _ 0 (by decide)).trans (old.empty g n),?_⟩
  intro g v seen
  have fields := old.used g v seen
  exact ⟨(rd _ 0 (by decide)).trans fields.edit,(rd _ 1 (by decide)).trans fields.keep,
    (rd _ 2 (by decide)).trans fields.target⟩

theorem Safe.finite (s : stays) (p : u.Primary I h)
    (a : FiniteArchive h I u.locateAt u.room addr u.owned) :
    FiniteArchive k I u.locateAt u.room addr u.owned := by
  refine ⟨a.unique,?_,a.distinct,?_,?_,a.privateSources,a.privateRooms⟩
  · intro x m g
    rw [s.rooms _ (p.coordinates.mpr m) _ _ (.inl rfl)]
    exact a.index x m g
  · intro z m f
    obtain ⟨n,pos,num,den⟩ := a.column z m f
    exact ⟨n,pos,(s.events _ m 0 (by decide)).trans num,(s.events _ m 7 (by decide)).trans den⟩
  · intro z m f
    obtain ⟨l,r,adj,mixed,span,left,right⟩ := a.partner z m f
    exact ⟨l,r,adj,mixed,span,(s.events _ m 2 (by decide)).trans left,
      (s.events _ m 3 (by decide)).trans right⟩

theorem Anchor.keep (a : Anchor u I dir addr h) (s : stays) : Anchor u I dir addr k := by
  obtain ⟨atlas,old⟩ := a.links
  have p := s.primary a.primary
  have ray := old.events.rays
  have installed : RayArchive k I u.root dir u.source u.locateAt u.room addr (fun _ => none) u.owned :=
    ⟨((s.sources _ List.mem_cons_self).word 0).trans ray.master,
      fun i => (s.master.word _).trans (ray.cache i),fun i => (s.master.word _).trans (ray.table i),
      fun _ _ m => (by cases m),ray.correct,ray.names,fun _ _ m => (by cases m),
      ray.reserved,ray.private_,ray.privateSources,ray.privateRooms⟩
  exact ⟨p,⟨atlas,p.ready,s.arcs a.primary old.arcs,p.private_,p.unique,
    ⟨s.finite a.primary old.events.finite,installed⟩,p.incoming,p.hidden,p.shown⟩,
    fun z m => (s.events _ m 1 (by decide)).trans (a.next z m),a.legal,a.gp,a.ex⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
