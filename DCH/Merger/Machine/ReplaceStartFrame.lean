module

public import DCH.Merger.Machine.ReplaceStartSource
public import DCH.Merger.Machine.ReplaceKeepTable

/-! The permanent source rows need not be reconstructed while
installing the archive. Only field zero of the master directory changes.
Private bridge rooms may be initialized independently. -/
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
namespace Source
variable {I : Inputs} {h : Storage} {A B : List Cell} {loc : Point→ℕ}
    {room : Point → Bool → ℕ} {ids : List ℕ} {out : Mem}

open Reclaim (Keeps)
namespace Layout
variable {u : Layout} {k : Storage} {j : ℕ} {q : Point}

structure Primary (u : Layout) (I : Inputs) (h : Storage) : Prop where
  ready : ∃ regs,SharedHandle.Creation.Ready ⟨regs,h⟩ I u.root u.l u.r u.A u.B u.es
  private_ : ∀q∈u.coords,∀f,u.room q f∉u.owned
  unique : ∀q∈u.coords,∀p∈u.coords,∀f g,u.room q f=u.room p g → q=p ∧ f=g
  incoming : Incoming h I u.locateAt
  hidden : HiddenClear h I u.locateAt
  shown : Doubly h (I.visible.map u.locateAt)

theorem Base.primary (base : u.Base I h) : u.Primary I h :=
  ⟨base.ready,base.private_,base.rooms.unique,base.incoming,base.hidden,base.shown⟩

theorem Primary.coordinates (p : u.Primary I h) : q∈u.coords ↔ q∈I.points := by
  obtain ⟨_,t⟩ := p.ready
  simp [coords,List.map_append,t.left,t.right,Inputs.points]

theorem Primary.rows (p : u.Primary I h) : j∈u.owned → j∈h.keys := by
  obtain ⟨_,t⟩ := p.ready
  exact Rooms.footprint_live t

theorem Primary.visible (p : u.Primary I h) (m : q∈I.visible) : q∈u.coords :=
  p.coordinates.mpr (upperVertices_subset _ (mem_upperChain.mp m))

theorem Primary.position (p : u.Primary I h) (m : q∈u.coords) : u.locateAt q∈u.owned ∧ u.locateAt q≠u.root := by
  obtain ⟨_,t⟩ := p.ready
  obtain ⟨e,me,_,eq⟩ := t.item m
  unfold locateAt
  rw [←eq]
  exact ⟨.tail _ (.tail _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem me)))),
    (t.privateHeaders e me).2.2⟩

theorem Primary.points (p : u.Primary I h) (d : Bool) : (u.source d).map Cell.point=I.side d := by
  obtain ⟨_,t⟩ := p.ready
  cases d
  · exact t.left
  · exact t.right

theorem Primary.stable (p : u.Primary I h) (fields : Reclaim.SourceFields h k u.root u.l u.r u.A u.B u.es) :
    u.Primary I k := by
  obtain ⟨regs,t⟩ := p.ready
  have stay (q) (m : q∈u.coords) : Keeps h k (u.locateAt q) := by
    obtain ⟨e,me,_,eq⟩ := t.item m
    unfold locateAt
    rw [←eq]
    exact fields.handle e me
  have handles (i) (m : i∈I.visible.map u.locateAt) : Keeps h k i := by
    obtain ⟨q,v,rfl⟩ := List.mem_map.mp m
    exact stay _ (p.visible v)
  refine ⟨⟨regs,fields.ready t⟩,p.private_,p.unique,?_,?_,
    Reclaim.links handles p.shown.forward,Reclaim.links (fun _ m => handles _ (List.mem_reverse.mp m)) p.shown.backward⟩
  · intro q m
    obtain ⟨b,seen,eq⟩ := p.incoming _ m
    exact ⟨b,((stay q (p.visible m)).word 5).trans seen,eq⟩
  · exact fun q m off => ((stay q (p.coordinates.mpr m)).word 5).trans (p.hidden q m off)

theorem Base.stable (b : u.Base I h) (fields : Reclaim.SourceFields h k u.root u.l u.r u.A u.B u.es)
    (rooms : ∀q∈u.coords,∀d,Keeps h k (u.room q d)) : u.Base I k := by
  have after := b.primary.stable fields
  refine ⟨after.ready,⟨?_,?_,?_,after.unique⟩,after.private_,after.incoming,after.hidden,after.shown⟩
  · intro q m
    obtain ⟨_,t⟩ := b.ready
    obtain ⟨e,me,_,eq⟩ := t.item m
    have held : Keeps h k (u.locateAt q) := by unfold locateAt; rw [←eq]; exact fields.handle e me
    have old := b.rooms.slots q m
    exact ⟨(held.word 7).trans old.first,((rooms _ m true).word 3).trans old.second,
      fun d n => ((rooms _ m d).word 0).trans (old.empty d n),fun _ _ x => by cases x⟩
  · exact fun q m f ne => ((rooms _ m true).word f).trans (b.rooms.fields q m f ne)
  · exact fun q m f ok => ((rooms _ m false).word f).trans (b.rooms.incoming q m f ok)

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
