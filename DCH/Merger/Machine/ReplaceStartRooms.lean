module

public import DCH.Merger.Machine.ReplaceStartPaint

/-! The sweep writes exactly the permanent bridge slots in the
atlas. Field three and the two finite-index fields survive both writes. -/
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

open Matching
variable {t : Leads} {ms : List Match} {v : Match} {dir : ℕ} {addr : Tagged→ℕ}
  {z : Tagged} {g : Bool}

def writes (u : Layout) (addr : Tagged→ℕ) (ms : List Match) :=
  (ms.map (u.job addr)).flatMap pair

theorem write_eq (u : Layout) (addr : Tagged→ℕ) (v : Match) (g : Bool) :
    write (u.job addr v) g=(u.room (v.tip g).point g,v.payload g) := by cases g <;> rfl

variable {e : Write} {a : Data}

theorem has_write :
    e∈u.writes addr ms ↔ ∃v∈ms,∃g,e=(u.room (v.tip g).point g,v.payload g) := by
  rw [writes,List.mem_flatMap]
  constructor
  · rintro ⟨b,m,h⟩
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    refine ⟨v,mv,?_⟩
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false,write_eq] at h
    exact h.elim (fun eq => ⟨true,eq⟩) (fun eq => ⟨false,eq⟩)
  · rintro ⟨v,m,g,rfl⟩
    refine ⟨_,List.mem_map_of_mem (f:=u.job addr) m,?_⟩
    cases g <;> simp [pair,write_eq]

theorem Primary.endpoint (p : u.Primary I h) (ok : v.Valid I t) (g : Bool) :
    (v.tip g).point∈u.coords := by
  apply p.coordinates.mpr
  cases g
  · exact upperVertices_subset _ ok.assigned.1.2.1
  · exact upperVertices_subset _ ok.assigned.1.1

theorem Primary.room_iff (p : u.Primary I h) (s : Schedule I t ms) (m : q∈u.coords) :
    (u.room q g,a)∈u.writes addr ms ↔ Schedule.slot ms q g=some a := by
  rw [has_write,s.slot_iff]
  constructor
  · rintro ⟨v,mv,b,eq⟩
    obtain ⟨room_,data⟩ := Prod.mk.inj eq
    obtain ⟨point,rfl⟩ := p.unique _ m _ (p.endpoint (s.valid _ mv) b) _ _ room_
    exact ⟨v,mv,point.symm,data.symm⟩
  · rintro ⟨v,mv,eq,rfl⟩
    exact ⟨v,mv,g,by rw [eq]⟩

theorem Base.rooms_live (b : u.Base I h) (s : Schedule I t ms) (addr : Tagged→ℕ) :
    Live h (u.writes addr ms) ∧ u.Protect h ((u.writes addr ms).foldl paint h) := by
  have private_ : ∀e∈u.writes addr ms,u.Private e.1 := by
    intro e me
    obtain ⟨v,m,g,rfl⟩ := has_write.mp me
    exact ⟨_,b.primary.endpoint (s.valid _ m) g,g,rfl⟩
  have alive : Live h (u.writes addr ms) := fun _ m => b.live (private_ _ m)
  exact ⟨alive,alive.safe private_⟩

theorem Base.slots (b : u.Base I h) (s : Schedule I t ms) (addr : Tagged→ℕ)
    (m : q∈u.coords) :
    Slots ((u.writes addr ms).foldl paint h) (u.locateAt q) (u.room q) (Schedule.slot ms q) := by
  obtain ⟨alive,keep⟩ := b.rooms_live s addr
  have old := b.rooms.slots _ m
  have pub := (b.primary.position m).1
  have stay := keep _ (b.primary.rows pub) (b.primary.off pub)
  refine ⟨(stay.word 7).trans old.first,(alive.frame (.inr (by decide))).trans old.second,?_,?_⟩
  · intro g blank
    apply Eq.trans _ (old.empty g rfl)
    apply alive.frame
    left
    rintro ⟨i,a⟩ seen eq
    change u.room q g=i at eq
    subst i
    have no := (b.primary.room_iff s m).mp seen
    rw [blank] at no
    cases no
  · intro g a stored
    apply alive.hit ((b.primary.room_iff s m).mpr stored)
    rintro ⟨i,x⟩ seen eq
    change i=u.room q g at eq
    subst i
    exact Option.some.inj (((b.primary.room_iff s m).mp seen).symm.trans stored)

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
