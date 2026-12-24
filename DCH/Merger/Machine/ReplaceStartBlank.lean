module

public import DCH.Merger.Machine.ReplaceStartPublish

/-! Installing a bridge never claims a lost-equality word. These four
fields in the first room of each locator are available for site marking. -/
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

def Clear (u : Layout) (h : Storage) :=
  ∀q∈u.coords,∀d g,read h (u.room q true) (EqualityIndex.field d g)=some .nil

theorem Base.clear (b : u.Base I h) (s : Schedule I t ms) (addr : Tagged→ℕ) :
    u.Clear (u.decorate I addr ms h) := by
  have pass := b.pass s addr (paint_keys h (u.writes addr ms))
  have live := (b.rooms_live s addr).1
  intro q m d g
  have unused : ∀e∈u.indexRows I addr ms,
      ¬EndpointIndex.hit e (u.room q true) (EqualityIndex.field d g) := by
    rw [←u.jobs_eq s]
    intro e me hit
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp me
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp my
    have diff (f : Bool) : u.room q true≠u.room (v.tip f).point false := by
      intro eq
      exact (by decide : true≠false) (b.primary.unique _ m _ (b.primary.endpoint (s.valid _ mv) f) _ _ eq).2
    rcases hit with ⟨e,_⟩|⟨e,_⟩
    · exact diff true e
    · exact diff false e
  refine (EndpointIndex.fold_miss true _ _ _ _ pass.live unused).trans ?_
  exact (live.frame (.inr (by cases d <;> cases g <;> decide))).trans
    (b.rooms.fields _ m _ (by cases d <;> cases g <;> decide))

theorem Primary.source_mem (p : u.Primary I h) {d : Bool} {c : Cell} (m : c∈u.source d) : c.point∈u.coords := by
  apply p.coordinates.mpr
  have side : c.point∈(I.side d).toFinset := List.mem_toFinset.mpr
    (p.points d ▸ List.mem_map_of_mem (f:=Cell.point) m)
  rw [←side_union I d]
  exact Finset.mem_union_left _ side

theorem Clear.empty (clear : u.Clear h) (p : u.Primary I h) :
    EqualityFields h u.room (fun _ _ _ => none) u.source :=
  fun d c m g => clear c.point (p.source_mem m) d g

theorem Primary.stored (p : u.Primary I h) (ok : Shared I t) (same : u.Aligned t)
    (s : Schedule I t ms)
    (slots : ∀x∈u.coords,Slots h (u.locateAt x) (u.room x) (Schedule.slot ms x)) :
    ∃atlas : Atlas I u.source,atlas.Stored h u.locateAt u.room := by
  rw [←same.source]
  refine ⟨s.atlas ok,?_,?_⟩
  · intro d c m
    rw [same.source] at m
    exact slots c.point (p.source_mem m)
  · intro d c m
    rw [same.source] at m
    exact p.backlink m

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
