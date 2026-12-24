module

public import DCH.Merger.Machine.ReplaceStartBlank

/-! A concrete heap supplying the entire bridge interface of
Replace. The finite archive, ray header, incidents and read-only
locator table are proved on the very same heap as the costed loop. -/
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

variable {b : Batch}

theorem Allocated.events (a : u.Allocated I h ms b addr)
    (p : u.Base I h) (s : Schedule I t ms) (done : u.Published I b.heap k addr ms) :
    FiniteArchive k I u.locateAt u.room addr u.owned := by
  have member (z : Tagged) (m : z∈I.eventSet) : z∈ms.map Match.tag := by
    rw [←s.all_] at m
    exact List.mem_toFinset.mp m
  have fresh (z : Tagged) (m : z∈I.eventSet) := a.private_ z (member z m)
  have live (z : Tagged) (m : z∈I.eventSet) : Filled I u.locateAt k z (addr z) := by
    have row := a.filled z (member z m)
    exact row.stable (done.protect _ row.live (fun pr => fresh _ m (p.live pr)))
  refine ⟨?_,done.index,p.primary.separate,fun z m _ => (live _ m).column,
    fun z m _ => (live _ m).partner,fun z m _ src => fresh z m (p.primary.rows src),?_⟩
  · intro x mx y my
    exact (List.nodup_map_iff_inj_on s.once).mp a.distinct _ (member x mx) _ (member y my)
  · intro z m _ x mx f eq
    exact fresh z m (eq ▸ p.room_live (p.primary.coordinates.mpr mx) f)

def Represented (u : Layout) (I : Inputs) (h : Storage) (dir : ℕ) (addr : Tagged→ℕ) :=
  ∃atlas : Atlas I u.source,
    BridgeImage h I u.root u.l u.r u.A u.B u.es u.room dir addr (fun _ => none) atlas

theorem Allocated.represented (a : u.Allocated I h ms b addr)
    (p : u.Known h I t) (s : Schedule I t ms) (initial : u.Directory dir h)
    (empty_ : Correct I (fun _ => none))
    (done : u.Published I b.heap k addr ms) : u.Represented I k dir addr := by
  have protect := Protect.trans (show u.Protect h b.heap from fun i m _ => a.stable i m) done.protect
  have after := p.base.primary.stable (protect.fields p.base.primary)
  obtain ⟨atlas,resident⟩ := after.stored p.shared p.aligned s done.slots
  obtain ⟨main,cache,table,reserved,sep,_⟩ := initial.stable p.base.primary protect
  have rays : RayArchive k I u.root dir u.source u.locateAt u.room addr (fun _ => none) u.owned := by
    refine ⟨main,cache,table,?_,empty_,?_,?_,reserved,fun x m => sep x (after.coordinates.mpr m),?_,?_⟩
    all_goals intro i e m; cases m
  exact ⟨atlas,after.ready,resident,after.private_,after.unique,⟨a.events p.base s done,rays⟩,
    after.incoming,after.hidden,after.shown⟩

structure Installed (u : Layout) (I : Inputs) (h k : Storage) (dir : ℕ) (addr : Tagged→ℕ)
    (ms : List Match) : Prop where
  links : u.Represented I k dir addr
  clear : u.Clear k
  names : (allocate h ms).ret.jobs=ms.map (u.job addr)
  space : k.keys.card=h.keys.card+I.eventSet.card
  primary : u.Primary I k
  endLink : ∀z∈I.eventSet,read k (addr z) 1=some .nil

theorem Known.build (p : u.Known h I t) (s : Schedule I t ms)
    (initial : u.Directory dir h) (empty_ : Correct I (fun _ => none)) :
    ∃addr,u.Installed I h (buildRooms h ms).ret dir addr ms := by
  obtain ⟨addr,a⟩ := p.allocate s.valid s.once
  have allocated := p.stable a.stable
  have done := allocated.base.publish s addr
  rw [buildRooms,TimeM.ret_bind,a.jobs,(mount_eq _ _ s _).1]
  have count : I.eventSet.card=ms.length := by
    rw [←s.all_,List.toFinset_card_of_nodup s.once,List.length_map]
  refine ⟨addr,a.represented p s initial empty_ done,allocated.base.clear s addr,a.jobs,
    by rw [done.keys,a.size,count],allocated.base.primary.stable (done.protect.fields allocated.base.primary),?_⟩
  intro z m
  have hit : z∈ms.map Match.tag := List.mem_toFinset.mp (s.all_ ▸ m)
  have row := a.filled z hit
  exact (row.stable (done.protect _ row.live (fun pr => a.private_ _ hit (p.base.live pr)))).endLink

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
