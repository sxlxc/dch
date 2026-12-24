module

public import DCH.Merger.Machine.ReplaceStartEnroll

/-! Composition of the bridge writes and event enrollment on the
allocated heap. The two walks affect disjoint sets of fields within
the private rooms. -/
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

def decorate (u : Layout) (I : Inputs) (addr : Tagged→ℕ) (ms : List Match) (h : Storage) :=
  u.marked I addr ms ((u.writes addr ms).foldl paint h)

structure Published (u : Layout) (I : Inputs) (h k : Storage) (addr : Tagged→ℕ)
    (ms : List Match) : Prop where
  protect : u.Protect h k
  keys : k.keys=h.keys
  slots : ∀q∈u.coords,Slots k (u.locateAt q) (u.room q) (Schedule.slot ms q)
  index : EndpointIndex.Image k I u.room addr I.eventSet

theorem Primary.separate (p : u.Primary I h) : Set.InjOn (fun q => u.room q false) I.points := by
  intro x mx y my eq
  exact (p.unique x (p.coordinates.mpr mx) y (p.coordinates.mpr my) false false eq).1

theorem Base.publish (b : u.Base I h) (s : Schedule I t ms) (addr : Tagged→ℕ) :
    u.Published I h (u.decorate I addr ms h) addr ms := by
  let k := (u.writes addr ms).foldl paint h
  have keys : k.keys=h.keys := paint_keys ..
  obtain ⟨live,safe⟩ := b.rooms_live s addr
  have pass := b.pass s addr keys
  have clean : EndpointIndex.Image k I u.room addr ∅ := by
    apply EndpointIndex.Image.blank
    intro x mx g
    apply Eq.trans (live.frame (.inr (by cases g <;> decide)))
    exact b.rooms.incoming _ (b.primary.coordinates.mpr mx) _ (by cases g <;> decide)
  have finite_ : ∀z∈ms.map Match.tag,z∈I.eventSet ∧ z.tag=.finite := by
    intro z m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact ⟨(s.valid _ mv).issued,(s.valid _ mv).finite⟩
  have installed := EndpointIndex.enroll_image (loc:=u.locateAt) s.ok s.gp s.ex
    b.primary.separate clean finite_ pass.live
  rw [Finset.empty_union] at installed
  refine ⟨safe.trans pass.protect,(index_keys _ _).trans keys,?_,?_⟩
  · intro x m
    have pub := (b.primary.position m).1
    have ne := b.primary.off pub
    exact pass.slots (b.slots s addr m) (pass.protect _ ((safe _ (b.primary.rows pub) ne).live
      (b.primary.rows pub)) ne)
  · exact s.all_ ▸ installed

def mount (h : Storage) (jobs : List Job) : TimeM ℕ Storage := do
  let k ← deposit h jobs
  enroll k jobs

theorem mount_eq (h : Storage) (u : Layout) (s : Schedule I t ms) (addr : Tagged→ℕ) :
    (mount h (ms.map (u.job addr))).ret=u.decorate I addr ms h ∧
    (mount h (ms.map (u.job addr))).time=44*ms.length+2 := by
  simp only [mount,TimeM.ret_bind,TimeM.time_bind,(deposit_spec ..).1,(deposit_spec ..).2,
    (enroll_spec ..).1,(enroll_spec ..).2,List.length_map,u.jobs_eq s]
  exact ⟨rfl,by omega⟩

def buildRooms (h : Storage) (ms : List Match) : TimeM ℕ Storage := do
  let b ← allocate h ms
  mount b.heap b.jobs

theorem buildRooms_time (h : Storage) (u : Layout) (s : Schedule I t ms)
    (valid : u.Known h I t) :
    (buildRooms h ms).time=78*ms.length+3 := by
  obtain ⟨addr,a⟩ := valid.allocate s.valid s.once
  rw [buildRooms,TimeM.time_bind,allocate_time,a.jobs,(mount_eq _ _ s _).2]
  omega

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
