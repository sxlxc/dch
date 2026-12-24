module

public import DCH.Merger.Machine.ReplaceStartRooms

/-! The final pass installs the finite event pointers in fields five
and six and releases the temporary tickets. The list of entries fed to
the enrollment proof is a projection of the actual jobs. -/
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

open EndpointIndex

def enroll (h : Storage) : List Job → TimeM ℕ Storage
  | [] => do TimeM.tick 1; pure h
  | e::es => do
    TimeM.tick 9
    enroll (EndpointIndex.paint true h e.1) es

theorem enroll_spec (h : Storage) (jobs : List Job) :
    (enroll h jobs).ret=(jobs.map Prod.fst).foldl (EndpointIndex.paint true) h ∧
    (enroll h jobs).time=9*jobs.length+1 := by
  induction jobs generalizing h with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    rw [enroll]
    simp only [TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,List.map_cons,List.foldl_cons,
      List.length_cons,(ih _).1,(ih _).2]
    exact ⟨trivial,by omega⟩

def indexRows (u : Layout) (I : Inputs) (addr : Tagged→ℕ) (ms : List Match) :=
  Entries I u.locateAt u.room addr (ms.map Match.tag)

theorem jobs_eq (u : Layout) (s : Schedule I t ms) (addr : Tagged→ℕ) :
    ((ms.map (u.job addr)).map Prod.fst)=u.indexRows I addr ms := by
  rw [List.map_map,indexRows,Entries,List.map_map]
  apply List.map_congr_left
  intro v m
  simp only [Function.comp_apply,job,(s.valid _ m).partner s.ok s.gp s.ex]

theorem index_keys (es : List Entry) (h : Storage) :
    (es.foldl (EndpointIndex.paint true) h).keys=h.keys := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons,ih,EndpointIndex.paint_keys]

structure IndexPass (u : Layout) (h : Storage) (I : Inputs) (addr : Tagged→ℕ)
    (ms : List Match) : Prop where
  live : ∀e∈u.indexRows I addr ms,EndpointIndex.Live h e
  split : ∀e∈u.indexRows I addr ms,u.Private e.outgoing ∧ u.Private e.incoming

theorem Base.pass (b : u.Base I h) (s : Schedule I t ms) (addr : Tagged→ℕ)
    (keys : k.keys=h.keys) : u.IndexPass k I addr ms := by
  have stay : ∀e∈u.indexRows I addr ms,u.Private e.outgoing ∧ u.Private e.incoming := by
    rw [←u.jobs_eq s]
    intro e m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mx
    exact ⟨⟨_,b.primary.endpoint (s.valid _ mv) true,false,rfl⟩,
      ⟨_,b.primary.endpoint (s.valid _ mv) false,false,rfl⟩⟩
  refine ⟨fun e m => ?_,stay⟩
  rw [EndpointIndex.Live,keys]
  exact ⟨b.live (stay e m).1,b.live (stay e m).2⟩

def marked (u : Layout) (I : Inputs) (addr : Tagged→ℕ) (ms : List Match) (h : Storage) :=
  (u.indexRows I addr ms).foldl (EndpointIndex.paint true) h

theorem IndexPass.protect (a : u.IndexPass h I addr ms) : u.Protect h (u.marked I addr ms h) := by
  intro i _ no
  refine keeps_of_reads (fun f => fold_miss true _ _ _ _ a.live ?_)
  intro e m hit_
  rcases hit_ with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact no (a.split _ m).1
  · exact no (a.split _ m).2

theorem IndexPass.frame (a : u.IndexPass h I addr ms) (i : ℕ) {f : Fin 9} (small : f<5) :
    read (u.marked I addr ms h) i f=read h i f := by
  apply fold_miss true _ _ _ _ a.live
  intro e _ hit_
  rcases hit_ with ⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] at small <;> exact absurd small (by decide)

theorem IndexPass.slots (a : u.IndexPass h I addr ms) {data : Bool→Option Data}
    (old : Slots h (u.locateAt q) (u.room q) data)
    (hold : Keeps h (u.marked I addr ms h) (u.locateAt q)) :
    Slots (u.marked I addr ms h) (u.locateAt q) (u.room q) data := by
  refine ⟨(hold.word 7).trans old.first,(a.frame _ (by decide)).trans old.second,
    fun g m => (a.frame _ (by decide)).trans (old.empty g m),?_⟩
  intro g x m
  have z := old.used g x m
  exact ⟨(a.frame _ (by decide)).trans z.edit,(a.frame _ (by decide)).trans z.keep,
    (a.frame _ (by decide)).trans z.target⟩

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
