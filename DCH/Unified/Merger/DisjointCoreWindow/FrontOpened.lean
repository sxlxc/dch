module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontSites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open DisjointCoreTwoPhase SearchBounds Opening Overlay

theorem SiteFacts.opened {s : Opening.Mem} {x : Data} {z : SiteData} {lane : Bool → List Loc}
    (facts : SiteFacts s.heap x z) (inner : z.inner.Sublist (lane z.polarity))
    (read : ∀ rest, Split s.heap z.storage rest → Reads (rest.erase z.addr) (lane z.polarity) z) :
    OpenedSite (phaseView s) lane z := by
  obtain ⟨rest,sp,_,tree⟩ := facts.tree
  exact ⟨facts.plain,facts.separate,facts.lines,inner,facts.length,rest,sp,read _ sp,tree⟩

theorem Opening.Batch.stops {S V T : Finset Point} {H : Finset Shortcut}
    {lane : List Loc} {bands : List (SiteBand S V H)} {h : Heap} {table : ℕ → Cursor.Ends}
    {zs ys : List SiteData} {n m : ℕ} {gone : Finset ℕ} {z : SiteData}
    (batch : Batch h table n zs ys m gone) (staged : Staged table lane T n bands)
    (len : bands.length = ys.length) (hit : z ∈ ys) (back : Bool)
    (reg : (boundary z back).kind ≠ .inverted) :
    ∃ pre vs post, lane = pre ++ vs ++ post ∧
      field h z.addr (outer back) =
        (if back then Direct.last (pre ++ vs) else Direct.first (vs ++ post)) ∧
      field h (boundary z back).addr 3 =
        (if back then Direct.last pre else Direct.first post) := by
  induction batch generalizing bands with
  | nil => contradiction
  | @cons n _ y _ ys _ _ _ _ _ row _ ih =>
    cases bands with
    | nil => simp at len
    | cons band tail =>
      obtain ⟨eq,more⟩ := staged
      rcases List.mem_cons.mp hit with rfl|rest
      · obtain ⟨p,q,rd,_⟩ := row.rows
        rw [eq] at rd
        have st := Cursor.stops (z:=z) (next:=first ys) (lane:=lane) (T:=T) (band:=band)
          (h:=h) ⟨p,q,rd⟩ back reg
        let w := sharpWindow (UpperChain T) (upperChain_increasing T) band.lo band.hi
        let i := w.before.length
        let j := w.middle.length + 1
        exact ⟨lane.take i,(lane.drop i).take j,(lane.drop i).drop j,
          by rw [List.append_assoc,List.take_append_drop,List.take_append_drop],st⟩
      exact ih more (Nat.succ.inj len) rest

open Opening SideQueue CutList RetireQueue
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}
variable (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
include out

theorem Scanned.opened {d : WindowData}
    (lane : d.lane = data.lane) (queue : d.windowSites = side zs (!b))
    (sp : Spliced d J G (x.reserve - archiveReserve (side zs b)))
    (wait : Waiting (phaseView t) {d with windowSites := ys} J G (d.reserve + surcharge m))
    {S V T : Finset Point} {H : Finset Shortcut}
    {bands : List (SiteBand S V H)} (staged : Staged (ends s) (data.lane b) T 32 bands)
    (len : bands.length = ys.length)
    (inner : ∀ z ∈ ys, z.inner.Sublist (data.lane z.polarity))
    (read : ∀ z ∈ ys, ∀ rest, Split t.heap z.storage rest →
      Reads (rest.erase z.addr) (data.lane z.polarity) z)
    (live : ∀ j, Direct.Live data t.heap j) :
    OpenedFrame (phaseView t) d J G (x.reserve - archiveReserve (side zs b)) ys := by
  have addr : ys.map SiteData.addr = d.windowSites.map SiteData.addr := by
    rw [queue,out.batch.addresses]
  refine ⟨sp,wait.exterior,wait.tape,wait.directory,addr ▸ List.Perm.refl _,
    wait.rows,wait.head,wait.initial,wait.zero,wait.retired_nil,wait.jobs_nil,wait.retained_nil,
    wait.forward_nil,wait.previous_nil,wait.emit_blank,wait.events_nil,wait.flags,wait.distinct,
    wait.tape_off,?_,wait.chains,data,lane.symm,live,?_⟩
  · intro z mz
    rw [lane];exact (out.site mz).opened (inner _ mz) (read _ mz)
  intro z mz back reg
  rw [lane,out.uniform z mz,Bool.not_not]
  exact out.batch.stops staged len mz back reg

end DCH.Unified.Merger.DisjointCoreWindow
