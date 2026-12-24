module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanProgress
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)
open GuardWindowBridge Schedule
variable {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}

def scanLoop : TripleCode :=
  repeatWhileNeq (primary (port 0)) (primary (slot (arg 9))) (primary (port 27)) scanRound

structure Enabled (x : Data) (sd : Bool) (τ : Params) (h : Heap) (loc : Point → Loc)
    (limit : ℕ) (input : Triple) (j : Job S T H) (js : List (Job S T H))
    (done : List SiteData) (events : List Event) where
  state : State
  scratch : Bank
  extra : Bank
  packed : input = packScan state scratch extra
  cap : j.cap state + 9 ≤ limit
  w : Word
  g : Heap
  n : ℕ
  src : Source x sd τ state j w g n
  bottom : Word
  base : Heap
  layout : Layout base state (j::js) [] bottom
  retained : ∀ z ∈ done, Clean base z
  query : PayloadQuery j.state j.a j.d
  model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1
  start : Point
  sight : j.z.inner ≠ [] → Sight j τ g h loc start
  windows : ∀ {t i l r c}, Fork state t j w g n i l r →
    ∀ free : query.colors.Uncolored (i+1), Fits j c i free.real.2 →
      NormalWindow x sd τ loc c t.heap l r
  sub : j.z.inner ⊆ x.lane sd
  log : Contact.Log base events
  inc : Seed.Contains h base
  len : j.z.keys.length = j.z.inner.length
  search : Bool → Update.Query

structure ScanData (x : Data) (sd : Bool) (τ : Params) (h : Heap)
    (S T : Finset Point) (H : Finset Shortcut) (loc : Point → Loc) : Prop where
  contact : Contact.Input x sd h τ S T H loc
  lanes : ∀ d, SpineFront.LaneRows h d (x.lane d)
  cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)
  clipped : Wing.ClippedSurface x (!sd) h τ T H ∧ Wing.ClippedSigns h x (!sd) τ

variable {input : Triple} {pending : List SiteData} {later : List Event}

structure Turn (x : Data) (sd : Bool) (τ : Params) (h : Heap) (loc : Point → Loc) (limit : ℕ)
    (W : EdgeWindows S (discretize T H)) (input : Triple) (js : List (Job S T H))
    (done : List SiteData) (events : List Event) (out : Triple) (more : List (Job S T H))
    (pending : List SiteData) (later : List Event) (k cost : ℕ) : Prop where
  physical : ∃ j tail, js = j::tail ∧ ∃ e : Enabled x sd τ h loc limit input j tail done events,
    ∃ after_ parked, pending = parked ++ done ∧ ScanOutcome x sd τ e.base h e.state j tail [] e.w e.g e.n e.query W loc e.start
      events e.bottom e.extra out after_ cost more parked later
  ne : ¬Halt input
  run : scanRound.Runs input out (k+cost) limit
  progress : Progress τ W js events out (reserve more pending) more done pending later cost
  clean : ∀ z ∈ pending, Clean out.heap z
  bill : TreeBill (reserve js done) (reserve more pending) k opFee

theorem Enabled.turn (enabled : Enabled x sd τ h loc limit input j js done events)
    (data : ScanData x sd τ h S T H loc)
    (head : input.reg (primary (slot (Emit.source 3))) = headE events)
    (W : EdgeWindows S (discretize T H)) :
    ∃ out more pending later k cost, Turn x sd τ h loc limit W input (j::js) done events
      out more pending later k cost := by
  have hd : saved enabled.state (Emit.source 3) = headE events := by
    rw [enabled.packed,packScan.get] at head;exact head
  obtain ⟨y,k,fee,after_,more,pending,later,run,_,trace,ans⟩ := scanRound_runs enabled.src enabled.layout
    enabled.query W enabled.model enabled.sight enabled.windows data.contact enabled.sub
    events enabled.log hd data.lanes enabled.inc data.cuts enabled.search enabled.len enabled.scratch enabled.extra
  obtain ⟨prog,keep,clean⟩ := ans.progress enabled.src enabled.sight enabled.log (by simp) hd
  have eq := prog.bill
  subst after_
  have bill : TreeBill (reserve (j::js) []) (reserve more pending) k opFee := by
    simpa using trace.sum
  have pay : TreeBill (reserve (j::js) done) (reserve more (pending++done)) k opFee := by
    simpa [reserve,archiveReserve,Nat.add_assoc] using bill.frame (archiveReserve done)
  refine ⟨_,more,pending++done,later,k,fee,⟨j,js,rfl,enabled,_,_,rfl,ans⟩,?_,?_,
    ⟨prog.decrease,?_,prog.work,prog.cur,prog.done,rfl,prog.eventsKept,prog.log,prog.head⟩,?_,pay⟩
  · unfold Halt
    rw [enabled.packed,packScan.get,packScan.get,enabled.src.head]
    have nil : enabled.state.reg (slot (arg 9)) = .nil := enabled.src.zero
    rw [nil];simp
  · rw [enabled.packed];exact run.mono le_rfl enabled.cap
  · intro ext
    simpa only [List.nil_append,List.append_assoc] using prog.trace (done ++ ext)
  intro z m
  exact (List.mem_append.mp m).elim (clean _) (fun p => (enabled.retained _ p).mono keep)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
