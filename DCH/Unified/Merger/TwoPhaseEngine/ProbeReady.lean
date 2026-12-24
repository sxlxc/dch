module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Source
public import DCH.Unified.Merger.TwoPhaseEngine.ResidentMove
import Mathlib.Tactic

/-! A newly produced child has the ordinary resident representation.
An older closed splitter can retain colored outer blocks, with guard
tests certifying which rows the next probe may skip. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay ColumnRay MergerBands
open CertRefine Fusion PhysMergerFinal.Start.Refresh
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t : State} {j : Job S T H} {x : Data} {g h f base : Heap} {z : SiteData}
  {js : List (Job S T H)} {done : List SiteData}

inductive ProbeReady (x : Data) (sd : Bool) (τ : Params) (f : Heap) (s : State)
    (j : Job S T H) : Prop
  | resident (live : Resident x sd f s j.z)
  | stamped (live : PhysMergerFinal.Start.Refresh.Stamped x sd f s j.z)
      (tests : j.z.closed = true → Stamp.Guards τ S T H j.z)

theorem ProbeReady.flags (ok : ProbeReady x sd τ f s j) : FlagsAt s j.z := by
  cases ok with
  | resident live => exact live.flags
  | stamped live _ => exact live.flags

theorem ReadBound.copy {d : BoundRec} (info : ReadBound x sd f h d)
    (same : ∀ k ∈ descriptors z, g.lookup k = h.lookup k) (m : d ∈ [z.lo,z.hi]) :
    ReadBound x sd f g d := by
  refine ⟨?_,info.visible,info.ends,info.orient⟩
  intro l ml
  refine (same _ ?_).trans (info.lines _ ml)
  change d.line = some l at ml
  simp at m
  rcases m with rfl|rfl <;> simp [descriptors,ml]

theorem ProbeReady.readBound {d : BoundRec} (res : ProbeReady x sd τ f s j)
    (same : ∀ k ∈ descriptors j.z, g.lookup k = s.heap.lookup k) (m : d ∈ [j.z.lo,j.z.hi]) :
    ReadBound x sd f g d := by
  cases res with
  | resident live => exact live.readBound same m
  | stamped live _ =>
    refine ReadBound.copy ?_ same m
    simp at m
    rcases m with rfl|rfl
    · exact live.low
    exact live.high

theorem transfer_stamp (live : PhysMergerFinal.Start.Refresh.Stamped x sd f s z)
    (same : ∀ k ∈ descriptors z ++ z.storage.keys.toList, t.heap.lookup k = s.heap.lookup k)
    (head : ∀ p q l r w, s.heap.lookup z.addr = some (siteRow z p q l r w) →
      ∃ v, t.heap.lookup z.addr = some (siteRow z p q l r v))
    (flags : saved t (arg 1) = saved s (arg 1) ∧ saved t (arg 4) = saved s (arg 4)) :
    PhysMergerFinal.Start.Refresh.Stamped x sd f t z := by
  obtain ⟨phys,l,r,ls,rs,payload,cur⟩ := live.payload
  have desc (k) (m : k ∈ descriptors z) := same k (List.mem_append_left _ m)
  refine ⟨⟨phys,l,r,ls,rs,?_,cur⟩,⟨flags.1.trans live.flags.1,flags.2.trans live.flags.2⟩,
    live.low.copy desc (by simp),live.high.copy desc (by simp)⟩
  refine ⟨?_,?_,payload.closed,payload.flags,?_,payload.plain,payload.length,payload.inner⟩
  · intro i row lk
    exact (same i (List.mem_append_right _ (Finset.mem_toList.mpr
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))))).trans (payload.storage _ _ lk)
  · obtain ⟨a,b,w,lk,rep⟩ := payload.header
    obtain ⟨v,rd⟩ := head _ _ _ _ _ lk
    exact ⟨_,_,_,rd,rep⟩
  intro line m
  refine (desc _ ?_).trans (payload.lines _ m)
  rcases m with m|m
  · simp [descriptors,show z.lo.line = some line from m]
  simp [descriptors,show z.hi.line = some line from m]

theorem ProbeReady.move (ok : ProbeReady x sd τ f s j)
    (rows : ∀ i ∈ j.z.ids, t.heap.lookup i = s.heap.lookup i)
    (flags : saved t (arg 1) = saved s (arg 1) ∧ saved t (arg 4) = saved s (arg 4)) :
    ProbeReady x sd τ f t j := by
  cases ok with
  | resident live => exact .resident (live.move rows flags)
  | stamped live tests =>
    rw [site_parts] at rows
    exact .stamped (transfer_stamp live (fun _ m => rows _ (.tail _ m))
      (fun _ _ _ _ _ rd => ⟨_,(rows _ List.mem_cons_self).trans rd⟩) flags) tests

theorem ProbeReady.source_frame {bottom : Word} (res : ProbeReady x sd τ f s j)
    (p : Refine.Pending x sd τ j) (layout : Refine.Layout base s (j::js) done bottom)
    (inc : Seed.Contains f base) (lane : LaneAccess x sd f τ S) :
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n,
      Seed.Contains f (g.erase j.z.addr) ∧ field g j.z.addr 7 = field s.heap j.z.addr 7 ∧
      Refine.Source x sd τ s j w g n := by
  cases res with
  | resident live => exact p.source_frame layout inc live lane.chain lane.pin lane.cache lane.accurate
  | stamped live tests => exact live.source_frame p layout inc lane tests

end DCH.Unified.Merger.TwoPhaseEngine.Refine
