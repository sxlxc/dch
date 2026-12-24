module
public import DCH.Unified.Merger.TwoPhaseEngine.ProbeReady
public import DCH.Unified.Merger.TwoPhaseEngine.ScanRun
public import DCH.Unified.Merger.TwoPhaseEngine.ContactPaths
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


variable {m : ℕ} {bottom : Word}

/-- The worklist head determines the detached probe heap. The cursor in
the header is unchanged by detaching the splitter tree. -/
theorem Enabled.of_pending (data : ScanData x sd τ h S T H loc)
    (layout : Layout base s (j::js) [] bottom) (space : Space m (j::js) [])
    (bound : peak base m + 9 ≤ limit) (inc : Seed.Contains h base)
    (resident : ProbeReady x sd τ h s j) (pending : Pending x sd τ j)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (cursor : j.z.inner ≠ [] → field s.heap j.z.addr 7 = .ptr (loc start).addr ∧
      start ∈ ClippedChain T ∅ ∧ start.1 ≤ j.a.point.1)
    (windows : ∀ {w g n t i l r c}, Source x sd τ s j w g n →
      Fork s t j w g n i l r → ∀ (q : PayloadQuery j.state j.a j.d)
      (free : q.colors.Uncolored (i+1)), Fits j c i free.real.2 →
        NormalWindow x sd τ loc c t.heap l r)
    (retained : ∀ z ∈ done, Clean base z) (log : Contact.Log base events)
    (search : Bool → Update.Query) (scratch extra : Bank) :
    Nonempty (Enabled x sd τ h loc limit (packScan s scratch extra) j js done events) := by
  have lane := data.contact.lane
  obtain ⟨⟨query⟩,w,g,n,sub,eq,src⟩ := resident.source_frame pending layout inc lane
  refine ⟨s,scratch,extra,rfl,(Nat.add_le_add_right (space.cap layout) 9).trans bound,
    w,g,n,src,bottom,base,layout,retained,query,model,start,?_,?_,pending.lane.subset,log,
    inc,by rw [pending.keys,Candidate.keys,List.length_map],search⟩
  · intro ne
    obtain ⟨ptr,mem,le⟩ := cursor ne
    exact data.contact.sight (eq.trans ptr) sub pending.lane.subset mem le
  intro t i l r c fork free fit
  exact windows src fork query free fit

end DCH.Unified.Merger.TwoPhaseEngine.Refine
