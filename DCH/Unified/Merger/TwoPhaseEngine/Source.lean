module
public import DCH.Unified.Merger.PhysMergerStep
public import DCH.Unified.Merger.ColumnRay
public import DCH.Unified.Merger.DisjointCoreTwoPhase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}

/-- The historical index shared by the incidence scan and the spine front.
The reverse source precedes extraction. For a scan it is still in the
exterior, whereas the spine front has already detached both directions. -/
structure StageSource (r : ℕ) (_I _J : Inputs) (_K _G : Finset Point)
    (b flip : Bool) (_p : Point) (xs : List Point) (_f : Heap) where
  x : Data
  data : Data
  a : Anchors
  lo : Loc
  hi : Loc
  patch : PatchRows (data.lane b) lo hi flip b xs
  reverseSource : List SiteData
  graph : ∃ h, Graph x r h

abbrev ofScan (scan : ReachableScan D r I J K G u b flip p xs f s) :
    StageSource r I J K G b flip p xs f :=
  ⟨scan.x,scan.data,scan.a,scan.lo,scan.hi,scan.patch,scan.data.archive b,
    PacketSite.edit_graph scan.scan.edit.edit.edit⟩

variable {scan : StageSource r I J K G b flip p xs f}

/-- The historical order and the incidence queue are distinct. Keep the
original archive cuts so that equalities omitted by the index are available. -/
structure Slab (τ : Params) (scan : StageSource r I J K G b flip p xs f) where
  view : SpliceView
  old : view.old = TieBookWrapper.winner τ I K p
  fresh : view.fresh = (packet flip b xs).map (TaggedPoint.eval τ)
  patch : scan.patch.rows.map (Loc.eval τ) = view.patch
  w : History.GuardAt τ I J K G b scan.x scan.a scan.lo scan.hi view
  fr : FringeInput w.faces.part w.pair.back view (scan.lo.eval τ) (scan.hi.eval τ)
    ((painted τ J G).side b).toFinset
  rows : List (Bool × SiteData)
  aligned : List.Forall₂ (HistoricalRow τ view (scan.x.family τ (!b))) w.faces.part.live.bands rows
  nonempty : 1 ≤ rows.length
  small : rows.length ≤ 24
  source : ∀ d, ∃ pre post, History.plain scan.x (if d then b else !b) =
    pre ++ (stream d rows ++ post)
  count : (stream true rows).length = History.reverseCount w.faces.part.live.bands
  exterior : ∀ z ∈ stream true rows, z ∈ scan.reverseSource
  chains : ∀ d, ChainAt (scan.data.lane d) τ ((painted τ J G).side d).toFinset
  cert : Certificate τ (painted τ I K) scan.x

theorem slab_exists (scan : ReachableScan D r I J K G u b flip p xs f s) :
    ∀ᶠ τ in levels, Nonempty (Slab τ (ofScan scan)) := by
  obtain ⟨_,_,lanes,_,_,wait,_⟩ := scan.handoff.split
  obtain ⟨_,logic⟩ := scan.scan.edit.edit.edit.history.1
  filter_upwards [scan.history,wait.chains,logic.cert] with τ hist paths cert
  obtain ⟨v,old,fresh,patch,w,⟨fr⟩,⟨rows,al,l,h,fw,bw,n,ext,_⟩,_⟩ := hist
  rw [lanes] at paths
  exact ⟨⟨v,old,fresh,patch,w,fr,rows,al,l,h,by intro d;cases d;exact fw;exact bw,
    n,ext,paths,cert⟩⟩

def Slab.sites (a : Slab τ scan) := a.rows.map Prod.snd

theorem Slab.archive (a : Slab τ scan) {d : Bool} {z : SiteData} (m : z ∈ stream d a.rows) :
    z ∈ scan.x.archive (if d then b else !b) ∧ z.owner = none ∧ z.polarity = (if d then b else !b) := by
  obtain ⟨pre,post,eq⟩ := a.source d
  have h : z ∈ History.plain scan.x (if d then b else !b) := by rw [eq];simp [m]
  obtain ⟨ms,plain⟩ := List.mem_filter.mp h
  have mem := Data.mem_serial.mp ms
  exact ⟨mem,by simpa using plain,(a.cert.directions _).polarity z mem⟩

theorem Slab.closed (a : Slab τ scan) :
    ∃ old, Graph scan.x r old ∧ ∀ z ∈ a.sites, z.owner = none ∧ CutList.ClosedSite scan.x old z := by
  obtain ⟨old,graph⟩ := scan.graph
  refine ⟨old,graph,?_⟩
  intro z m
  obtain ⟨⟨d,y⟩,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,plain,_⟩ := a.archive (d:=d) (z:=y) (List.mem_map.mpr
    ⟨(d,y),List.mem_filter.mpr ⟨hit,by simp⟩,rfl⟩)
  refine ⟨plain,CutList.Contents.closed (fun _ _ => rfl) graph ?_⟩
  cases e : (if d then b else !b) <;> rw [e] at mem <;> simp [Data.both,mem]

end DCH.Unified.Merger.TwoPhaseEngine
