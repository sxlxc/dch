module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Flanks
public import DCH.Unified.Merger.TwoPhaseEngine.CursorPending
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


open OracleArray
open SplitterFast (fastSplitter)

/-- The source interval is inclusive, so a selected endpoint participates
in the splitter even when it appears in the preceding interval. -/
structure Interval (x : Data) (sd : Bool) (τ : Params) (vs : List Loc)
    (p q : SiteEnd S T H) : Prop where
  sorted : p.Ordered q
  sub : vs.Sublist (x.lane sd)
  items : vs.map (Loc.eval τ) = closedPart (UpperChain S) p.point.1 q.point.1
  span : ∀ t ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) t
  model : RoofSite S T (discretize T H) H p.point.1 q.point.1
  above : ∀ t ∈ Ioo p.point.1 q.point.1, roof (UpperChain S) t < roof (UpperChain (discretize T H)) t

theorem Interval.pending (seg : Interval x sd τ vs p q)
    (chain : ChainAt (x.lane sd) τ S) (lo : l.matches τ false p) (hi : d.matches τ true q)
    (rows : SliceRows p.point q.point s.rows) (fresh : s = .fresh s.rows)
    (i : ℕ) : Pending x sd τ (target sd i l d vs handle phi g p q s) := by
  refine ⟨seg.sorted,rows,fresh,lo,hi,seg.items.trans rows.points.symm,rfl,rfl,rfl,seg.sub,?_⟩
  intro v m
  change v ∈ vs at m
  have hit := List.mem_map_of_mem (f:=Loc.eval τ) m
  rw [seg.items,closedPart,List.mem_filter,decide_eq_true_eq] at hit
  exact TwoPhaseEngine.Cursor.inner_neighbors chain (seg.sub.subset m) (seg.span _ hit.2)

theorem request (tab : CandidateTable S) (seg : Interval x sd τ vs p q)
    (chain : ChainAt (x.lane sd) τ S) (lo : l.matches τ false p) (hi : d.matches τ true q)
    (opp : Contact.Opposite S T T) (cuts : ∀ c ∈ H, c.Local (upperClosure S) (upperClosure T))
    (ports : Ports v l d u w handle) (payload : Payload v base l d g)
    (low : ReadBound x sd h v.heap l) (high : ReadBound x sd h v.heap d)
    (tree : ∃ c, fastSplitter.closed handle (Candidate.header sd 0 l d vs handle phi g).entries c phi g)
    (guards : Stamp.Guards τ S T H (Candidate.header sd 0 l d vs handle phi g))
    (range : ∃ u' w' c e, Bracket τ T u u' c ∧ Bracket τ T w' w e ∧
      OpeningSpan T H p.point.1 q.point.1 c e k) :
    ∃ jobs, Request x sd h base τ v u w tab k jobs ∧ ∀ i, (jobs i).a = p ∧ (jobs i).d = q := by
  let a := ColumnArray.build (UpperChain S) (upperChain_increasing S)
  have ok (x : ℝ) : a.Valid x := ColumnArray.valid_build (upperChain_increasing S) _
  have lt := seg.sorted.1
  have found := tab.interval_correct a p.point q.point lt.le (ok _) (ok _)
  have frame := CandidateFrame.start tab a p.point q.point lt.le (ok _) (ok _)
  let cells := fun i => target sd i l d vs handle phi g p q (.fresh (tab.interval a p.point q.point).handle)
  obtain ⟨⟨a,ma,la⟩,_⟩ := (discretize_innerSpan _).mp (seg.model.outerSpan _ ⟨le_rfl,lt.le⟩)
  obtain ⟨_,b,mb,lb⟩ := (discretize_innerSpan _).mp (seg.model.outerSpan _ ⟨lt.le,le_rfl⟩)
  refine ⟨cells,⟨⟨l,d,vs,handle,phi,g,p,q,_,rfl⟩,?_,range,⟨a,ma,la.le⟩,⟨b,mb,lb.le⟩,frame⟩,
    fun _ => ⟨rfl,rfl⟩⟩
  intro i
  exact ⟨ports,payload,low,high,tree,guards,seg.pending chain lo hi found rfl i,
    flanks opp cuts seg.model seg.above lt,seg.model,seg.above⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
