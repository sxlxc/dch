module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Position
public import DCH.Unified.Merger.PhysMergerFinal.Slot
import Mathlib.Tactic

/-! Follow the worklist to a flagged site and prepare the active pair using the stored kind of its boundary. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

def crossing (back : Bool) : Machine := .seq (port 27) (Fetch.load back) (enter back false)
def selected (back : Bool) : Machine := .seq (port 27) (loadWall back) (enter back true)
def setup (back : Bool) : Machine := kindSwitch back (crossing back) (selected back)
abbrev rate := Probe.allowance price

theorem setup_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (flag : w.Decides z back .nil) (args : ProbeArgs w t z s) :
    ∃ y, (setup back).Runs s y (rate * (1+xs.length)) s.size ∧
      y.heap = s.heap ∧ ∀ᶠ τ in levels, Located w τ z back y := by
  obtain ⟨hp,head,key,copy,lo,hi,nil,pad⟩ := args
  obtain ⟨frame,sp,_,left,right,inc,cache⟩ := a.copied_frame
  obtain ⟨r,heap,keep,tree,kind,dispatch⟩ := a.switch_input mem back hp head
  rw [←keep] at head key copy lo hi nil
  rcases kind with kind|kind
  · obtain ⟨l,d,line,rows,geo⟩ := a.fixed_crossing mem back kind
    obtain ⟨m,call,eq,load,_⟩ := w.load_runs rows (heap.trans hp) head key copy lo hi nil
      (tree _ _ _ pad) left right inc cache
    have spec : w.Agrees z back false (w.query t l d line) := by
      filter_upwards [geo] with τ valid
      intro S V H end_ which
      cases end_ with
      | equality e => exact valid e which
      | selected c => exact (absurd (kind.symm.trans which.1) (by decide))
    obtain ⟨y,run,same,bit⟩ := position_runs mem flag load
      (by rw [eq,heap,hp];exact included sp.eq sp.sep) inc spec (crossing_station a mem rows)
    have go := (Routine.seq_runs (port 27) call run).mono le_rfl (max_le le_rfl call.output_size)
    have full := dispatch (crossing back) (selected back) y _
      (by rw [ite_eq_left kind];exact go)
    exact ⟨y,full.mono (Probe.bound price false _) le_rfl,same.trans (eq.trans heap),bit⟩
  obtain ⟨rows,geo⟩ := a.fixed_wall mem back kind
  obtain ⟨m,call,eq,load,_⟩ := w.loadWall_runs rows (heap.trans hp) head lo hi nil
    (tree _ _ _ pad) left right inc
  have spec : w.Agrees z back true (Exact.point (if back then z.hi else z.lo).vertex) := geo
  obtain ⟨y,run,same,bit⟩ := position_runs mem flag load
    (by rw [eq,heap,hp];exact included sp.eq sp.sep) inc spec
    (by filter_upwards with τ using wall_station rows)
  have go := (Routine.seq_runs (port 27) call run).mono le_rfl (max_le le_rfl call.output_size)
  have full := dispatch (crossing back) (selected back) y _
    (by rw [ite_eq_right (by rw [kind];decide)];exact go)
  exact ⟨y,full.mono (Probe.bound price true _) le_rfl,same.trans (eq.trans heap),bit⟩


def site (side back : Bool) (i : Fin 24) : Machine :=
  .seq (port 27) (seekAt side i) (setup back)

def siteTime (n : ℕ) := seekFee + 1 + rate * (1+n)

theorem site_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    {i : Fin 24} (at_ : w.sites[i.val]? = some z) (flag : w.Decides z back .nil) :
    ∃ y, (site b back i).Runs (crossingBank w t) y (siteTime xs.length)
      (copied t w.a.pivot).size ∧ y.heap = (copied t w.a.pivot).heap ∧
      ∀ᶠ τ in levels, Located w τ z back y := by
  obtain ⟨v,seek,hp,_,off|hit⟩ := a.seekAt_runs i
  · exact (off.2 _ at_ mem).elim
  obtain ⟨z',eq,_,args⟩ := hit
  obtain rfl := Option.some.inj (eq.symm.trans at_)
  obtain ⟨y,call,same,ok⟩ := setup_runs a mem flag args
  exact ⟨y,(Routine.seq_runs (port 27) seek call).mono le_rfl (max_le le_rfl seek.output_size),
    same.trans hp,ok⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
