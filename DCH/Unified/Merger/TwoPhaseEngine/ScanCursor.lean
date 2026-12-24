module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanEnabled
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
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}


variable {pending : List SiteData} {later : List Event} {input : Triple}

def WestStarts (loc : Point → Loc) (f : Heap) (js : List (Job S T H)) :=
  ∀ j ∈ js, j.z.inner ≠ [] → ∃ a ∈ ClippedChain T ∅, a.1 ≤ j.a.point.1 ∧
    field f j.z.addr 7 = .ptr (loc a).addr

theorem WestStarts.move (pre : WestStarts loc g js)
    (keep : ∀ a ∈ (js.map Job.z).flatMap SiteData.ids, h.lookup a = g.lookup a) :
    WestStarts loc h js := by
  intro u m ne
  have eq := keep u.z.addr (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,by simp [site_parts]⟩)
  simpa only [field,eq] using pre _ m ne

theorem Fork.starts (fork : Fork s t j w g n i l r) (src : Source x sd τ s j w g n)
    (free : q.colors.Uncolored (i+1)) (sight : j.z.inner ≠ [] → Sight j τ g h loc start) :
    start ∈ ClippedChain T ∅ ∧ start.1 ≤ j.a.point.1 ∧
    l.l = .ptr (loc start).addr ∧ r.l = .ptr (loc start).addr := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,hi,_⟩ := br.geometry free src.rows src.points
  have vis := sight (List.ne_nil_of_mem (List.getElem_mem hi))
  have west := br.west.trans vis.cursor
  refine ⟨vis.mem,vis.le,west,Eq.trans ?_ west⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_,rfl,rfl⟩ := br.allocation
  exact (first.kept 12 (by decide) (by decide)).symm

theorem ScanOutcome.west (res : ScanOutcome x sd τ base h s j js [] w g n q W loc start
    events bottom extra out after_ cost more pending later) (src : Source x sd τ s j w g n)
    (layout : Layout base s (j::js) [] bottom)
    (sight : j.z.inner ≠ [] → Sight j τ g h loc start)
    (tail : WestStarts loc s.heap js) : WestStarts loc out.heap more := by
  cases res with
  | paused _ park _ _ => exact tail.move (layout.pause_kept park).2
  | selected free _ _ effect _ _ _ _ =>
    obtain ⟨_,_,_,_,fork,_,_,old,⟨a,mem,le,ptr⟩,keep,_⟩ := effect
    obtain ⟨ms,low,wl,_⟩ := fork.starts src free sight
    intro job m ne
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨a,mem,le,ptr⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨start,ms,low,old.trans wl⟩
    exact tail.move keep _ m ne
  | @inverted t lft rgt i l r ex u p d mid v a b y z z' aux last e f free fork hit
      hp same west east cut first second wr wl pl pr keep log' hd inc fixed cur batch work drop =>
    obtain ⟨ms,low,cl,cr⟩ := fork.starts src free sight
    obtain ⟨_,_,_,lt,rt⟩ := cut.both
    obtain ⟨_,_,left⟩ := lt.trimmed
    obtain ⟨_,_,right⟩ := rt.trimmed
    have leftEq : p.l = l.l := by obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update;rfl
    have rightEq : d.l = r.l := by obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update;rfl
    intro job m ne
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨start,ms,low,?_⟩
      change field last.heap p.site.addr 7 = _
      rw [field,batch.frame _ _ pl.header]
      exact leftEq.trans cl
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨start,ms,low.trans (hit.left.1.trans (hit.left.2.trans hit.right.1).le),?_⟩
      change field last.heap d.site.addr 7 = _
      rw [field,batch.frame _ _ pr.header]
      exact rightEq.trans cr
    exact tail.move (h:=last.heap) (by simpa using work.2) _ m ne

theorem Visit.west {initial jobs closed prior fees}
    (seen : Visit x sd τ h loc limit W initial jobs closed prior input js done events fees)
    (init : WestStarts loc initial.heap jobs) : WestStarts loc input.heap js := by
  induction seen with
  | start => exact init
  | next _ turn ih =>
    obtain ⟨j,tail,rfl,e,_,_,_,ans⟩ := turn.physical
    apply ans.west e.src e.layout e.sight
    rw [e.packed] at ih
    exact fun _ m => ih _ (.tail _ m)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
