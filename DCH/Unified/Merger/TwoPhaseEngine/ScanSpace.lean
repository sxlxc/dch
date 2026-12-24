module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanCursor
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
variable {m : ℕ}

/-- The overlapping pivot is the only duplicated entry. The two trim
operations can only shorten their respective candidate lists. -/
theorem ScanOutcome.space (res : ScanOutcome x sd τ base h s j js [] w g n q W loc start
    events bottom extra out after_ cost more pending later) (src : Source x sd τ s j w g n)
    (room : Space m (j::js) done) : Space m more (pending ++ done) := by
  cases res with
  | paused _ park _ _ => exact room.pause park
  | selected free fits _ effect _ _ _ _ =>
    obtain ⟨_,_,_,_,fork,west,east,_⟩ := effect
    exact room.split src fork free fits west east
  | @inverted t lft rgt i l r ex u p d mid v a b y z z' aux last e f free fork hit
      hp same west east cut first second wr wl pl pr keep log' hd inc fixed cur batch work drop =>
    obtain ⟨bound,all⟩ := room
    obtain ⟨_,_,_,br,_⟩ := fork
    obtain ⟨_,hi,_⟩ := br.geometry free src.rows src.points
    obtain ⟨_,_,_,lt,rt⟩ := cut.both
    obtain ⟨_,_,left⟩ := lt.trimmed
    obtain ⟨_,_,right⟩ := rt.trimmed
    constructor
    · have lsize := left.sublist.length_le
      have rsize := right.sublist.length_le
      rw [br.xl,List.length_take] at lsize
      rw [br.xr,List.length_drop] at rsize
      simp only [occupancy,DisjointCore.slots,List.map_cons,List.length_append,List.length_cons,
        List.map_append,List.sum_append,List.sum_cons,probes,Job.budget,cutWest,cutEast,
        SiteEnd.point,Crossing.Contact.finish,ite_true,Bool.false_eq_true,ite_false,List.nil_append]
        at bound drop ⊢
      omega
    intro job mj
    rcases List.mem_cons.mp mj with rfl|mj
    · exact left.opened.storage
    rcases List.mem_cons.mp mj with rfl|mj
    · exact right.opened.storage
    exact all _ (.tail _ mj)

theorem Visit.space {initial jobs closed prior fees}
    (seen : Visit x sd τ h loc limit W initial jobs closed prior input js done events fees)
    (init : Space m jobs closed) : Space m js done := by
  induction seen with
  | start => exact init
  | next _ turn ih =>
    obtain ⟨j,tail,rfl,e,_,_,rfl,ans⟩ := turn.physical
    exact ans.space e.src ih

end DCH.Unified.Merger.TwoPhaseEngine.Refine
