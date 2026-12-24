module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanPending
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

def PreparedJobs (x : Data) (sd : Bool) (τ : Params) (js : List (Job S T H)) :=
  ∀ j ∈ js, Pending x sd τ j ∧ Flanks j ∧
    RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1

theorem ScanOutcome.preparedOf (res : ScanOutcome x sd τ base h s j js [] w g n q W loc start
    events bottom extra out after_ cost more pending later) (data : Contact.Input x sd h τ S T H loc)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (ready : PreparedJobs x sd τ (j::js)) : PreparedJobs x sd τ more := by
  obtain ⟨pre,ends,model⟩ := ready _ List.mem_cons_self
  have tail : PreparedJobs x sd τ js := fun _ m => ready _ (.tail _ m)
  cases res with
  | paused => exact tail
  | @selected a i c z y scratch extra free fit lay effect fixed hi lo drop =>
    obtain ⟨_,_,_,_,fork,west,east,_⟩ := effect
    obtain ⟨right,left⟩ := pre.children fork free fit west east hi lo
    intro job mj
    rcases List.mem_cons.mp mj with rfl|mj
    · exact ⟨right,⟨.inl c.rays.vertex,ends.2⟩,model.restrict fit.2.1.1.le le_rfl⟩
    rcases List.mem_cons.mp mj with rfl|mj
    · exact ⟨left,⟨ends.1,.inl c.rays.vertex⟩,model.restrict le_rfl fit.2.2.1.le⟩
    exact tail _ mj
  | @inverted t lft rgt i l r ex u p d mid v a b y z z' aux last e f free fork hit
      hp same west east cut first second wr wl pl pr keep log' hd inc fixed cur batch work drop =>
    have opp : Contact.Opposite S T T := ⟨data.gp,data.dis,upperVertices_subset _⟩
    obtain ⟨lo,hi,inv⟩ := ends.split opp cuts model hit
    obtain ⟨left,right⟩ := pre.trim fork free hit cut pl pr lo hi
    have width := hit.left.2.trans hit.right.1
    intro job mj
    rcases List.mem_cons.mp mj with rfl|mj
    · exact ⟨left,⟨ends.1,.inr ⟨_,width,inv⟩⟩,model.restrict le_rfl (width.le.trans hit.right.2)⟩
    rcases List.mem_cons.mp mj with rfl|mj
    · exact ⟨right,⟨.inr ⟨_,width,inv⟩,ends.2⟩,model.restrict (hit.left.1.trans width.le) le_rfl⟩
    exact tail _ mj

theorem ScanOutcome.prepared (res : ScanOutcome x sd τ base h s j js [] w g n q W loc start
    events bottom extra out after_ cost more pending later) (data : ScanData x sd τ h S T H loc)
    (ready : PreparedJobs x sd τ (j::js)) : PreparedJobs x sd τ more := by
  exact res.preparedOf data.contact data.cuts ready

theorem Visit.prepared {initial jobs closed prior fees}
    (seen : Visit x sd τ h loc limit W initial jobs closed prior input js done events fees)
    (data : ScanData x sd τ h S T H loc) (init : PreparedJobs x sd τ jobs) :
    PreparedJobs x sd τ js := by
  induction seen with
  | start => exact init
  | next _ turn ih =>
    obtain ⟨j,tail,rfl,e,_,_,_,ans⟩ := turn.physical
    exact ans.prepared data ih

end DCH.Unified.Merger.TwoPhaseEngine.Refine
