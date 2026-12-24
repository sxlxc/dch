module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanInvertedLive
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

def primaryState (input : Triple) : State := ⟨input.reg ∘ primary,input.heap⟩

@[simp] theorem primaryState_pack (s : State) (a b : Bank) :
    primaryState (packScan s a b) = s := by
  have eq : (packScan s a b).reg ∘ primary = s.reg := funext (packScan.get s a b)
  rw [primaryState,eq]
  rfl

theorem PresentJobs.pause {z : SiteData} {stop : PayloadPause q}
    (active : PresentJobs x sd τ h s (j::js)) (pre : Layout base s (j::js) [] bottom)
    (park : Parked x sd τ (Phase.ready s w) t j w z stop) : PresentJobs x sd τ h t js := by
  intro job m
  have keep := (pre.pause_kept park).2
  have eq (k) (mk : k ∈ job.z.ids) := keep k (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,mk⟩)
  obtain ⟨res,cur⟩ := active _ (.tail _ m)
  refine ⟨res.move eq ?_,by
    simpa only [Straddles,field,eq _ (by simp [site_parts] : job.z.addr ∈ job.z.ids)] using cur⟩
  rw [park.1]
  simp (disch := first | apply Fusion.slots_ne;decide | decide) only [Function.update_of_ne,
    Fusion.reg_saved,Phase.ready,Store.put,and_self]

theorem ScanOutcome.presentOf (res : ScanOutcome x sd τ base h s j js [] w g n q W loc start
    events bottom extra out after_ cost more pending later) (src : Source x sd τ s j w g n)
    (layout : Layout base s (j::js) [] bottom) (data : Contact.Input x sd h τ S T H loc)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (inc : Seed.Contains h base) (active : PresentJobs x sd τ h s (j::js))
    (prep : PreparedJobs x sd τ (j::js)) : PresentJobs x sd τ h (primaryState out) more := by
  obtain ⟨ready,ends,model⟩ := prep _ List.mem_cons_self
  cases res with
  | @paused a z scratch extra stop park lay cert =>
    rw [show (Banks.store a.reg scratch a.heap).extend extra = packScan a scratch extra from rfl,
      primaryState_pack]
    exact active.pause layout park
  | @selected a i c z y scratch extra free fit lay effect fixed hi lo drop =>
    rw [show (Banks.store a.reg scratch a.heap).extend extra = packScan a scratch extra from rfl,
      primaryState_pack]
    exact effect.presentOf src layout data inc active ready free fit
  | @inverted t lft rgt i l r ex u p d mid v a b y z z' aux last e f free fork hit
      hp same west east cut first second wr wl pl pr keep log' hd inc fixed cur batch work drop =>
    rw [show held last lft rgt = packScan last lft.reg rgt.reg from rfl,primaryState_pack]
    have opp : Contact.Opposite S T T := ⟨data.gp,data.dis,upperVertices_subset _⟩
    obtain ⟨lo,hi,_⟩ := ends.split opp cuts model hit
    exact cut.presentOf fork layout hp inc wr wl pl pr fixed batch work.2 src data active
      free.real.2 lo hi (hit.left.2.trans hit.right.1)

theorem ScanOutcome.present (res : ScanOutcome x sd τ base h s j js [] w g n q W loc start
    events bottom extra out after_ cost more pending later) (src : Source x sd τ s j w g n)
    (layout : Layout base s (j::js) [] bottom) (data : ScanData x sd τ h S T H loc)
    (inc : Seed.Contains h base) (active : PresentJobs x sd τ h s (j::js))
    (prep : PreparedJobs x sd τ (j::js)) : PresentJobs x sd τ h (primaryState out) more := by
  exact res.presentOf src layout data.contact data.cuts inc active prep

theorem Visit.present {initial jobs closed prior fees}
    (seen : Visit x sd τ h loc limit W initial jobs closed prior input js done events fees)
    (data : ScanData x sd τ h S T H loc) (prep : PreparedJobs x sd τ jobs)
    (init : PresentJobs x sd τ h (primaryState initial) jobs) :
    PresentJobs x sd τ h (primaryState input) js := by
  induction seen with
  | start => exact init
  | next seen turn ih =>
    obtain ⟨j,tail,rfl,e,_,_,_,ans⟩ := turn.physical
    rw [e.packed,primaryState_pack] at ih
    exact ans.present e.src e.layout data e.inc ih (seen.prepared data prep)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
