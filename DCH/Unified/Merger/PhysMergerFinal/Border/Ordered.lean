module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Ordinary
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Program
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


variable {h : Heap} {ds : List Signal}
theorem turns (enc : Start.Decode.Order τ os bs out) (clean : Clear bs) :
    (out.map Signal.turn).filterMap Signal.parked = (os.filterMap Op.parked).reverse ∧
    ∀ d ∈ out.map Signal.turn, ∃ z p, d = .turn (.pause z p) := by
  induction enc with
  | pause => exact ⟨rfl,by simp⟩
  | select _ _ il ir =>
    obtain ⟨l,h⟩ := il (fun e f m => clean e f (List.mem_append_left _ m))
    obtain ⟨r,k⟩ := ir (fun e f m => clean e f (List.mem_append_right _ m))
    refine ⟨by simp [Op.parked,l,r],?_⟩
    rw [List.map_append]
    exact fun d m => (List.mem_append.mp m).elim (k d) (h d)
  | invert => exact (clean _ _ (List.mem_append_right _ List.mem_cons_self)).elim

theorem parked_read (tape : Tape h .nil ds) (all : ∀ d ∈ ds, ∃ z p, d = .turn (.pause z p)) :
    start ds .nil = stackHead (ds.filterMap Signal.parked) .nil ∧
      StackRows h (ds.filterMap Signal.parked) := by
  induction ds with
  | nil => exact ⟨rfl,trivial⟩
  | cons d ds ih =>
    obtain ⟨z,p,rfl⟩ := all d List.mem_cons_self
    obtain ⟨eq,st⟩ := ih tape.2 (fun _ m => all _ (.tail _ m))
    have rd : h.lookup z.addr = some (siteRow z p (start ds .nil)) := tape.1
    rw [eq] at rd
    exact ⟨rfl,⟨p,rd⟩,st⟩

theorem parked_perm {os : List Op} (perm : ds.Perm ((os.map Signal.turn).filter keep)) :
    (ds.filterMap Signal.parked).Perm (os.filterMap Op.parked) := by
  refine (perm.filterMap _).trans ?_
  suffices eq : ((os.map Signal.turn).filter keep).filterMap Signal.parked =
      os.filterMap Op.parked from eq ▸ .refl _
  clear perm
  induction os with
  | nil => rfl
  | cons d os ih =>
    cases d
    · exact congrArg (List.cons _) ih
    · exact ih
    exact ih

theorem from_output {m : ℕ} (log : Start.Decode.Ordered τ W [.stationary j m] rs ds)
    (above : Above (discretize T H) j) (frame : CandidateFrame tab j.a.point j.d.point j.state.rows)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1) (tape : Tape h .nil ds) :
    start ds .nil = stackHead (ds.filterMap Signal.parked) .nil ∧
    StackRows h (ds.filterMap Signal.parked) ∧
    ∃ cells : HeldSites tab j.a j.d, aligned τ cells (ds.filterMap Signal.parked).reverse ∧
      SiteBand.Tiling (discretize T H) j.a.point.1 j.d.point.1 (cellBands cells) := by
  cases log with
  | scan run ord rest =>
    cases rest
    obtain ⟨clean,_⟩ := ordinary run above
    obtain ⟨eq,all⟩ := turns ord clean
    obtain ⟨a,b⟩ := parked_read tape all
    refine ⟨a,b,?_⟩
    rw [List.nil_append,eq,List.reverse_reverse]
    exact run.held model frame (ordered ord clean)

end DCH.Unified.Merger.PhysMergerFinal.Border
