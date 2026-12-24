module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Actual
import Mathlib.Tactic

/-! Each submitted installation job is backed by a canonical crossing and an actual new mixed edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

open DCH.Unified.Merger.PhysMergerFinal.CrossingWire (ItemJobs JobSpec)
open Refinement
open Refresh (Parcel)
variable {cursor : CursorMem} {a : Enclosed w cursor} {target : RunMem} {elapsed : ℕ}
  {pool : Finset Point} {entries : Entries} {div : Heap}
  {ps : List CrossingWire.Item}


def Realized (τ : Params) (A : Inputs) (job : DisjointCoreBack.Job) :=
  Owner τ A job ∧ (job.l.eval τ,job.r.eval τ) ∈ (initialBridges A.left A.right).1

theorem realized_specs
    (specs : ∀ point ∈ ps, ∃ spec : JobSpec x point, ∀ᶠ τ in levels,
      CrossingWire.Geometry point.edges τ (painted τ J G) spec.left spec.right ∧
      (spec.left.eval τ,spec.right.eval τ) ∈
        (initialBridges (painted τ J G).left (painted τ J G).right).1 ∧
      ∀ i, OwnerRec.canonical τ (painted τ J G)
        ⟨i,spec.left,spec.right,point.edges.source,point.edges.target⟩) :
    ∃ jobs, ItemJobs x ps jobs ∧ ∀ᶠ τ in levels, ∀ job ∈ jobs, Realized τ (painted τ J G) job := by
  induction ps with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons point ps ih =>
    obtain ⟨spec,ok⟩ := specs _ List.mem_cons_self
    obtain ⟨jobs,tail,all⟩ := ih fun _ m => specs _ (.tail _ m)
    refine ⟨_,.cons spec tail,?_⟩
    filter_upwards [ok,all] with τ h every
    intro job m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨fun i => ⟨h.1.assigned spec _ i,h.2.2 i⟩,h.2.1⟩
    exact every job m

theorem published_actual (legal : J.Legal)
    (all : ∀ᶠ τ in levels, ∃ p : First a target elapsed τ,
      Output w τ (active (arena target)) v p.entries
        (Parcel.assemble p.pass.plans p.reports) events div)
    (valid : ∀ item ∈ events, ∃ base, Schedule.Valid base pool entries item)
    (located : ∀ᶠ τ in levels, ∀ item ∈ events, Bridge.Located w.data item τ)
    (pub : ∀ p ∈ ps, Published w div p.event p.edges)
    (order : ps.map CrossingWire.Item.event = Emit.collect events []) :
    ∃ jobs, ItemJobs w.data ps jobs ∧
      ∀ᶠ τ in levels, ∀ job ∈ jobs, Realized τ (painted τ J G) job := by
  apply realized_specs
  intro point m

  have seen : point.event ∈ Emit.collect events [] := by
    rw [←order];exact List.mem_map_of_mem m
  obtain ⟨spec,geo⟩ := published_spec all valid located (pub _ m) seen
  obtain ⟨item,mem,ys,eq⟩ := from_collect seen
  obtain ⟨_,search⟩ := valid _ mem
  have ready : ∀ᶠ τ in levels, Bridge.Located w.data point.event τ := by
    rw [eq]
    exact located.mono fun _ h => relink_located (h item mem) ys
  have correct : ∀ᶠ τ in levels, ∃ ans, Solved point.event ans τ := by
    rw [eq];exact solved (relink_valid search ys)
  obtain ⟨src,dst,left,right⟩ := (pub _ m).ends
  refine ⟨spec,?_⟩
  filter_upwards [all,geo,ready,correct,TieBookWrapper.padded legal G] with τ first ok pos sol pad
  obtain ⟨p,out⟩ := first
  obtain ⟨ans,hit⟩ := sol
  exact ⟨ok.1,actual hit spec w.post.lanes w.post.tagged src dst left right
    p.pass.ctx.chains pos ok.1 (ok.2 0) pad,ok.2⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
