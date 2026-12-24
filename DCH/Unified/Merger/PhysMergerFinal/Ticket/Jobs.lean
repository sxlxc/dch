module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Geometry
import Mathlib.Tactic

/-! Lift canonical per-item searches to the full sequence of bridge installation jobs and their crossing headers. -/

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

def Owner (τ : Params) (A : Inputs) (job : DisjointCoreBack.Job) :=
  ∀ i, atCrossing τ A job.site.polarity (job.site.assign (job.owner i)) (job.owner i) ∧
    (job.owner i).canonical τ A

theorem of_specs
    (specs : ∀ point ∈ ps, ∃ spec : JobSpec x point, ∀ᶠ τ in levels,
      CrossingWire.Geometry point.edges τ (painted τ J G) spec.left spec.right ∧
      ∀ i, OwnerRec.canonical τ (painted τ J G)
        ⟨i,spec.left,spec.right,point.edges.source,point.edges.target⟩) :
    ∃ jobs, ItemJobs x ps jobs ∧ ∀ᶠ τ in levels, ∀ job ∈ jobs, Owner τ (painted τ J G) job := by
  induction ps with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons point ps ih =>
    obtain ⟨spec,ok⟩ := specs _ List.mem_cons_self
    obtain ⟨jobs,tail,all⟩ := ih fun _ m => specs _ (.tail _ m)
    refine ⟨_,.cons spec tail,?_⟩
    filter_upwards [ok,all] with τ h every
    intro job m
    rcases List.mem_cons.mp m with rfl|m
    · exact fun i => ⟨h.1.assigned spec _ i,h.2 i⟩
    exact every job m

theorem published_jobs
    (all : ∀ᶠ τ in levels, ∃ p : First a target elapsed τ,
      Output w τ (active (arena target)) v p.entries
        (Parcel.assemble p.pass.plans p.reports) events div)
    (valid : ∀ item ∈ events, ∃ base, Schedule.Valid base pool entries item)
    (located : ∀ᶠ τ in levels, ∀ item ∈ events, Bridge.Located w.data item τ)
    (pub : ∀ p ∈ ps, Published w div p.event p.edges)
    (order : ps.map CrossingWire.Item.event = Emit.collect events []) :
    ∃ jobs, ItemJobs w.data ps jobs ∧
      ∀ᶠ τ in levels, ∀ job ∈ jobs, Owner τ (painted τ J G) job := by
  apply of_specs
  intro point m
  exact published_spec all valid located (pub _ m) (by rw [←order];exact List.mem_map_of_mem m)


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
