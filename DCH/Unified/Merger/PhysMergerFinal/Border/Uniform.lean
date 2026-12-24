module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Request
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


theorem uniform (ok : Support job.data job.ext h) (legal : J.Legal)
    (mu : u ∈ job.data.lane (!side)) (mw : w ∈ job.data.lane (!side))
    (start : ¬scalarTag h u.addr) (finish : ¬scalarTag h w.addr)
    (inc : Seed.Contains h base)
    (room : v.size+1 ≤ limit)
    (search : Bool → Update.Query)
    (a b : Contact.Bank) (z : Forward.Aux) (r : Forward.Scratch)
    (haveJobs : ∀ᶠ τ in levels,
      demand base job.data side (edited job τ) ≤ limit ∧
        ∃ tab : CandidateTable (edited job τ),
          ∃ jobs : ℕ → Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!side)),
            ∃ k, Request job.data side h base τ v u w tab k jobs) :
    ∃ o n, (execute side).Runs (Forward.load v a b z r) o n limit ∧
      ∀ᶠ τ in levels, ∀ (tab : CandidateTable (edited job τ))
          (jobs : ℕ → Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!side)))
          (k : ℕ), Request job.data side h base τ v u w tab k jobs →
        ∃ i ys, Solved job.data side τ (jobs i) k o ys n tab base := by
  obtain ⟨lo,hi,route⟩ := find_route (sd:=side) (physical ok _) mu mw start finish radius
  have inj : Forward.Unique (job.data.lane (!side)) :=
    fun m n same => List.inj_on_of_nodup_map (job.post.lanes _).unique m n same
  have all : ∀ᶠ τ in levels, ∀ (tab : CandidateTable (edited job τ))
          (jobs : ℕ → Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!side)))
          (k : ℕ), Request job.data side h base τ v u w tab k jobs →
        ∃ o n, (execute side).Runs (Forward.load v a b z r) o n limit ∧
          ∃ i ys, Solved job.data side τ (jobs i) k o ys n tab base := by
    filter_upwards [access ok legal,route.cover,haveJobs] with τ info cover cap
    obtain ⟨model,loc,path,data⟩ := info
    intro tab jobs k ask
    obtain ⟨⟨l,d,vs,handle,phi,g,p,q,s,rfl⟩,cells,⟨u',w',c,e,low,high,span⟩,
      west,east,frame⟩ := ask
    obtain ⟨reach,width⟩ := cover (target side 0 l d vs handle phi g p q s) model
      data.clipped.1 inj low high span west east
    obtain ⟨o,i,ys,n,run,out,pay⟩ := execute_runs (W:=sharpWindows _ _)
      data path inj inc cells route reach room cap.1 search frame a b z r
    exact ⟨o,_,run,i,ys,solved out pay (cells i) span width⟩
  obtain ⟨τ,produce,_,tab,jobs,k,ask⟩ := (all.and haveJobs).exists
  obtain ⟨o,n,run,_⟩ := produce tab jobs k ask
  obtain ⟨o',n',go,best⟩ := routine_min (execute side) (Forward.load v a b z r) ⟨o,n,run⟩
  refine ⟨o',n',go,?_⟩
  filter_upwards [all] with σ produce
  intro tab jobs k ask
  obtain ⟨y,m,step,i,ys,got⟩ := produce tab jobs k ask
  obtain ⟨same,bound⟩ := best step
  rw [same]
  exact ⟨i,ys,got.slower bound⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
