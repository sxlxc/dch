module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexUnique
import Mathlib.Tactic

/-! The archive wash filters reverse links exactly. Surviving contacts to the same site are counted with their full multiplicities. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
namespace Indexing

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}

theorem washed_row
    (post : PostSlab root I J K G u b flip p xs h f (low s₀) owned beforeHeap x mk lo hi rows ls rg)
    (change : guardChange x mk lo hi flip xs beforeHeap ext root us)
    (live : ViewGraph x root base old tab) (ov : SpineOverlay x old h)
    (log : StageLog x root lo mk.pivot hi flip tab ws ext dst (ids rows))
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ x.lane d)
    (alive : flip = true ∨ v ≠ mk.pivot) :
    ∃ q : IncidentRec, q.addr = (tab v).addr ∧ dst.lookup q.addr = some (incidentRow q) ∧
      q.hitSites.read.Perm (hitList (outerSites x lo mk.pivot hi (ids rows) (!d)) (x.segment d v)) ∧
      ∀ high i, Origins.get q high = some i ↔ Origins.get (tab v) high = some i ∧
        ¬ Want x lo mk.pivot hi (ids rows) i := by
  have mem := inAll mv
  obtain ⟨_,y,regs,_,bl,wash,ret,cover⟩ := log.events
  obtain ⟨q,rd,fields⟩ := bl.read _ _ (post.record_after change live ov edit mem alive)
  have off := (writes_off live (i:=(tab v).addr) (j:=0) ⟨_,mem,.inr ⟨rfl,by decide⟩⟩).1
  have final := (ret.same _ off.1 off.2).trans (wash.read _ _ rd)
  let mask := damageMask x mk.pivot flip tab ws
  have eq : q = incidentRow (redact mask (tab v)) :=
    funext fun j => (fields j).trans (redact_row mask _ j).symm
  have clear (j : Fin 10) (hj : 4 ≤ j.val) : ¬mask (tab v).addr j := by
    intro h
    obtain ⟨z,mz,⟨key,_⟩|⟨_,bad⟩⟩ := reaches live.graph h
    · exact index_off live mem (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (key.symm ▸ node_key mz))))
    omega
  have eq4 (j : Fin 10) (hj : 4 ≤ j.val) : q j = incidentRow (tab v) j :=
    (fields j).trans (ite_eq_right (clear j hj))
  let m : Store R_win 10 := (⟨regs,y⟩ : ArchivePath.State).extend (fun _ : Fin spare => .nil)
  have same : (windowBank m).reg = regs := by unfold m windowBank;rw [Store.base_extend]
  have seen (i : ℕ) : DisjointCoreWindow.selected m i ↔ Want x lo mk.pivot hi (ids rows) i := by
    rw [←port_selection,same,cover]
  have clean : dst.lookup (tab v).addr = some (cleaned (sitePorts.map regs) (siteFields false) q) := by
    rw [final]
    split
    · rfl
    next no =>
      apply congrArg some
      funext j
      rw [cleaned]
      split
      next slot =>
        have hj : 4 ≤ j.val := by fin_cases j <;> first | decide | simp [siteFields] at slot
        rw [eq4 j hj,ArchivePath.clean]
        split
        next hit =>
          cases e : incidentRow (tab v) j with
          | nil => rfl
          | ptr i => exact (no (coverage live mem alive hj e (e ▸ hit))).elim
          | scalar x =>
            exfalso
            have possible (k : Fin 10) : incidentRow (tab v) k ≠ .scalar x := by
              have nop (o : Option ℕ) : optPtr o ≠ .scalar x := by cases o <;> intro h <;> contradiction
              fin_cases k <;> apply nop
            exact possible j e
        rfl
      rfl
  rw [eq,←same,cleaned_incident] at clean
  have tags : (redact mask (tab v)).hitSites = (tab v).hitSites := by
    funext j
    exact ite_eq_right (clear (Fin.natAdd 6 j) (by simp;omega))
  refine ⟨scrubIncident m (redact mask (tab v)),rfl,clean,?_,?_⟩
  · have outer : outerSites x lo mk.pivot hi (ids rows) (!d) = exterior m (x.archive (!d)) := by
      unfold outerSites DisjointCoreWindow.exterior
      apply List.filter_congr
      intro z _;simp [seen]
    rw [outer,scrubIncident,tags]
    exact omitHits_exact m (live.hits.segment _ _ mv)
  intro high i
  have one : Origins.get (scrubIncident m (redact mask (tab v))) high =
      omitSite m (Origins.get (tab v) high) := by
    cases high <;> simp [Origins.get,scrubIncident,redact,clear 4 (by decide),clear 5 (by decide)]
  rw [one,omitted_iff,seen]

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
