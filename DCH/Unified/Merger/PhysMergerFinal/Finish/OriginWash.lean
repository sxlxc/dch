module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginTrace
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexUnique
import Mathlib.Tactic

/-! A surviving incident row loses exactly the selected owner references and the retired origin or hit references. -/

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


open DisjointCoreCreate.Incident (Read)

theorem high_clear (live : ViewGraph x root base old tab) (mv : v ∈ x.all)
    {j : Fin 10} (high : 4 ≤ j.val) :
    ¬ damageMask x mk.pivot flip tab ws (tab v).addr j := by
  intro hit
  obtain ⟨w,mw,⟨eq,_⟩|⟨_,lt⟩⟩ := reaches live.graph hit
  · exact index_off live mv (eq.symm ▸ List.mem_cons.mpr (.inr
      (List.mem_append_left _ (List.mem_append_left _ (node_key mw)))))
  omega

theorem cleansed
    (post : PostSlab root I J K G u b flip p xs h f (low s₀) owned beforeHeap x mk lo hi rows ls rg)
    (change : guardChange x mk lo hi flip xs beforeHeap ext root us)
    (live : ViewGraph x root base old tab) (ov : SpineOverlay x old h)
    (log : StageLog x root lo mk.pivot hi flip tab ws ext dst (ids rows))
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ x.all)
    (alive : flip = true ∨ v ≠ mk.pivot) (j : Fin 10) (i : ℕ) :
    Read dst (tab v).addr j (.ptr i) ↔
      incidentRow (tab v) j = .ptr i ∧ ¬ damageMask x mk.pivot flip tab ws (tab v).addr j ∧
      (4 ≤ j.val → ¬ Want x lo mk.pivot hi (ids rows) i) := by
  obtain ⟨w,y,regs,row,bl,wash,ret,cover⟩ := log.events
  obtain ⟨q,rd,fields⟩ := bl.read _ _ (post.record_after change live ov edit mv alive)
  have off := (writes_off live (i:=(tab v).addr) (j:=0) ⟨_,mv,.inr ⟨rfl,by decide⟩⟩).1
  have final := (ret.same _ off.1 off.2).trans (wash.read _ _ rd)
  have slot : j ∈ siteFields false ↔ 4 ≤ j.val := by fin_cases j <;> decide
  constructor
  · rintro ⟨q',lk,e⟩
    have no (ge : 4 ≤ j.val) (hit : Want x lo mk.pivot hi (ids rows) i) :=
      (post.index_result change live ov log edit mv alive).2.1 q' lk j ge i hit e
    have miss : ¬damageMask x mk.pivot flip tab ws (tab v).addr j := by
      intro a
      have nil := (post.index_result change live ov log edit mv alive).2.2 j a _ lk
      rw [nil] at e
      contradiction
    refine ⟨?_,miss,no⟩
    have eq : q j = incidentRow (tab v) j := (fields j).trans (ite_eq_right miss)
    rw [←eq]
    obtain rfl := Option.some.inj (lk.symm.trans final)
    split at e
    · simp only [cleaned,ArchivePath.clean] at e
      split_ifs at e <;> exact e
    exact e
  rintro ⟨ptr,miss,no⟩
  refine ⟨_,final,?_⟩
  have eq : q j = .ptr i := (fields j).trans ((ite_eq_right miss).trans ptr)
  split
  · by_cases ge : 4 ≤ j.val
    · have un : Word.ptr i ∉ sitePorts.map regs := mt (cover i).mp (no ge)
      simp [cleaned,ArchivePath.clean,eq,slot.mpr ge,un]
    simp [cleaned,eq,mt slot.mp ge]
  exact eq

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
