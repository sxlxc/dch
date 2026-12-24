module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLayout
public import DCH.Unified.Merger.SpineFront.PackCut
public import DCH.Unified.Merger.SpineFront.PassageIsolated
import Mathlib.Tactic

/-! Fresh incident rows remain distinct and empty after the front lane edits and the archive wash. -/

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

def Ptr (h : Heap) (v : Loc) (i : ℕ) :=
  ∃ row, h.lookup v.addr = some row ∧ row 6 = .ptr i

theorem Ptr.eq {i j : ℕ} (a : Ptr h v i) (b : Ptr h v j) : i = j := by
  obtain ⟨_,lk,eq⟩ := a
  obtain ⟨_,rd,ptr⟩ := b
  cases Option.some.inj (lk.symm.trans rd)
  exact Word.ptr.inj (eq.symm.trans ptr)

structure Chart (x : Data) (tab : IncidentTable) (dst : Heap) (us : List Loc) : Prop where
  unique : ∀ v ∈ us, ∀ z ∈ us, ∀ i, Ptr dst v i → Ptr dst z i → v.addr = z.addr
  fresh : ∀ v ∈ us, ∀ i, Ptr dst v i →
    dst.lookup i = some (incidentRow (.blank i)) ∧ ∀ z ∈ x.all, i ≠ (tab z).addr

theorem fresh_chart
    (post : PostSlab root I J K G u b false p xs h f (low s₀) owned beforeHeap x mk lo hi rows ls rg)
    (change : guardChange x mk lo hi false xs beforeHeap ext root us)
    (live : ViewGraph x root base old tab) (ov : SpineOverlay x old h)
    (log : StageLog x root lo mk.pivot hi false tab ws ext dst (ids rows))
    (edit : PerturbedEdit I K b p xs J G false) (sep : owned.Disjoint ext) :
    Chart x tab dst us := by
  rw [guardChange,ite_eq_right (by decide),(post.plan edit).side] at change
  obtain ⟨patch,g',idx,e,_,step,dis,cells,eq,oldOff,ready,ends⟩ := change
  have carry {i} (mi : i ∈ patch) : dst.lookup i = ext.lookup i := by
    have fresh : i ∈ ext := by
      rw [eq,←Finmap.mem_keys,Passage.complete_keys,spliced,linked_keys,Finmap.mem_keys]
      exact Finmap.mem_union.mpr (.inl mi)
    have miss (n : i = root ∨ i ∈ x.both.flatMap SiteData.ids) : False := by
      have mem : i ∈ base := by
        rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
        exact List.mem_cons.mpr (n.imp_right (List.mem_append_right _))
      have all : i ∈ owned ∪ beforeHeap := by
        rw [←Finmap.mem_keys,post.domain,ov.keys,Finmap.mem_keys]
        exact live.placed.old mem
      exact (Finmap.mem_union.mp all).elim (fun m => sep _ m fresh) (oldOff _ mi)
    apply log.read live.graph ⟨fun n => miss (.inl n),fun n => miss (.inr n)⟩
    rintro _ ⟨w,mw,⟨rfl,_⟩|⟨rfl,_⟩⟩
    · exact dis _ mi (post.lane_live live ov step (node_key mw))
    exact dis _ mi (post.incident_live live ov step mw)
  have stable : StableFields (patch ∪ stripped mk idx g') ext := by
    rw [eq,spliced];exact stable_link.trans (repair_stable _ _ _ _ _)
  have pull (v : Loc) (m : v ∈ us) {i} (p : Ptr dst v i) : Ptr patch v i := by
    obtain ⟨_,lk,_⟩ := ready.pointers.rows _ m
    obtain ⟨_,rd,six,_⟩ := stable _ _ (TieBookWrapper.leftRead lk)
    obtain ⟨_,read,ptr⟩ := p
    cases Option.some.inj (read.symm.trans ((carry (Finmap.mem_of_lookup_eq_some lk)).trans rd))
    exact ⟨_,lk,six.symm.trans ptr⟩
  constructor
  · intro v mv z mz i pv pz
    obtain ⟨_,lk,ptr⟩ := pull v mv pv
    obtain ⟨_,rd,ptr'⟩ := pull z mz pz
    exact ready.chart.unique mv mz lk rd (ptr.trans ptr'.symm)
  intro v mv i pv
  obtain ⟨_,_,each⟩ := ready.chart
  obtain ⟨_,idx',_,_,via,blank⟩ := each v mv
  have same := (pull v mv pv).eq (j:=idx'.addr) via
  subst i
  have mem := Finmap.mem_of_lookup_eq_some blank
  have join := post.join step cells dis ready ends
  have off {w} (mw : w ∈ [lo,mk.pivot,hi]) : guardTarget mk.pivot w ≠ some idx'.addr :=
    fun hit => dis _ mem (post.guard_target_live step mw hit)
  obtain ⟨_,rec_,⟨⟨_,lk,ptr,_⟩,_⟩,apart⟩ := ready.assets v mv
  have recAddr : idx'.addr = rec_.addr := Ptr.eq (h:=patch) (v:=v) via ⟨_,lk,ptr⟩
  rw [←recAddr] at apart
  refine ⟨?_,fun z m neq => dis _ mem (neq.symm ▸ post.incident_live live ov step m)⟩
  rw [carry mem,eq,Passage.complete,Passage.patch_ne (post.pivot_new oldOff mem),repaired,retarget,updField_lookup_ne _ _ (off (w:=lo) (by simp)),
    updField_lookup_ne _ _ (off (w:=hi) (by simp)),spliced,
    (caps ends).away (join.new_away mem join.left) (join.new_away mem join.right) apart]
  exact TieBookWrapper.leftRead blank

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
