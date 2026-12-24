module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitCollect
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitFilter
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSurvey
import Mathlib.Tactic

/-! Surviving edge identities prove the validity of a recorded journal after publication. -/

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

variable {first : First a target elapsed τ}




namespace Indexing.Old
open Retiring EnclosedSpan EnclosedSpan.SweepEdges
open EnclosedSpan.SweepEdges.MachineArc
open SpineFront
variable {r₀ : Block.Frame (3+N)} (q : Block.Routed r₀ y events div initial final s a elapsed work)
  {zl x w zr z : SiteData} {tab : IncidentTable} {d : Bool} {l ln rn : Line}


variable {dst : Data} {σ : Loc → Loc} {left right : Bool} {book : Journal}
  {left_ right_ : Word} {gone : List SiteData}

theorem assign (sub : gone ⊆ job.data.archive b)
    (pr : Projection job left_ right_ dst σ)
    (cuts : ∀ c ∈ surviving job (!b), ∃ k ∈ dst.cuts (!b), c.addr = k.addr)
    (built : Built job) (edit : PerturbedEdit I K b p xs J G flip) (loc : Located job tab) :
    Assigned (layout dst (mapped job σ tab)) dst (fun v => (tab v).addr) gone := by
  intro z m d kind l line hit_
  rcases destination (sub m) kind line hit_ with ⟨v,mv,read,no⟩|⟨c,mc,route⟩
  · have all := in_all mv
    have slot : Sum.inl (σ v) ∈ HitBalance.slots dst (!b) := by
      simpa [HitBalance.slots,pr.lane] using List.mem_map_of_mem (f:=σ) mv
    refine ⟨_,_,slot,?_⟩
    simp only [read,no,Option.getD_none,Option.getD_some,address,names,layout,
      pr.mapped_eq tab all,pr.addr _ all]
    simp only [decide_eq_false (pr.clear built edit loc all),Option.isSome_none, and_self]
  obtain ⟨k,mk,key⟩ := cuts c mc
  have slot : Sum.inr k ∈ HitBalance.slots dst (!b) := by simpa [HitBalance.slots] using mk
  refine ⟨_,_,slot,?_⟩
  have member := List.mem_map_of_mem (f:=Cut.addr) (Cut.both mk)
  simp only [route,key,address,layout,Option.getD_some,Option.isSome_some,
    decide_eq_true member,and_self]

theorem coverage (sub : dropped zl x w zr left right ⊆ job.data.archive b)
    (plain : ∀ z ∈ dropped zl x w zr left right, z.owner = none)
    (known : ∀ tab, Located job tab → book = log (fun v => (tab v).addr) zl x w zr left right)
    (pr : Projection job left_ right_ dst σ)
    (cuts : ∀ c ∈ surviving job (!b), ∃ k ∈ dst.cuts (!b), c.addr = k.addr)
    (built : Built job) (edit : PerturbedEdit I K b p xs J G flip) (loc : Located job tab)
    (unique : dst.bodyIds.Nodup) :
    Coverage book (layout dst (mapped job σ tab)) dst job.data.archive
      (fun d => (job.data.archive d).filter fun z =>
        decide (z.addr ∉ (dropped zl x w zr left right).map SiteData.addr)) := by
  have named := (WingChain.headers _).nodup (List.nodup_append.mp (retained_keys built edit)).2.1
  rw [known tab loc]
  refine (assign sub pr cuts built edit loc).coverage ?_ unique named
    (fun _ _ m => DisjointCoreCreate.Log.both m)
    (fun _ m => DisjointCoreCreate.Log.both (sub m))
  intro z m d
  have alive := origin_live (sub m) (plain _ m) d
  refine ⟨_,pr.all.symm ▸ List.mem_map_of_mem (f:=σ) alive,(pr.addr _ alive).symm,?_⟩
  simp only [layout,pr.mapped_eq tab alive]

theorem certified {bg : Basis job} {us : List SiteData}
    (sub : dropped zl x w zr left right ⊆ job.data.archive b)
    (plain : ∀ z ∈ dropped zl x w zr left right, z.owner = none)
    (known : ∀ tab, Located job tab → book = log (fun v => (tab v).addr) zl x w zr left right)
    (order : us.Perm (dropped zl x w zr left right))
    (stock : ∀ d, bg.stock d = (job.data.archive d).filter fun z =>
      decide (z.addr ∉ us.map SiteData.addr))
    (built : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    Certified job left_ right_ bg book := by
  intro dst σ pr nd cuts tab loc
  have same : bg.stock = fun d => (job.data.archive d).filter fun z =>
      decide (z.addr ∉ (dropped zl x w zr left right).map SiteData.addr) := by
    funext d
    rw [stock]
    simp only [(order.map SiteData.addr).mem_iff]
  rw [same]
  exact coverage sub plain known pr (cuts (!b)) built edit loc nd

end Indexing.Old
end DCH.Unified.Merger.PhysMergerFinal.Finish
