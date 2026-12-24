module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenMerge
import Mathlib.Tactic

/-! Merge a completed replacement at either boundary with the core sweep's two chains. -/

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



namespace WingChain
open Block Retiring
variable {r₀ : Block.Frame (3+N)} (q : Routed r₀ y events div initial final s a elapsed work)
local notation "staRows" => q.pass.result.sta
local notation "editRows" => q.pass.result.edit
local notation "together" => q.pass.result.fresh.map Prod.snd

open EnclosedSpan EnclosedSpan.SweepEdges
variable {g g' : Heap} {zs ys old : List SiteData} {z : SiteData}


variable {M : ℕ} {v : Fin M → Word}
  {left mid_ right : Ports M} {nil_ : Fin M} {low high A B : List SiteData}

def core (packet : Fin WindowSize → Fin M) : Ports M :=
  ⟨packet (scanIx 3),packet (scanIx 6),packet (scanIx 4),packet (scanIx 7)⟩

theorem core_reads {packet : Fin WindowSize → Fin M} (eq : v ∘ packet = q.packet) :
    (core packet).Reads v editRows together := by
  have a (i : Fin 16) : v (packet (scanIx i)) = Ends.markers (feeds q.pass) i :=
    (congrFun eq _).trans (q.stamp i)
  constructor
  · exact (a 3).trans (by change front ((editRows).map SiteData.addr) = _;simp [beginAt,front])
  · exact (a 6).trans (by change optPtr ((editRows).map SiteData.addr).getLast? = _;simp [endAt])
  · exact (a 4).trans (by change front ((together).map SiteData.addr) = _;simp [beginAt,front])
  exact (a 7).trans (by change optPtr ((together).map SiteData.addr).getLast? = _;simp [endAt])

def program (nil_ : Fin M) (left mid_ right : Ports M) : Routine ((M+16)+16) 10 :=
  .seq (Fin.castAdd 16 (Fin.castAdd 16 nil_))
    ((Ports.connect nil_ mid_ right).bank 16)
    (Ports.connect (Fin.castAdd 16 nil_) (left.map (Fin.castAdd 16)) (Ports.linked M))

local notation "coreIds" => List.flatMap SiteData.ids (staRows ++ editRows)

theorem run (pr : Preconditions job τ) (search : Bridge.Searches job events div)
    (input : Input job (low ++ high))
    (l : BlockRows q.output.heap g (claim low) [] A A)
    (r : BlockRows g g' (claim high) [] B B)
    (zero : v nil_ = .nil)
    (pl : left.Reads v A A) (pm : mid_.Reads v editRows together)
    (pright : right.Reads v B B) (x y : Fin 16 → Word) :
    ∃ t, (program nil_ left mid_ right).Runs ((Banks.store v x g').extend y) t 87 g'.keys.card ∧
      t.reg ∘ Fin.castAdd 16 ∘ Fin.castAdd 16 = v ∧
      Swap q.output.heap t.heap (rests (low ++ high) ++ coreIds)
        ((staRows ++ (A ++ editRows ++ B)).flatMap SiteData.ids) ∧
      Book t.heap staRows (A ++ editRows ++ B) (A ++ together ++ B) ∧
      (Ports.linked (M+16)).Reads t.reg (A ++ editRows ++ B) (A ++ together ++ B) := by
  obtain ⟨book,nd,keys⟩ := output_book q pr.edit search
  have sep := input.off pr
  have lo (i) (m : i ∈ claim low) := in_ext pr.actual pr.edit input.split.1.member i m
  have hi (i) (m : i ∈ claim high) := in_ext pr.actual pr.edit input.split.2.member i m
  have apart : List.Disjoint (claim low) coreIds := fun _ a b => (keys _ b).2 (lo _ a)
  have stable (i) (m : i ∈ coreIds) : g.lookup i = q.output.heap.lookup i :=
    l.swap.keep i (fun a => apart a m) (keys i m).1
  have move (i) (m : i ∈ coreIds) : i ∈ g := by
    rw [Finmap.mem_iff,stable i m]
    exact Finmap.mem_iff.mp (keys i m).1
  have middle : BlockRows g g coreIds staRows editRows together :=
    ⟨Swap.none _ _ move nd,book.move stable⟩
  have original := in_output q pr.actual pr.edit input.split.2.member
  have live (i) (m : i ∈ claim high) : i ∈ g := by
    rw [Finmap.mem_iff,l.swap.keep i (fun a => sep a m) (original _ m)]
    exact Finmap.mem_iff.mp (original _ m)
  obtain ⟨s,call,keep,ptr,rightRows⟩ := middle.merge r
    (fun i a b => (keys _ a).2 (hi _ b)) live pm pright (.inr rfl) zero x
  have dis : List.Disjoint (claim low) (coreIds ++ claim high) :=
    fun _ a b => (List.mem_append.mp b).elim (apart a) (sep a)
  have orig (i) (m : i ∈ coreIds ++ claim high) : i ∈ q.output.heap :=
    (List.mem_append.mp m).elim (fun n => (keys _ n).1) (original i)
  have z : s.reg (Fin.castAdd 16 nil_) = .nil := (congrFun keep _).trans zero
  obtain ⟨t,go,same,ports,done⟩ := l.merge rightRows dis orig (pl.pull keep) ptr (.inl rfl) z y
  have both := Routine.seq_runs (Fin.castAdd 16 (Fin.castAdd 16 nil_)) (Routine.bank_runs _ y call) go
  have perm : (claim low ++ (coreIds ++ claim high)).Perm (rests (low ++ high) ++ coreIds) := by
    rw [←claim_eq input.plain,show claim (low ++ high) = claim low ++ claim high by
      simp only [claim,List.flatMap_append],List.append_assoc]
    exact List.perm_append_comm.append_left _
  refine ⟨t,both.mono le_rfl (max_le le_rfl call.output_size),?_,?_,?_,?_⟩
  · funext i
    exact (congrFun same _).trans (congrFun keep i)
  · simpa only [List.append_nil,List.nil_append,List.append_assoc] using
      (done.swap_old perm).swap
  · simpa only [List.append_nil,List.nil_append,List.append_assoc] using done.book
  simpa only [List.append_assoc] using ports

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
