module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeWire
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Register
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSuffix
import Mathlib.Tactic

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
namespace Before
open WireToBack
open BackChain (BackChainWidth Preparation prepWork loadWork)
open CrossingWire (WireStore Item wireCrossingsRoutine)
open GuardWindowBridge.Schedule (Event)
variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}

theorem WireInput.finishPending {action : Repair.Suite} {N A work : ℕ} {m : Finish.State N}
    (a : WireInput P d k A work job (bank m) action)
    (edit : PerturbedEdit I K side q L J G flip)
    (entry : m.size ≤ A*(volume I+L.length)+f.keys.card) :
    ∃ t u' k' h' tail n w, (Finish.finish N flip action).Runs m t (tail+n+4)
      (Finish.space A * (volume I+L.length)+f.keys.card) ∧
      t.reg (arg N 9) = .ptr root ∧ Pending P d job w u' k' n h' ∧
      Output flip d I J G q u' t.heap h' f (t.reg (arg N 0)) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      work+tail+k' ≤ k+Finish.time A (C_back+P.pricing.rate)*units I J L ∧
      ∀ v r : Fin 2 → Word, (Fuse.Machine.capture N).Runs ((m.extend v).extend r)
        ((m.extend v).extend (Fuse.Machine.save w)) 4 m.size := by
  obtain ⟨es,d₀,f₀,back,eq,_,_,_,_,_,run,after_,stage,rfl⟩ := a.parts
  rw [eq] at run
  have bound : (postTwoPhaseStore es d₀ f₀ back).size ≤ A*(volume I+L.length)+f.keys.card := by rw [←eq]; exact entry
  obtain ⟨b,k',h',tail,n,go,top,pending,ret,stable,paid⟩ :=
    wire_runs edit bound run after_ stage
  rw [←eq] at go
  obtain ⟨t,exec,heap,ptr,rootAt⟩ := finish_runs go
  refine ⟨_,_,_,_,_,_,_,exec,rootAt.trans top,pending,?_,stable,paid,?_⟩
  · rw [ptr,heap]; exact ret
  exact Fuse.Machine.capture_runs (win:=stage.w) (pl:=stage.p) (stored:=stage.pub.recorded)
    eq stage.pub.hand.after stage.preload

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
