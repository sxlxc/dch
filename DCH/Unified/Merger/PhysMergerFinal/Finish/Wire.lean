module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Route
import Mathlib.Tactic

/-! Sequence the wire and body passes on the same bank. No unused
allowance for an arbitrary alternative witness is assumed. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open WireToBack
open BackChain (BackChainWidth Preparation prepWork loadWork)
open CrossingWire (WireStore Item wireCrossingsRoutine)
open GuardWindowBridge.Schedule (Event)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def time (A B : ℕ) := A + B + (overhead + Repair.totalOverhead + 7)

private theorem bill {work front phase k k' cost extra back n A B : ℕ}
    (pos : 1 ≤ n) (first : work ≤ front + phase + A*n)
    (later : front + phase + extra + back + k' ≤ k + B*n)
    (other : cost ≤ extra + (overhead + Repair.totalOverhead) + 7*n) : work + (cost + back) + k' ≤ k + time A B * n := by
  have := Nat.le_mul_of_pos_right (overhead + Repair.totalOverhead) pos
  rw [time,Nat.add_mul,Nat.add_mul (overhead + Repair.totalOverhead),Nat.add_mul]
  omega

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}

variable {es : List Event} {d₀ f₀ : Heap} {back : Fin BackChainWidth → Word}
  {t : WireStore} {ps : List Item} {A work : ℕ}

theorem wire_runs (past : TipHistory job.x I K)
    (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset))
    (entry : (postTwoPhaseStore es d₀ f₀ back).size ≤ A*(volume I+L.length)+f.keys.card)
    {d' c : Heap}
    (wire : wireCrossingsRoutine.Runs
      (CrossingWire.wireArgs (GuardWindowBridge.Schedule.headE es)
        (d₀ ∪ (CrossingWire.eventHeap es ∪ f₀)))
      t (88*es.length+1) ((postTwoPhaseStore es d₀ f₀ back).size + 5*es.length))
    (out : CrossingWire.Output t es d₀ f₀ d' c ps)
    (a : Staged P d k A work job es t ps back) :
    ∃ b k' h' tail, (Repair.wire flip a.pub.setup.code).Runs (postTwoPhaseStore es d₀ f₀ back)
      b tail (space A * (volume I+L.length)+f.keys.card) ∧
      b.reg ⟨9,by have := WireToBack.room;omega⟩ = .ptr root ∧
      Codec.Pending P d root J G a.u' k' h' a.pub.y a.pub.setup.masks ∧
      Output flip d I J G q a.u' b.heap h' f (b.reg ⟨0,by have := WireToBack.room;omega⟩) ∧
      (∀ z ∈ I.visible, z ≠ q → a.u' z = u z) ∧
      work+tail+k' ≤ k+time A (C_back+P.pricing.rate)*units I J L := by
  have first := Banks.right_runs (a:=back) wire
  have route := routeWireToBack_runs t back _ a.preload
    (routedBackInput (w:=a.w) a.l a.r (saved job) a.west a.east a.regs a.dst out
      a.boxes a.wl a.er)
  obtain ⟨b,k',h',workBack,run,top,rep,ret,stable,paid⟩ := a.run past edit dir
  have last := (Repair.back flip a.pub.setup.code).bank_runs t.reg run
  have main := Routine.seq_runs (wirePort 8) first (Routine.seq_runs (wirePort 8) route last)
  have staged := staged_size (s:=t) a.l a.r a.left a.right a.links
  have count := schedule_bound edit a.pub.events
  rw [a.events] at count
  have sz := wire.output_size
  have cap := peak_bound edit staged a.events count (a.pub.slabs edit) entry sz
  have cost := wirePrepLoad_linear a.l a.r es a.left a.right
  have combined := bill (cost:=wireCost es + routeCost + prepWork a.l a.r + loadWork + Repair.totalOverhead + 7*(delivered I J q).length)
    (by unfold units;omega) a.entry paid (by
      rw [prep,a.events,overhead]
      have delivered := TieBookWrapper.delivered_size I J q
      unfold units
      unfold wirePrepLoadBound at cost
      omega)
  refine ⟨Banks.store b.reg t.reg b.heap,k',h',_,?_,?_,rep,?_,stable,combined⟩
  · exact main.mono (by unfold routeCost wireCost; omega) (le_trans (by
      change max ((postTwoPhaseStore es d₀ f₀ back).size + 5*es.length)
        (max t.size (max (t.size + a.p.left.w.size + a.p.right.w.size)
          (a.p.size + (delivered I J q).length))) ≤ _
      omega) cap)
  · exact (Banks.left_reg b.reg t.reg b.heap (⟨9, by have := BackChain.room; omega⟩)).trans top
  · have word : (Banks.store b.reg t.reg b.heap).reg ⟨0, by have := WireToBack.room; omega⟩ =
        b.reg ⟨0, by have := BackChain.room; omega⟩ :=
      Banks.left_reg b.reg t.reg b.heap ⟨0, by have := BackChain.room; omega⟩
    rw [word]
    simpa only [Banks.store, Store.extend] using ret

/-- To start this suffix, the producer only has to know how to continue
from an actual output of the crossing wire pass. -/
structure WireInput (P : Invariant) (d : Directory) (k A work : ℕ)
    {root : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {side flip : Bool} {q : Point} {L : List Point}
    {h f : Heap} {s out : Start.Memory}
    (job : Start.Work root I J K G u side flip q L h f s out)
    (bank : Store WireToBackWidth 10) (action : Repair.Suite) : Prop where
  parts : ∃ es d₀ f₀ back, bank = postTwoPhaseStore es d₀ f₀ back ∧ CrossingWire.Input es d₀ f₀ ∧
    ∃ t d' c ps, wireCrossingsRoutine.Runs
      (CrossingWire.wireArgs (GuardWindowBridge.Schedule.headE es)
        (d₀ ∪ (CrossingWire.eventHeap es ∪ f₀)))
      t (88*es.length+1) (bank.size+5*es.length) ∧
      CrossingWire.Output t es d₀ f₀ d' c ps ∧ ∃ stage : Staged P d k A work job es t ps back, stage.pub.setup.code = action

theorem WireInput.runsPending {action : Repair.Suite} {bank : Store WireToBackWidth 10}
    (a : WireInput P d k A work job bank action)
    (past : TipHistory job.x I K)
    (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset))
    (entry : bank.size ≤ A*(volume I+L.length)+f.keys.card) :
    ∃ t u' k' h' tail, (Repair.wire flip action).Runs bank t tail
      (space A * (volume I+L.length)+f.keys.card) ∧
      t.reg ⟨9,by have := WireToBack.room;omega⟩ = .ptr root ∧
      (∃ x masks, Codec.Pending P d root J G u' k' h' x masks ∧ MaskData job x masks) ∧
      Output flip d I J G q u' t.heap h' f (t.reg ⟨0,by have := WireToBack.room;omega⟩) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      work+tail+k' ≤ k+time A (C_back+P.pricing.rate)*units I J L := by
  obtain ⟨es,_,_,back,rfl,_,_,_,_,_,run,after_,stage,rfl⟩ := a.parts
  obtain ⟨b,k',h',n,go,top,pending,post⟩ := wire_runs past edit dir entry run after_ stage
  exact ⟨b,stage.u',k',h',n,go,top,⟨_,_,pending,stage.pub.pack⟩,post⟩

theorem WireInput.runs {action : Repair.Suite} {bank : Store WireToBackWidth 10}
    (a : WireInput P d k A work job bank action)
    {prior : ℕ} (ready : StrongReady P d root I K u prior h)
    (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset))
    (entry : bank.size ≤ A*(volume I+L.length)+f.keys.card) :
    ∃ t u' k' h' tail, (Repair.wire flip action).Runs bank t tail
      (space A * (volume I+L.length)+f.keys.card) ∧
      t.reg ⟨9,by have := WireToBack.room;omega⟩ = .ptr root ∧
      Funded P d root J G u' k' h' ∧
      Output flip d I J G q u' t.heap h' f (t.reg ⟨0,by have := WireToBack.room;omega⟩) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      work+tail+k' ≤ k+time A (C_back+P.pricing.rate)*units I J L := by
  have layout := before_input job ready.rep
  obtain ⟨t,u',k',h',n,go,top,⟨x,masks,pending,policy⟩,post⟩ :=
    a.runsPending (ready.history layout) edit dir entry
  obtain ⟨logical,full,pack,_⟩ := pending.layout
  have exactHeap : h' = logical := by
    refine Finmap.ext_lookup (fun i => pack.keep ?_)
    intro m
    obtain ⟨loc,r,lk,one⟩ := policy.masked i m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp loc
    obtain ⟨base,g,tab,live,ov⟩ := layout.physical
    obtain ⟨_,_,rd,_⟩ := live.graph.baseRows mv
    have vd := live.placed.loc _ (List.mem_toFinset.mpr mv) _ rd
    have eq := Option.some.inj ((Extract.loc_read live ov mv vd).symm.trans lk)
    exact live.clear mv ⟨_,vd,eq.symm ▸ one⟩
  exact ⟨t,u',k',h',n,go,top,⟨x,exactHeap.symm ▸ full⟩,post⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
