module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Restore
import Mathlib.Tactic

/-! Load the two renewal slabs and their site chains, then execute the
publishing routine on exactly the gathered registers. -/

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

/-- The continuation describes a single execution of the join, including
the records and splitter fee schedule it produced. The seven copied
arguments are supplied by the preceding crossing pass. -/
structure Staged (P : Invariant) (d : Directory) (k A work : ℕ)
    {root : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {side flip : Bool} {q : Point} {L : List Point}
    {h f : Heap} {s out : Start.Memory}
    (job : Start.Work root I J K G u side flip q L h f s out)
    (es : List Event) (t : WireStore) (ps : List Item) (back : Fin BackChainWidth → Word) where
  p : Plan
  w : SpineBack.Window
  u' : Name
  front : ℕ
  phase : ℕ
  entry : work ≤ front + phase + A*units I J L
  pub : Publication P d k front phase job u' p w
  events : p.events = es
  boxes : p.jobs.map Job.box = CrossingWire.boxIds ps
  lane : Fin 16 → Word
  l : Preparation 6 false ⟨lane,t.heap⟩
  r : Preparation 7 true ⟨lane,l.output.heap⟩
  left : l.plan = p.left
  right : r.plan = p.right
  west : BackPrep.FreshSites p.west
  east : BackPrep.FreshSites p.east
  wl : west.crossing = (CrossingWire.sideSites ps false).map SiteData.addr
  er : east.crossing = (CrossingWire.sideSites ps true).map SiteData.addr
  low : west.Ready r.output.heap
  high : east.Ready (west.link r.output.heap)
  links : BackPrep.siteLinkHeap west east r.output.heap = p.start.heap
  regs : Fin R_core → Word
  commit : Repair.PreparedCommit pub.run.log pub.run.book flip p.hull.pre regs pub.run.t.heap pub.committed
  accepts : pub.setup.accepts (regs ∘ Repair.serviceSlot)
  dst : Destinations
  preload : ∀ i, (∀ pair ∈ wireRoutes, pair.1 ≠ i) → back i =
    (backInput (w:=w) l r (saved job) west east regs dst).reg i

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}

variable {es : List Event} {d₀ f₀ : Heap} {back : Fin BackChainWidth → Word}
  {t : WireStore} {ps : List Item} {A work : ℕ}

namespace Staged
variable (a : Staged P d k A work job es t ps back)

open BackChain in
theorem run (past : TipHistory job.x I K)
    (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset)) :
    ∃ (b : Store BackChainWidth 10) (k' : ℕ) (h' : Heap) (workBack : ℕ),
      (Repair.back flip a.pub.setup.code).Runs
        (backInput (w:=a.w) a.l a.r (saved job) a.west a.east a.regs a.dst)
        b (prepWork a.l a.r + loadWork + workBack + Repair.totalOverhead + 7*(delivered I J q).length)
        (max (t.size+a.p.left.w.size+a.p.right.w.size) (a.p.size+(delivered I J q).length)) ∧
      b.reg ⟨9,by have := BackChain.room; omega⟩ = .ptr root ∧ Codec.Pending P d root J G a.u' k' h' a.pub.y a.pub.setup.masks ∧
      Output flip d I J G q a.u' b.heap h' f (b.reg ⟨0,by have := BackChain.room; omega⟩) ∧
      (∀ z ∈ I.visible, z ≠ q → a.u' z = u z) ∧
      a.front+a.phase+prep a.p+workBack+k' ≤ k+(C_back+P.pricing.rate)*units I J L := by
  let bridge := Function.update a.dst.bridge ownerHead (boxHead a.p.jobs)
  let hull := Function.update a.dst.hull walkHead (boxHead a.p.jobs)
  obtain ⟨s₂,first,h₂,input⟩ := prepareBoth_runs a.l a.r
    (BackPrep.sourcePorts a.p a.w (saved job) a.west a.east) a.regs bridge
    a.dst.west a.dst.east hull a.dst.refresh
  rw [a.left,a.right] at first input
  have load := BackPrep.loadBanks_run a.low a.high
    (⟨a.pub.hand.after,a.pub.hand.before⟩ : BackPrep.WindowSaved a.w (saved job))
    a.regs bridge a.dst.west a.dst.east hull a.dst.refresh rfl
  rw [a.links] at load
  obtain ⟨tBack,k',h',workBack,go,rootWord,rep,out,stable,bill⟩ := a.pub.back past edit dir a.regs a.commit a.accepts
  let loaded := Banks.store (BackPrep.sourcePorts a.p a.w (saved job) a.west a.east)
    (Publication.input a.p a.w job a.regs).reg a.p.start.heap
  have gather : RegisterMap.gather BackPrep.backPorts loaded = Publication.input a.p a.w job a.regs :=
    BackPrep.gatherRight ..
  rw [← gather] at go
  have next := embed_runs _ input (Repair.load_runs load go)
  let b := RegisterMap.store loadPorts s₂.reg (RegisterMap.store BackPrep.backPorts loaded.reg tBack)
  have port (i : Fin R_spine_back) : b.reg (spinePorts i) = tBack.reg i := by
    rw [← load_back]
    exact (RegisterMap.inside ..).trans (RegisterMap.inside ..)
  have n : a.r.output.size ≤ t.size+a.p.left.w.size+a.p.right.w.size := by
    change a.r.output.heap.keys.card ≤ _
    rw [← h₂]
    exact first.output_size
  refine ⟨b,k',h',workBack,?_,(port _).trans rootWord,rep,?_,stable,bill⟩
  · exact (Routine.seq_runs _ first next).mono
      (by unfold prepWork loadWork; omega) (by
        change max (t.size+a.p.left.w.size+a.p.right.w.size)
          (max a.r.output.size (a.p.size+(delivered I J q).length)) ≤ _
        omega)
  have ret : b.reg ⟨0,by have := BackChain.room; omega⟩ = tBack.reg ⟨0,by have := SpineBack.room; omega⟩ :=
    port ⟨0,by have := SpineBack.room; omega⟩
  change Output flip d I J G q a.u' tBack.heap h' f (b.reg ⟨0,by have := BackChain.room; omega⟩)
  rw [ret]
  exact out

end Staged

end DCH.Unified.Merger.PhysMergerFinal.Finish
