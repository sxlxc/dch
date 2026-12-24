module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineStop
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Register
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackBank
import Mathlib.Tactic

/-! Read the spine interval before ownership and bridge registers are rewritten. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineBack MergerBands BackPrep WireToBack
open BackChain (BackChainWidth Preparation)
open GuardWindowBridge.Schedule (Event)

def save (win : SpineBack.Window) (r : Fin 2) : Word :=
  if r = 0 then cursor (sentinel win.sites.post) win.sites.mid
  else sentinel win.sites.post

def fetch (N : ℕ) (i : Fin WindowWidth) : Fin (Finish.width N + 2) :=
  Fin.castAdd 2 (Finish.ports N (backPort (BackChain.sourcePorts (windowSource i))))

private theorem intact (i : Fin WindowWidth) :
    ∀ pair ∈ wireRoutes, pair.1 ≠ BackChain.sourcePorts (windowSource i) := by
  have box : boxSourcePort ≠ BackChain.sourcePorts (windowSource i) := by
    intro eq
    have bad := congrArg Fin.val (BackChain.sourcePorts.injective eq)
    change 16 + 4 = 16 + (HullWidth + i.val) at bad
    unfold HullWidth at bad
    omega
  have site (b : Bool) (j : Fin 8) :
      siteSourcePort b j ≠ BackChain.sourcePorts (windowSource i) := by
    intro eq
    have bad := congrArg Fin.val (BackChain.sourcePorts.injective eq)
    change (if b then eastPort j else westPort j).val = 16 + (HullWidth + i.val) at bad
    have := (if b then eastPort j else westPort j).isLt
    omega
  intro pair mem
  simp only [wireRoutes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact box
  · exact (BackChain.source_ne_spine _ _).symm
  · exact (BackChain.source_ne_spine _ _).symm
  all_goals exact site _ _

variable {N : ℕ} {m : Finish.State N} {es : List Event} {d₀ f₀ : Heap}
  {back : Fin BackChainWidth → Word} {win : SpineBack.Window} {pl : Plan} {t₀ : Mem}
  {a₀ : Preparation 6 false t₀} {b₀ : Preparation 7 true ⟨t₀.reg,a₀.output.heap⟩}
  {stored : ArchivePath.State} {west : FreshSites pl.west} {east : FreshSites pl.east}
  {regs : Fin R_core → Word} {dst : Destinations}

theorem fetch_reg (eq : Finish.bank m = postTwoPhaseStore es d₀ f₀ back)
    (preload : ∀ i, (∀ pair ∈ wireRoutes, pair.1 ≠ i) → back i =
      (backInput (w:=win) (p:=pl) a₀ b₀ stored west east regs dst).reg i)
    (v : Fin 2 → Word) (i : Fin WindowWidth) :
    (m.extend v).reg (fetch N i) = windowPorts win stored i := by
  unfold fetch
  simp only [Store.extend,Fin.addCases_left]
  let j := BackChain.sourcePorts (windowSource i)
  change (Finish.bank m).reg (backPort j) = _
  rw [eq]
  have read : (postTwoPhaseStore es d₀ f₀ back).reg (backPort j) = back j :=
    Banks.left_reg ..
  rw [read,preload _ (intact i)]
  unfold backInput BackChain.initialStore
  rw [BackChain.initial_source]
  exact congrFun (sourceWindow pl win stored west east) i

def firstSource (N : ℕ) : Source (Finish.width N+2) :=
  .first (fetch N 3) (.copy (fetch N 0))
def stopSource (N : ℕ) : Source (Finish.width N+2) := .copy (fetch N 0)
def captureStep (N : ℕ) : Step (Finish.width N+2+2) 10 :=
  .seq ((firstSource N).instruction (fetch N 5) 0) ((stopSource N).instruction (fetch N 5) 1)
def capture (N : ℕ) : Routine (Finish.width N+2+2) 10 :=
  (captureStep N).toRoutine (Fin.castAdd 2 (fetch N 5))

theorem capture_runs (eq : Finish.bank m = postTwoPhaseStore es d₀ f₀ back)
    (after_ : stored.reg 6 = front win.right)
    (preload : ∀ i, (∀ pair ∈ wireRoutes, pair.1 ≠ i) → back i =
      (backInput (w:=win) (p:=pl) a₀ b₀ stored west east regs dst).reg i)
    (v r : Fin 2 → Word) :
    (capture N).Runs ((m.extend v).extend r) ((m.extend v).extend (save win)) 4 m.size := by
  let y := (m.extend v).reg
  have nil : y (fetch N 5) = .nil := fetch_reg eq preload v 5
  have fst : y (fetch N 3) = front win.fresh := fetch_reg eq preload v 3
  have snd : y (fetch N 0) = sentinel win.sites.post := by
    have same : y (fetch N 0) = stored.reg 6 := fetch_reg eq preload v 0
    rw [same,after_]
    simp [front,SpineBack.Window.right,sentinel]
  have start : (firstSource N).value y = cursor (sentinel win.sites.post) win.sites.mid := by
    simp only [firstSource,Source.first,Source.value,fst,snd,SpineBack.Window.fresh,front]
    cases win.sites.mid <;> simp [optPtr,cursor]
  have first := Source.exec y r nil (n:=2) 0 (firstSource N) m.heap
  rw [start] at first
  have two := Source.exec y (Function.update r 0 (cursor (sentinel win.sites.post) win.sites.mid))
    nil (n:=2) 1 (stopSource N) m.heap
  have last : (stopSource N).value y = sentinel win.sites.post := snd
  have done : Function.update (Function.update r 0 (cursor (sentinel win.sites.post) win.sites.mid))
      1 (sentinel win.sites.post) = save win := by
    funext i
    fin_cases i <;> simp [save]
  rw [last,done] at two
  have step : (captureStep N).exec (Banks.store y r m.heap) =
      some (Banks.store y (save win) m.heap) := by
    rw [captureStep,Step.exec,first,Option.bind_some,two]
  exact (Step.sound _ (Fin.castAdd 2 (fetch N 5)) step).1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
