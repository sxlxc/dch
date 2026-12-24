module

public import DCH.JoinDelete.ExtractorCalls
public import DCH.Merger.Machine.HandleSpec
import Mathlib.Tactic

/-! The shared-heap evaluation records the full peak. The merger contract
uses its own footprint. The same evaluation supplies both numbers. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

def withFrame (op : Operations σ) : Operations σ where
  create A B ans := ∃ (input : Memory) (reply : CallResult SharedHandle.Creation.program.machine.State) (peak : ℕ),
    SharedHandle.Creation.program.evaluates ⟨SharedHandle.Creation.createStart,input.regs,input.heap⟩ reply ∧
    ans.output=reply.output ∧ ans.time=reply.time ∧ ans.peak=reply.peak ∧
    reply.peak≤ input.heap.keys.card+peak ∧ op.create A B {ans with peak := peak}
  replace := op.replace
  read := op.read
  space := op.space

def Resident (op : Operations σ) (rep : σ → Inputs → LocatorTable → Prop) (h : Storage) (dir : ℕ)
    (s : Handle.State σ) (I : Inputs) (loc : LocatorTable) :=
  Handle.Rep op rep s I loc ∧ ∃regs l r A B es,
    SharedHandle.Creation.Ready ⟨regs,h⟩ I dir l r A B es ∧ ∀q∈I.visible,loc.locate q=locate es q

theorem native_create (spec : Spec op rep φ C) :
    CreateRefinement (withFrame (Handle.ops op)) (Resident op rep) := by
  intro input reply I dir l r A B es h lhs rhs one two ran out ready
  have start := Handle.Started.framed (I:=I) (g:=locate es) (time:=reply.time)
    (peak:=reply.peak-input.heap.keys.card+2*(I.left.length+I.right.length))
    input reply h dir l r A B es lhs rhs one two ran out ready rfl rfl rfl
  obtain ⟨⟨state,ys,t,peak⟩,ok,labels,time,space,logical⟩ :=
    Handle.realize spec ready.legal start (Handle.distinct ready)
  dsimp only at *
  obtain rfl := labels.trans out.symm
  obtain rfl := time
  exact ⟨state,⟨input,reply,peak,ran,rfl,rfl,rfl,by omega,ok⟩,logical,_,l,r,A,B,es,ready,fun _ _ => rfl⟩

theorem local_run {f child} {s t : TraversalState σ} (go : CheckRun (withFrame op) f child s t) :
    CheckRun op f child s t := by
  cases go with
  | keep h => exact .keep h
  | rebuild need batch call tab =>
    obtain ⟨_,_,peak,_,_,_,_,_,create⟩ := call
    exact .rebuild need batch create tab

theorem RebuildSite.installed {Q} {step : PhysicalStep (Handle.State σ)}
    {live d send m a X parent node owner pivot ps limit}
    (site : RebuildSite Q step live d send m a X parent node owner pivot ps limit)
    (spec : Spec op rep φ C) (cache : Handle.State σ) (table : LocatorTable) (f : Form)
    (source : m.reg 12=.ptr parent) (size : m.size≤limit) (counts : Counts m.heap parent node owner a.store X.toFinset)
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆vertexFinset (a.store∪X.toFinset)) (need : needsExtraction a.store X.toFinset)
    (absent : pivot.point∉a.store∪X.toFinset) :
    let u : TraversalState (Handle.State σ) := ⟨.fork a.tree (.leaf X) cache table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(gate (active Q)).Runs m n (clock z-clock u) limit ∧ clock u≤clock z ∧
      CheckRun (Handle.ops op) (.branch true f .leaf) step u z ∧
      Rebuilt (Resident op rep) (Handle.ops op) d site.rep a X parent owner site.outer n.heap z ∧
      (send=true → Packet d n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached d n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent := by
  obtain ⟨n,z,run,mon,check,layout,rest⟩ :=
    site.run (native_create spec) cache table f source size counts old vis need absent
  exact ⟨n,z,run,mon,local_run check,⟨layout.layout⟩,rest⟩

end DCH.JoinDelete.Physical.ExtractorGate
