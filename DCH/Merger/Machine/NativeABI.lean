module

public import DCH.Merger.Machine.CreatedLocators
public import DCH.Merger.Machine.LiveSpace
import Mathlib.Tactic

/-! The public two-source representation and argument marshalling depend
only on the shared heap and registers. Relocating a verified routine
into a larger program preserves its calling convention. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Native
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

variable {N M : ℕ} {a : Link.Bytecode N} {b : Link.Bytecode M} {ca la ra : Fin N} {cb lb rb : Fin M}
local notation "P" => Branch.native a ca la ra
local notation "Q" => Branch.native b cb lb rb

def memory (s : (withCode a).State) : Memory := ⟨s.reg,s.heap⟩

def Rep (s : (withCode a).State) (I : Inputs) (loc : LocatorTable) (bases : Bases) :=
  ∃ dir l r A B es, Ready (memory s) I dir l r A B es ∧ Covered s.heap dir l r A B es ∧
    loc=⟨SharedHandle.Alignment.locate es,(standard a s.pc).read s⟩ ∧ bases=basesOf A B

theorem Rep.creation {s I loc bs} : Rep s I loc bs ↔ Creation.Rep s I loc bs := Iff.rfl

theorem change_state {s : (withCode a).State} {t : (withCode b).State} {I loc bs}
    (reg : s.reg=t.reg) (heap : s.heap=t.heap) (rep : Rep s I loc bs) : Rep t I loc bs := by
  obtain ⟨dir,l,r,A,B,es,h,cover,rfl,rfl⟩ := rep
  have eq : memory s=memory t := congrArg₂ Memory.mk reg heap
  refine ⟨dir,l,r,A,B,es,eq ▸ h,heap ▸ cover,?_,rfl⟩
  unfold Program.read Program.baseOf Program.pointAt
  simp only [heap]

theorem same_marshal {s : (withCode a).State} {t : (withCode b).State} (mem : memory s=memory t)
    (reuse : Point → Option ℕ) (L : List Point) :
    memory ((P).marshalUsing s reuse L).state=memory ((Q).marshalUsing t reuse L).state ∧
    ((P).marshalUsing s reuse L).head=((Q).marshalUsing t reuse L).head ∧
    ((P).marshalUsing s reuse L).bases=((Q).marshalUsing t reuse L).bases := by
  induction L with
  | nil => exact ⟨mem,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨hm,hd,hs⟩ := ih
    obtain ⟨hr,hk⟩ := Memory.mk.inj hm
    cases val : reuse p <;> simp only [Program.marshalUsing,val]
    all_goals
      simp only [memory,Program.allocPair,State.fresh,hr,hk,hd,hs]
      constructor <;> first | rfl | (constructor <;> first | rfl | trivial)

theorem base_iff {s : (withCode a).State} {i j} : (P).baseOf s i=some j ↔ FingerTree.Code.read s.heap i 0=some (.ptr j) := by
  change ((s.heap.lookup i).bind (fun r => match r 0 with | .ptr k => some k | _ => none))=some j ↔ _
  cases lk : s.heap.lookup i with
  | none => simp [FingerTree.Code.read,lk]
  | some row => cases w : row 0 <;> simp [FingerTree.Code.read,lk,w]

theorem empty_result {f : Fragment} {m n : Memory} {k bound : ℕ} (run : f.Runs m n k bound)
    (zero : n.regs 2=.nil) :
    let prg := standard f.code f.first
    ∃ r : CallResult prg.machine.State, prg.evaluates ⟨f.first,m.regs,m.heap⟩ r ∧
      memory r.state=n ∧ r.output=[] ∧ r.time≤k ∧ r.peak≤bound := by
  let last : (withCode f.code).State := ⟨f.last,n.regs,n.heap⟩
  obtain ⟨c,time,space⟩ := run.call f.halt
  let r : CallResult (withCode f.code).State := ⟨last,[],c.time,c.space⟩
  refine ⟨r,⟨last,c,⟨[],?_,.nil,rfl⟩,rfl,rfl⟩,rfl,rfl,time,space⟩
  change Nodes (standard f.code f.first) n.heap (n.regs 2) [] [];rw [zero];exact Nodes.nil

end DCH.Merger.Physical.Native
