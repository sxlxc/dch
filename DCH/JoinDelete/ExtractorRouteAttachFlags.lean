module

public import DCH.JoinDelete.ExtractorRouteSignalled
public import DCH.JoinDelete.JoinStackFlags
import Mathlib.Tactic

/-! Both constructor walks preserve the initial bits. The returned list is available in register zero for publication. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}


open LocatorStack (Stack BatchFrame After region)
open ExtractorInstall (PointsAt)
variable {slots : Point → List ℕ} {S : Finset Point} {node : ℕ} {c : Cell}

variable {n : Mem} {U : Finset Point}
local notation "levels_" => Levels D h x y n l r S U A B

open Merger.Physical.BridgeCode (load Atom Script)

variable {m : Mem}

theorem Attached.flags (act : Attached D h x y n l r S U A B slots m)
    (prior : Based D h (S∪U) slots) (live : Point → Bool) {visible : Point → Prop}
    (signs : Signals D h (S∪U) live visible) :
    Signals D m.heap (S∪U) live visible ∧ m.reg 0=head B ∧ Chain m.heap 1 B := by
  have before : Earlier D h S U slots := fun q hq => (prior q hq).2
  have setup := act.setup
  obtain ⟨row,lk,child⟩ := fetch setup.child
  let a := n.put 12 (.ptr l)
  have go : lowerHeader.exec n=some a := by
    simp [lowerHeader,load,Script.exec,Atom.exec,setup.root,lk,child,a]
  obtain ⟨lowA,lowB,free⟩ := setup.lower_spare before
  have stack_ := fun q hq => JoinFork.stack_extend (setup.first_stack before q hq) setup.old
  obtain ⟨k,first,fr,pushed,_,regs⟩ :=
    JoinFork.attach_runs 12 a D S A l slots setup.first setup.left stack_ free rfl
  have size : k.size=n.size := congrArg Finset.card fr.keys
  have high : k.reg 13=.ptr r := (regs 13 (by decide)).trans setup.root

  have hull : JoinVisibility.HullList D k.heap (S∪U) B :=
    ⟨(fr.thread setup.second).cells,setup.right.points,setup.right.handles⟩
  obtain ⟨highA,highB,fresh⟩ := setup.upper_spare before
  obtain ⟨fin,last,post,linked,hd,saved⟩ :=
    JoinFork.attach_runs 13 k D (S∪U) B r (added slots A) (fr.thread setup.second) hull
      (setup.new_stack before fr pushed) fresh high
  have firstFlags := JoinFork.attach_flags 12 a D S A l slots setup.first setup.left stack_ free rfl first
  have lastFlags := JoinFork.attach_flags 13 k D (S∪U) B r (added slots A) (fr.thread setup.second) hull
    (setup.new_stack before fr pushed) fresh high last
  have full := Routine.seq_runs 0 (lowerHeader.sound 0 go).1 (Routine.seq_runs 0 first last)
  rw [LocatorStack.same_end act.runs full]
  refine ⟨?_,hd,(post.thread (fr.thread setup.second)).cells⟩
  apply signs.same
  intro p hp f hf
  obtain ⟨row,lk,px,_⟩ := (prior p hp).1
  have hit := setup.old _ _ lk
  have old : FingerTree.Code.read n.heap (D.base p) f=FingerTree.Code.read h (D.base p) f :=
    by
      change h.lookup (D.base p)=some row at lk
      change n.heap.lookup (D.base p)=some row at hit
      unfold FingerTree.Code.read
      rw [lk,hit]
  refine Eq.trans ?_ old
  rcases hf with rfl|rfl
  · exact (post.fields _ _ (by decide) (by decide) (by decide)).trans
      (fr.fields _ _ (by decide) (by decide) (by decide))
  have scalar : FingerTree.Code.read n.heap (D.base p) 0=some (.scalar p.1) :=
    Option.map_eq_some_iff.mpr ⟨_,hit,px⟩
  exact (lastFlags _ _ ((fr.fields _ 0 (by decide) (by decide) (by decide)).trans scalar)).trans
    (firstFlags _ _ scalar)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
