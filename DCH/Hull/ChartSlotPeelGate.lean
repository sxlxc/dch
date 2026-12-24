module

public import DCH.Hull.ChartSlotPeelMintPair
import Mathlib.Tactic

/-! Read the actual three counts before dispatching the nonconvex extraction pass. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

open Lift (Host Raw Start)
variable {z z' : Lift.Host 24} {base slot : ℕ}
open JoinDelete (chain_length needsExtraction)
open JoinDelete.Physical.ExtractorGate (Counts)
namespace Check

variable {src dst : Lift.Raw 24}

variable {src_ dst_ : Lift.Host 16}
open Prepare.Operand.Index (join_growing join_runs)
local notation "indexJoin" => Prepare.Operand.Index.join

theorem counts (tree : Family hs ranks ∅ d H l node X) (joined : 1<l.weight) :
    ∃child leaf,Counts H node child leaf l.lines ∅ := by
  cases tree with
  | tip _ edge _ => have e := edge.unit;omega
  | @branch H J a r i j A B child leaf root _ points _ _ q _ _ _ _ _ =>
    have inner : q.fork.lower.length=(UpperChain l.lines).length := by
      simpa only [List.length_map,points] using congrArg List.length q.fork.lowerHull.points
    have upper : q.fork.upper.length=(UpperChain (l.lines∪∅)).length := by
      simpa only [List.length_map,points,Finset.union_empty] using congrArg List.length q.fork.upperHull.points
    refine ⟨child,leaf,⟨Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩,
      Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩,
      ?_,by simpa using q.extractor.count,?_⟩⟩
    · rw [←inner];exact Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩
    rw [←upper];exact Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩

def inspect : Fragment := ops [.read 4 3 0,.read 4 4 1,.read 1 0 1,
  .read 0 2 2,.read 1 2 3,.read 4 2 6,
  .assignment (.arithmetic .add 3 3 7),.assignment (.arithmetic .add 7 3 7),
  .assignment (.arithmetic .add 2 7 2),.assignment (.arithmetic .add 6 6 6)]

def guard_ : Comparison 37 := .less 2 6
def gate : Descent.Program := .seq 0 (inspect.code 0) (.branch guard_ launch (.skip ..))

def loaded (s : Machine) (high child leaf : ℕ) (S X : Finset Point) :=
  let a : ℝ := (vertexFinset S).card
  let b : ℝ := X.card
  let c : ℝ := (vertexFinset (S∪X)).card
  let roots := ((s.put 0 (.ptr child)).put 1 (.ptr high)).put 1 (.ptr leaf)
  let size := ((roots.put 2 (.scalar a)).put 3 (.scalar b)).put 6 (.scalar c)
  let triple := (size.put 7 (.scalar (b+b))).put 7 (.scalar (b+b+b))
  (triple.put 2 (.scalar (a+(b+b+b)))).put 6 (.scalar (c+c))

theorem inspect_runs (ok : Descent.Ready s H mate m frame)
    (count : Counts H node child leaf S T) (root : s.reg 4=.ptr node) :
    let t := loaded s (mate node) child leaf S T
    (inspect.code 0).Runs s t 20 s.size ∧ Descent.Ready t H mate m frame ∧
      t.reg 4=.ptr node ∧ Cleanup.Safe s t ∧ t.size=s.size ∧
      guard_.target t=some (decide (needsExtraction S T)) := by
  obtain ⟨v,rd,lhs⟩ := Option.map_eq_some_iff.mp count.left
  obtain ⟨u,lk,inner⟩ := Option.map_eq_some_iff.mp count.inner
  obtain ⟨r,hit,owner⟩ := Option.map_eq_some_iff.mp count.extractor
  obtain ⟨low,high⟩ := ok.packed_.at_ _ _ rd
  obtain ⟨a,ar,lo⟩ := low
  obtain ⟨b,br,hi⟩ := high

  obtain ⟨c,cr,lc⟩ := (ok.packed_.at_ _ _ lk).low
  obtain ⟨w,wr,lw⟩ := (ok.packed_.at_ _ _ hit).low
  have sub : a 3=.ptr child := (lo 3).trans lhs
  have pair : a 4=.ptr (mate node) := lo 4
  have link : b 0=.ptr leaf := (hi 0).trans
    (show v 4=.ptr leaf by simpa [FingerTree.Code.read,rd] using count.right)
  have total : a 2=.scalar (UpperChain (S∪T)).length := (lo 2).trans
    (show v 2=.scalar (UpperChain (S∪T)).length by simpa [FingerTree.Code.read,rd] using count.hull)
  have small : c 2=.scalar (UpperChain S).length := (lc 2).trans inner
  have big : w 2=.scalar T.card := (lw 2).trans owner
  have ev : inspect.exec s=some (loaded s (mate node) child leaf S T) := by
    simp [inspect,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,loaded,
      root,ok.lookup ar,ok.lookup br,ok.lookup cr,ok.lookup wr,sub,pair,link,total,small,big,chain_length]
  refine ⟨(inspect.sound 0 ev).1,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩,root,?_,rfl,?_⟩
  · intro i hi'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi'
    rcases hi' with rfl|rfl|rfl|rfl|rfl <;> rfl

  have eq : ((vertexFinset S).card+(T.card+(T.card:ℝ)+T.card)<
      (vertexFinset (S∪T)).card+((vertexFinset (S∪T)).card:ℝ)) ↔ needsExtraction S T := by
    unfold needsExtraction
    exact_mod_cast (show (vertexFinset S).card+(T.card+T.card+T.card)<
      (vertexFinset (S∪T)).card+(vertexFinset (S∪T)).card ↔
      (vertexFinset S).card+3*T.card<2*(vertexFinset (S∪T)).card by omega)
  simp [guard_,Comparison.target,loaded,Store.put,Function.update,eq]

end Check

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
