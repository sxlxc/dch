module

public import DCH.JoinDelete.ExtractorOpening
public import DCH.JoinDelete.ExtractorSplice
import Mathlib.Tactic

/-! Start the next deletion at the public base and install the fresh interval. The cost includes every leaf, merger and publication instruction. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

variable {owner : ℕ} {z : TraversalState Cache} {forest : Storage → TraversalState Cache → Prop}

/-- The program's only argument register is the public base. -/
def beginDelete : Routine 16 9 := .seq 0 (locateSlot.code 0) (publishVisit (fun _ => countedLeaf))

def Published (forest : Storage → TraversalState Cache → Prop) (D : Physical.Directory) (live : Point → Bool) (left : PhysicalStep Cache)
    (root owner : ℕ) (pre post : List Cell) (pivot : Cell) (m : Mem) (z : TraversalState Cache) : Prop :=
    let delta := newlyVisible z.store (z.store.erase pivot.point)
    ∃(n : Mem) (b : TraversalState Cache) (ticks : ℕ)
      (sib : Node Cache) (xs : List Point) (cm : Cache) (tab : LocatorTable)
      (dir : ℕ) (ans : CallResult Cache) (next : LocatorTable),
      z.tree=.fork sib (.leaf xs) cm tab ∧ b.store=z.store.erase pivot.point ∧
      beginDelete.Runs m n ticks (m.size+3*z.store.card) ∧
      ticks+36*delta.length+95≤ForkPath.clock b-ForkPath.clock z ∧
      PublishedAt (PathRun publicOps left (CheckedRun.atForm publicOps live .leaf))
        D live root pre post pivot z b n ∧
      Replaced (fun h dir => Paired D dir h) D true sib dir root pre post pivot z b n.heap ∧
      Paired D dir n.heap ans.state (inputsAt true (xs.toFinset.erase pivot.point) sib.store) next ∧
      External n.heap dir (inputsAt true (xs.toFinset.erase pivot.point) sib.store) root ∧
      Observed m.heap n.heap root owner xs.toFinset sib.store dir (inputsAt true xs.toFinset sib.store) ∧
      pivot.point∈xs.toFinset ∧
      (∀i,(∀k b,forest k b → i∈k.keys) → External m.heap dir (inputsAt true xs.toFinset sib.store) i) ∧
      (∃t,b.tree=.fork sib t ans.state next ∧ t.store=xs.toFinset.erase pivot.point) ∧
      (∃u v : Local,Response Zig.algorithm D dir u v cm (inputsAt true xs.toFinset sib.store)
        tab true pivot.point [] ans next) ∧
      ans.output=delta.map next.locate ∧
      (∃(ys : List Cell) (slots : Point → List ℕ),ys.map Cell.point=delta ∧
        ∀q∈ys,LocatorStack.After n.heap slots root q ∧ q.base=D.base q.point ∧
          FingerTree.Code.read n.heap q.addr 3=some (.ptr (next.locate q.point))) ∧
      ticks+credit_ ans.state≤credit_ cm+(billed_+2056)*(1+delta.length)

theorem Origin.published (left : PhysicalStep Cache)
    (site : Origin D root owner (pre++pivot::post) forest m.heap z)
    (child : ∀k b,forest k b → LowerTree D live root owner k b.store)
    (initialCount : FingerTree.Code.read m.heap owner 2=some (.scalar (pre++pivot::post).length))
    (arg : m.reg 0=.ptr (D.base pivot.point)) :
    Published forest D live left root owner pre post pivot m z := by
  unfold Published
  dsimp only
  obtain ⟨sib,xs,cm,tab,dir,tree,canonical,apart,placed,display,freeBefore⟩ := site.opened child
  let I := inputsAt true xs.toFinset sib.store
  have source : I.right=xs := canonical.symm
  have points : (pre++pivot::post).map Cell.point=I.visible := placed.points
  have order : UpperChain (xs.toFinset∪sib.store)=pre.map Cell.point++pivot.point::post.map Cell.point := by
    rw [←inputsAt_visible true,←points,List.map_append,List.map_cons]
  have hit : pivot.point∈UpperChain (xs.toFinset∪sib.store) := by rw [order];simp
  have leafvis : pivot.point∈UpperChain xs.toFinset := by
    change pivot.point∈I.right
    rw [←show I.visible=I.right from placed.right,←points];simp
  have owns := upperVertices_subset _ (mem_upperChain.mp leafvis)
  have length : (pre++pivot::post).length=I.right.toFinset.card := by
    have eq := congrArg List.length (points.trans placed.right)
    rw [List.length_map] at eq
    have uniq := (upperChain_increasing xs.toFinset).imp (fun h e => h.ne (congrArg Prod.fst e))
    rw [eq,source,canonical,List.toFinset_card_of_nodup uniq]
  rw [length] at initialCount
  obtain ⟨j,link,own,call⟩ := placed.level_child display z.mergerTime z.mergerUnits m.size initialCount
  change I.right=xs at source
  rw [show (inputsAt true xs.toFinset sib.store).right=xs from source] at call
  obtain ⟨reg,l,r,A,B,es,out,names,ready,_⟩ := placed.rows
  obtain ⟨tag,read_,select_⟩ := ForkPath.direction ready apart leafvis
  rw [←names] at read_
  have prepare := locateSlot_exec link arg
  let a := m.put 2 (.ptr pivot.addr)
  have base : a.reg 0=.ptr (D.base pivot.point) := by simp [a,Store.put,arg]

  obtain ⟨n,b,ticks,go,mon,budget,posted,⟨t,ans,next,u,v,ys,slots,state,trace,del,edit,saved,free,measures,pts,refs,added⟩,rep⟩ :=
    raw_runs (Q:=fun _ => countedLeaf) (live:=live) (left:=left) (right:=CheckedRun.atForm publicOps live .leaf)
      (m:=a) (root:=root) (pivot:=pivot) (pre:=pre) (post:=post) (c:=.leaf xs) (sibling:=sib)
      (time:=z.mergerTime) (units:=z.mergerUnits) (s:=cm) (loc:=tab) (cap:=m.size)
      true apart order owns base (by simp [a,Store.put]) le_rfl link.handle read_ select_ own link.leaf placed.reserve call
  have orig : TraversalState.mk (forkAt true (.leaf xs) sib cm tab) z.mergerTime z.mergerUnits=z := by
    rw [show forkAt true (.leaf xs) sib cm tab=.fork sib (.leaf xs) cm tab from rfl,←tree]
  rw [orig] at budget posted pts rep
  have old : z.store=xs.toFinset∪sib.store := by
    conv_lhs => rw [←orig]
    exact forkAt_store true (.leaf xs) sib cm tab
  obtain ⟨erased,elapsed,steps,empty⟩ := leaf_trace (live:=live)
    (a:=⟨.leaf xs,z.mergerTime,z.mergerUnits⟩) (b:=t) (p:=pivot.point)
    (L:=newlyVisible xs.toFinset t.store) trace canonical
  change t.store=xs.toFinset.erase pivot.point at erased
  have union_ : t.store∪sib.store=z.store.erase pivot.point := by
    rw [erased,old]
    have away := Finset.disjoint_left.mp apart owns
    ext q
    by_cases qp : q=pivot.point
    · simp [qp,away]
    · simp [qp]
  have after : b.store=z.store.erase pivot.point := by
    rw [state,←union_];exact forkAt_store true t.tree sib ans.state next
  rw [after] at pts
  simp only [Node.store,empty] at edit state del
  have update := (del.legal_call true hit owns).2
  rw [empty] at update
  have report : I.report (I.replace true pivot.point [])=newlyVisible z.store (z.store.erase pivot.point) := by
    unfold I
    rw [update,Inputs.report,inputsAt_visible,inputsAt_visible,union_,←old]
    rfl
  have work := edit.work
  rw [report] at work
  have ordered := edit.ordered.trans (congrArg (List.map next.locate) report)
  have length := congrArg List.length ordered
  rw [List.length_map] at length
  have card : z.store.card=xs.toFinset.card+sib.store.card := by rw [old,Finset.card_union_of_disjoint apart]
  have run := Routine.seq_runs 0 (locateSlot.sound 0 prepare).1 go
  rw [show locateSlot.cost=4 by rfl] at run
  refine ⟨n,b,_,sib,xs,cm,tab,dir,ans,next,tree,after,run.mono le_rfl ?_,?_,posted,rep,
    erased ▸ saved,erased ▸ free,measures,owns,freeBefore,⟨t.tree,by rw [state];rfl,erased⟩,⟨u,v,edit⟩,ordered,⟨ys,slots,pts,fun q h => ⟨added q h,refs q h⟩⟩,?_⟩
  · simp only [Node.store];omega
  · rw [after] at budget;omega
  · rw [after,state] at budget
    simp only [ForkPath.clock,unitCost,elapsed,steps,Nat.mul_add,List.length_nil,Nat.add_zero,
      Nat.add_mul,Nat.mul_one] at work budget ⊢
    omega

variable {outer : List Cell}

theorem Origin.displayed (site : Origin D root owner outer forest h z) :
    outer.map Cell.point=UpperChain z.store := by
  obtain ⟨b,V,cm,tab,dir,l,r,A,B,out,es,reg,k,low,tree,canon,_,placed,_⟩ := site.witness
  have eq : z.store=b.store∪V := by
    rw [TraversalState.store,tree,Node.store,Node.store,canon]
    rfl
  exact placed.points.trans ((inputsAt_visible false b.store V).trans (congrArg UpperChain eq.symm))

/-- A single call starts at the base. The split of the external hull
and the edited child are witnesses produced by the proof. -/
def Delivered (forest : Storage → TraversalState Cache → Prop) (D : Physical.Directory) (live : Point → Bool) (left : PhysicalStep Cache)
    (root owner : ℕ) (outer : List Cell) (m : Mem) (z : TraversalState Cache) (p : Point) : Prop :=
  ∃pre post pivot,outer=pre++pivot::post ∧ pivot.point=p ∧ Published forest D live left root owner pre post pivot m z

theorem Origin.at_point (site : Origin D root owner outer forest m.heap z)
    (child : ∀k b,forest k b → LowerTree D live root owner k b.store)
    (count : FingerTree.Code.read m.heap owner 2=some (.scalar outer.length))
    (hit : p∈UpperChain z.store) (arg : m.reg 0=.ptr (D.base p)) :
    Delivered forest D live left root owner outer m z p := by
  rw [←site.displayed] at hit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hv
  exact ⟨xs,ys,v,rfl,rfl,site.published left child count arg⟩

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
