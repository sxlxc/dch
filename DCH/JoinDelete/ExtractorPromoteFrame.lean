module

public import DCH.JoinDelete.ExtractorPromoteBatch
public import DCH.JoinDelete.ExtractorDensity
import Mathlib.Tactic

/-! Keep the pending parent packet, header and level slots in a disjoint region while the leaf shrinks. -/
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

namespace Promote
open Merger.Physical.BridgeCode (Script Atom)
open ExtractorMove (View)
variable {node owner cap root : ℕ} {xs pre post outer : List Cell} {x : Cell} {m : Local}
  {live : Point → Bool} {X : Finset Point} {a b : TraversalState Cache} {k : Storage}

variable {initial : Storage} {allRows : List Cell}

open ExtractorInstall (Lower HeldPacket)
variable {pivot : Cell} {ps : List Point} {send : Bool} {reply : Word} {held : Storage}

structure Frame (D : Physical.Directory) (initial held : Storage) (root node owner : ℕ)
    (outer allRows : List Cell) (pivot : Cell) (send : Bool) (ps : List Point) (reply : Word) : Prop where
  inside : Extends held initial
  apart : ∀i∈held.keys,i∉node::allRows.map Cell.addr
  hull : Thread held root outer
  names : ∀c∈outer,c.base=D.base c.point
  levels : ∀c∈outer,FingerTree.Code.read held c.addr 2=some (.ptr root)
  saved : SavedParent held root owner outer.length pivot.addr reply outer
  left : FingerTree.Code.read held root 3=some (.ptr node)
  right : FingerTree.Code.read held root 4=some (.ptr owner)
  fresh : ∀c∈outer,FingerTree.Code.read initial node 0≠some (.ptr c.base)
  removed : Detached D held pivot.point pivot.addr
  nr : pivot.addr≠root
  no : pivot.addr≠owner
  pending : ∀low,(∀c∈outer,Lower held c (low c)) →
    send=true → HeldPacket D held root owner outer low ps reply

variable (frame : Frame D initial held root node owner outer allRows pivot send ps reply)

include frame in
theorem Frame.extends_ (state : Rep D initial node allRows h a) : Extends held h := by
  intro i row lk
  rw [state.frame i (frame.apart _ (Finmap.mem_of_lookup_eq_some lk))]
  exact frame.inside i row lk

theorem lower_more {c : Cell} {opt : Option ℕ}
    (old : Lower held c opt) (ex : Extends held h) : Lower h c opt := by
  refine ⟨SourceSplice.Extends.read ex old.downward,?_⟩
  intro i hi
  obtain ⟨⟨edge,row,lk,x,y⟩,down⟩ := old.leaf i hi
  exact ⟨⟨SourceSplice.Extends.read ex edge,row,ex _ _ lk,x,y⟩,SourceSplice.Extends.read ex down⟩

include frame in
theorem Frame.return_ (state : Rep D initial node allRows h a) :
    SavedParent h root owner outer.length pivot.addr reply outer := by
  have ex := frame.extends_ state
  obtain ⟨count,wait_,old,⟨v,at_⟩,distinct,low,leaves,safe⟩ := frame.saved
  exact ⟨SourceSplice.Extends.read ex count,SourceSplice.Extends.read ex wait_,SourceSplice.Extends.read ex old,
    ⟨v,SourceSplice.Extends.read ex at_⟩,distinct,low,fun _ hc => lower_more (leaves _ hc) ex,safe⟩

include frame in
theorem Frame.pending_ (state : Rep D initial node allRows h a) (low : Cell → Option ℕ)
    (leaves : ∀c∈outer,Lower h c (low c)) :
    Detached D h pivot.point pivot.addr ∧ pivot.addr≠root ∧ pivot.addr≠owner ∧
    (send=true → HeldPacket D h root owner outer low ps reply) := by
  have ex := frame.extends_ state
  refine ⟨frame.removed.extend ex,frame.nr,frame.no,?_⟩
  intro yes
  have lower (c) (hc : c∈outer) : Lower held c (low c) := by
    obtain ⟨old,good,_⟩ := frame.saved.slots
    have eq := Option.some.inj ((leaves c hc).downward.symm.trans
      (SourceSplice.Extends.read ex (good c hc).downward))
    have same : low c=old c := by
      cases u : low c <;> cases v : old c <;> simp [u,v,ptr] at eq ⊢
      exact eq
    rw [same];exact good c hc
  obtain ⟨xs,hd,chain,pts,base,free⟩ := frame.pending low lower yes
  exact ⟨xs,hd,ex.chain chain,pts,base,free⟩

include frame in
theorem Frame.children (state : Rep D initial node allRows h a) :
    ∃left,Thread h node left ∧ JoinVisibility.HullList D h a.store left ∧ Thread h root outer ∧
    (∀c∈outer,c.base=D.base c.point) ∧ ∀c∈outer,FingerTree.Code.read h c.addr 2=some (.ptr root) := by
  obtain ⟨xs,tree,leaf,_⟩ := state.contents
  have ex := frame.extends_ state
  exact ⟨xs,leaf.thread,⟨leaf.thread.cells,by rw [TraversalState.store,tree];exact leaf.points,leaf.bases⟩,
    frame.hull.extend ex,frame.names,fun _ hc => SourceSplice.Extends.read ex (frame.levels _ hc)⟩

include frame in
theorem Frame.header_ (state : Rep D initial node allRows h a) :
    ChildHeader root node owner outer h a.store := by
  obtain ⟨xs,tree,leaf,_⟩ := state.contents
  have ex := frame.extends_ state
  obtain ⟨_,found⟩ := frame.saved.ownerHead
  have diff (i) (hi : i∈held.keys) : node≠i := fun e => frame.apart _ hi (List.mem_cons.mpr (.inl e.symm))
  refine ⟨SourceSplice.Extends.read ex frame.left,SourceSplice.Extends.read ex frame.right,?_,
    diff _ (Finmap.mem_of_lookup_eq_some (fetch frame.left).choose_spec.1),
    diff _ (Finmap.mem_of_lookup_eq_some (fetch found).choose_spec.1),
    fun c hc => state.header ▸ frame.fresh c hc⟩
  rw [TraversalState.store,tree,Node.store,←leaf.points,List.length_map]
  exact leaf.count

include frame in
theorem Frame.scan (live : Point → Bool) (cap : ℕ) (X : Finset Point) :
    ExtractorMove.FullChild (program.bank 6) (CheckedRun.atForm publicOps live .leaf)
      (Rep D initial node allRows) live ForkPath.clock 24 cap node owner X outer :=
  full live cap frame.names (fun _ hi => frame.apart _ (frame.hull.cells.live _ hi))

structure Stacks (D : Physical.Directory) (live : Point → Bool) (root owner : ℕ)
    (h : Storage) (xs : List Cell) : Prop where
  marked : ∀c∈xs,FingerTree.Code.read h c.base 3=some (flag c.base (!live c.point))
  bound : ∀c∈xs,LocatorStack.Stack h c.base [c.addr]
  separate : ∀c∈xs,∀i∈[c.base,c.addr],i≠root ∧ i≠owner

theorem Rep.lower (state : Rep D initial node allRows h a)
    (leaf : Leaf D initial node allRows) (saved : Stacks D live root owner initial allRows) :
    LowerTree D live root owner h a.store := by
  obtain ⟨xs,tree,ok,subset,_,stable⟩ := state.contents
  intro p hp
  rw [TraversalState.store,tree,Node.store] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  have old := subset hq
  have same := state.shared q (Chain.hasPayload leaf.thread.cells old).2
  have stack := saved.bound q old
  rw [←ok.bases _ hq]
  refine ⟨?_,(Chain.hasPayload ok.thread.cells hq).2,[q.addr],?_,saved.separate q old⟩
  · simpa only [FingerTree.Code.read,same] using saved.marked _ old
  · refine ⟨stack.down.copy ?_,stack.up.copy ?_,fun i hi => ?_,stack.unique⟩
    · intro i hi
      simp at hi
      rcases hi with rfl|rfl
      · simp [FingerTree.Code.read,same]
      · exact stable q hq 5 (by decide) (by decide) (by decide)
    · intro i hi
      simp at hi
      subst i
      exact stable q hq 4 (by decide) (by decide) (by decide)
    · simp at hi
      subst i
      exact (Chain.hasPayload ok.thread.cells hq).1

end Promote

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
