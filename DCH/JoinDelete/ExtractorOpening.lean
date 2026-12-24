module

public import DCH.JoinDelete.ExtractorBuried
import Mathlib.Tactic

/-! Open a rebuilt extractor for the next edit. The lower subtree supplies only coordinate data, deletion flags and its current stacks. The allocation proof gives separation for every such row. -/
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

theorem Origin.opened
    (site : Origin D root owner (pre++pivot::post) forest h z)
    (child : ∀k b,forest k b → LowerTree D live root owner k b.store) :
    ∃(sib : Node Cache) (xs : List Point) (cm : Cache) (tab : LocatorTable) (dir : ℕ),
      let I := inputsAt true xs.toFinset sib.store
      z.tree=.fork sib (.leaf xs) cm tab ∧ xs=UpperChain xs.toFinset ∧
      Disjoint xs.toFinset sib.store ∧ Placed D (pre++pivot::post) owner h dir cm I tab ∧
      Background D live root owner pre post pivot sib.store h dir I ∧
      (∀i,(∀k b,forest k b → i∈k.keys) → External h dir I i) := by
  obtain ⟨b,V,cm,tab,dir,l,r,A,B,out,es,reg,k,low,tree,canon,dis,placed,ready,leafThread,
    chain,state,rootLive,old,lower,changes,apart,cells,ne,count⟩ := site.witness
  refine ⟨b.tree,UpperChain V,cm,tab,dir,tree,by rw [canon],?_,?_,?_,?_⟩
  · rw [canon];exact dis.symm
  · rw [canon];exact placed
  swap
  · rw [canon]
    exact fun i old => external_of_ready ready (apart _ (old k b state)).2
  rw [canon]
  let ids := (owner::out.map Cell.addr)++owned dir l r A B es
  let w := Reclaim.erased h ids
  have skip (i) (hi : i∈k.keys) (no : i≠owner) : i∉ids := by
    obtain ⟨a,b⟩ := apart _ hi
    simp [ids,no,a,b]
  have cut (i) (hi : i∈k.keys) (no : i≠owner) : w.lookup i=h.lookup i := by
    simp [w,Reclaim.erased,MergerOutput.erased_lookup,skip _ hi no]
  have addresses_old (c) (hc : c∈pre++pivot::post) : c.addr∈k.keys ∧ c.base∈k.keys := by
    obtain ⟨address,_,found,_⟩ := Chain.hasPayload old hc
    exact ⟨Finmap.mem_of_lookup_eq_some (fetch address).choose_spec.1,Finmap.mem_of_lookup_eq_some found⟩
  have keep (i) (hi : i∈w.keys) : i∉owner::out.map Cell.addr ∧ i∉owned dir l r A B es := by
    rw [show w.keys=h.keys \ ids.toFinset from Reclaim.erase_keys ..] at hi
    simpa only [ids,List.mem_toFinset,List.mem_append,not_or] using (Finset.mem_sdiff.mp hi).2

  have more : Extends w h := by
    intro i row read_
    have side := keep i (Finmap.mem_of_lookup_eq_some read_)
    have off : i∉ids := fun hit => (List.mem_append.mp hit).elim side.1 side.2
    simpa [w,Reclaim.erased,MergerOutput.erased_lookup,off] using read_
  have atPivot : pivot∈pre++pivot::post := by simp
  have guard := cells _ atPivot
  have pivotLive := (addresses_old _ atPivot).1
  refine ⟨w,out,⟨restrict_thread chain (skip _ rootLive ne) ?_,?_,guard.2.2.1,?_,?_⟩,
    leafThread,more,fun i hi => ⟨(keep _ hi).1,external_of_ready ready (keep _ hi).2⟩⟩
  · exact fun c hc => ⟨skip _ (addresses_old _ hc).1 (cells _ hc).1,
      skip _ (addresses_old _ hc).2 (cells _ hc).2.1⟩
  · simpa only [FingerTree.Code.read,cut _ pivotLive guard.1] using guard.2.2.2
  · have len : (pre++pivot::post).length=pre.length+post.length+1 := by simp;omega
    rw [len] at count
    simpa only [FingerTree.Code.read,cut _ rootLive ne] using count
  · intro q hq hidden
    change q∈(UpperChain V).toFinset∪b.store at hq
    change q∉vertexFinset ((UpperChain V).toFinset∪b.store) at hidden
    rw [canon] at hq hidden
    have no : q∉(inputsAt false b.store V).visible := by
      rw [inputsAt_visible,Finset.union_comm]
      exact fun hit => hidden (mem_vertexFinset.mpr (mem_upperChain.mp hit))
    have missing : q∉V := by
      rw [←canon]
      exact fun hit => no (placed.right.symm ▸ List.mem_toFinset.mp hit)
    exact (child _ _ state).hidden old lower changes atPivot cut
      ((Finset.mem_union.mp hq).resolve_left missing) (by rw [placed.points];exact no)

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
