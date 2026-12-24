module

public import DCH.JoinDelete.ExtractorLeafFrame
import Mathlib.Tactic

/-! Open the actual leaf procedure from the installed layout at every visible point, without a child execution or frame hypothesis. -/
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

variable {outer : List Cell} {owner : ℕ}
theorem Placed.child (init : Placed D outer owner h dir s I loc)
    (parentChain : Chain h 1 outer) (mem : p∈I.visible) (live : Point → Bool) (time units cap : ℕ) :
    ∃x y, Link D h loc.locate x y ∧ x.point=p ∧
      FingerTree.Code.read h y 2=some (.ptr owner) ∧
      Descent leaf (CheckedRun.atForm publicOps live .leaf) D live (PreparedCall D I.right.toFinset) cap h
        ⟨.leaf I.right,time,units⟩ p owner y x.addr dir s I loc := by
  obtain ⟨reg,l,r,A,B,es,out,eq,ready,stored,thread,pts,bases,fields,away⟩ := init.rows
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (show p∈out.map Cell.point by rw [pts,←init.right];exact mem)
  obtain ⟨x,hx,pt,bottom,own,below⟩ := fields v hv
  obtain ⟨j,link⟩ := init.slots x hx
  have leaf_eq := Word.ptr.inj (Option.some.inj (below.symm.trans link.leaf))
  subst j
  refine ⟨x,v.addr,link,pt,own,?_⟩
  have member := points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp mem))
  obtain ⟨e,he,_,addr⟩ := ready.item member
  have en : loc.locate v.point=e.addr := by rw [eq,←addr]
  have handle : FingerTree.Code.read h x.addr 3=some (.ptr (loc.locate v.point)) := pt ▸ link.handle
  have parent : FingerTree.Code.read h (loc.locate v.point) 8=some (.ptr dir) := by
    rw [en];exact (ready.refs e he).2.2.1
  have notIn : loc.locate v.point∉owner::out.map Cell.addr := by
    rw [en];exact (away _ (List.mem_append_right _ (List.mem_map_of_mem he))).1
  have index : FingerTree.Code.read h v.base 6=some (.ptr v.addr) := by
    rw [bases _ hv,←pt];exact link.index
  have canonical : out.map Cell.point=UpperChain (out.map Cell.point).toFinset := by rw [pts];exact ready.legal.2
  have frame (k) (keep : ∀i∉owner::out.map Cell.addr,∀f,FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
      PreparedCall D I.right.toFinset (unwound k x.addr v.addr) dir s I loc := by
    have original : Stored D dir l r A B I (locate es) h := by rw [←eq];exact stored
    have hx' : HasPayload h x := by
      exact Chain.hasPayload parentChain hx
    have updated := after_splice ready original thread (fun i hi => (away _ hi).1)
      (fun hi => (away _ hi).2 (List.mem_map_of_mem hx)) hx' hv keep
    rw [←eq] at updated
    refine ⟨init.paired.1,l,r,A,B,updated.1,?_⟩
    intro q hq no
    exact False.elim (no (ready.legal.2 ▸ List.mem_toFinset.mp hq))
  obtain ⟨before,after,rfl⟩ := List.append_of_mem hv
  have call := leaf_descent publicOps live D (PreparedCall D I.right.toFinset) cap h before after v
    time units owner x.addr dir s I loc thread canonical (bases _ hv) index bottom link.parent handle parent notIn frame
  rw [pts] at call
  exact call

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
