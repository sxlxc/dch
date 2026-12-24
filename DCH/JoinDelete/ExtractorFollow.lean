module

public import DCH.JoinDelete.ExtractorFlush
import Mathlib.Tactic

/-! The deletion request can be chosen after CheckExtractor returns. Only the public argument register is loaded for the next call. -/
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

variable {Q : Routine 16 9} {step : PhysicalStep Cache} {live : Point → Bool} {send : Bool}
  {m : Mem} {a : TraversalState Cache} {X : List Point} {parent node owner limit : ℕ}
  {pivot : Cell} {ps : List Point}

local notation "site_" => RebuildSite Q step live D send m a X parent node owner pivot ps limit
local notation "area_" => (vertexFinset (a.store∪X.toFinset))
local notation "promoted_" => (vertexFinset a.store∩area_)
local notation "atStart" => (loaded m node owner a.store X.toFinset)

theorem rebuild_and_delete (site : site_) (cacheState : Cache) (table : LocatorTable) (f : Form)
    (source : m.reg 12=.ptr parent) (size : m.size≤limit) (counts : Counts m.heap parent node owner a.store X.toFinset)
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆vertexFinset (a.store∪X.toFinset)) (need : needsExtraction a.store X.toFinset)
    (children : ∀k b,site.rep k b → LowerTree D live parent owner k b.store)
    (absent : pivot.point∉a.store∪X.toFinset) :
    let u : TraversalState Cache := ⟨.fork a.tree (.leaf X) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(operation Q).Runs m n (ForkPath.clock z-ForkPath.clock u) limit ∧ ForkPath.clock u≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true f .leaf) step u z ∧ Rebuilt (Placed D site.outer owner) publicOps D site.rep a X parent owner site.outer n.heap z ∧
      Origin D parent owner site.outer site.rep n.heap z ∧
      (send=true → Packet D n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached D n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent ∧
      ∀ (p : Point), p∈UpperChain z.store → (∀q∈newlyVisible z.store (z.store.erase p),live q=true) →
        ∀ (take : Bool) (E : Routine 16 9),
          Flushed site.rep D live step parent owner site.outer (n.put 0 (.ptr (D.base p))) z p take E := by
  obtain ⟨n,z,run,mon,check,reb,built,packet,slot,dead,root⟩ :=
    run_origin site cacheState table f source size counts old vis need absent
  refine ⟨n,z,run,mon,check,reb,built,packet,slot,dead,root,?_⟩
  intro p hit alive take E
  have count : FingerTree.Code.read n.heap owner 2=some (.scalar site.outer.length) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,posted,_⟩ := reb.layout
    exact posted.count_
  exact Origin.flushed (m:=n.put 0 (.ptr (D.base p))) take built children count hit (by simp [Store.put]) alive

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
