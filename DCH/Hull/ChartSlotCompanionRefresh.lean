module

public import DCH.Hull.ChartSlotCompanionReply
import Mathlib.Tactic

/-! Compile CheckExtractor, the arbitrary recursive deletion routine and the new cache publication together into one packed arena operation. -/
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


open HeapFrame
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift (Start Kept directory reg)
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
  (Packed pin native packed packed_runs packet detached)

variable {entry_ : Packed 16} {arena frame : Rows 6} {heap : Rows 9} {mate : ℕ → ℕ}
local notation "raw_" => native entry_ heap
local notation "site_" => RebuildSite Q step live D send raw_ a X parent node owner pivot ps limit


theorem packed_origin (start : Start entry_ arena frame heap mate) (site : site_)
    (cacheState : Cache) (table : LocatorTable) (f : Form)
    (source : entry_.reg (reg (pin (12 : Fin 16)))=.ptr parent)
    (size : (raw_).size≤limit) (counts : Counts (raw_).heap parent node owner a.store X.toFinset)
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆vertexFinset (a.store∪X.toFinset))
    (need : needsExtraction a.store X.toFinset) (absent : pivot.point∉a.store∪X.toFinset) :
    let w : TraversalState Cache := ⟨.fork a.tree (.leaf X) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z u k K next, ∃ (g : Names), ∃ J,
      let cost := ForkPath.clock z-ForkPath.clock w
      (packed (operation Q)).Runs entry_ u (13244*cost+2814) (entry_.size+88*cost+20) ∧
      Start u k frame K next ∧ Kept heap arena mate K k next ∧
      (operation Q).Runs raw_ n cost limit ∧ ForkPath.clock w≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true f .leaf) step w z ∧
      Rebuilt (Placed D site.outer owner) publicOps D site.rep a X parent owner site.outer n.heap z ∧
      Origin D parent owner site.outer site.rep n.heap z ∧
      Extends J K ∧ Embeds g ∅ n.heap J ∧ (∀i∈heap.keys,g i=i) ∧
      (∀i,u.reg (reg (pin i))=word g (n.reg i)) ∧
      (send=true → Packet (directory g D) K ps (u.reg (reg (pin (0 : Fin 16))))) ∧
      u.reg (reg (pin (2 : Fin 16)))=.ptr (g pivot.addr) ∧
      Detached (directory g D) K pivot.point (g pivot.addr) ∧
      u.reg (reg (pin (12 : Fin 16)))=.ptr parent := by
  obtain ⟨n,z,run,mon,check,reb,orig,out,addr,det,par⟩ :=
    run_origin site cacheState table f source size counts old vis need absent
  obtain ⟨u,k,K,next,g,J,sim,after,sub,image,held,ports,kept⟩ :=
    packed_runs (operation Q) start run
  refine ⟨n,z,u,k,K,next,g,J,sim,after,kept,run,mon,check,reb,orig,
    sub,image,held,ports,?_,?_,detached image sub det,?_⟩
  · intro yes
    rw [ports]
    exact packet image sub (out yes)
  · rw [ports,addr];rfl
  · have fixed := held _ (start.ready.2 (pin (12 : Fin 16)) parent source)
    rw [ports,par,word,fixed]

end Refresh
end Paper
end DCH.JoinDelete.Physical.ExtractorGate
