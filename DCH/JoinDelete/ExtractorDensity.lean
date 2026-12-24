module

public import DCH.JoinDelete.ExtractorDecision
import Mathlib.Tactic

/-! Recover the actual left header from the lower representation. Invoke the next density check after a live deletion, including all allocations and the cost of the branch. -/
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

/-- Fields in the lower representation that remain meaningful while the
extracted leaf and the top merger are being replaced. -/
structure ChildHeader (root child owner : ℕ) (outer : List Cell) (h : Storage) (S : Finset Point) : Prop where
  left : FingerTree.Code.read h root 3=some (.ptr child)
  right : FingerTree.Code.read h root 4=some (.ptr owner)
  count : FingerTree.Code.read h child 2=some (.scalar (UpperChain S).length)
  different : child≠root
  distinct : child≠owner
  directory : ∀c∈outer,FingerTree.Code.read h child 0≠some (.ptr c.base)

theorem header_after {z : TraversalState Cache} (site : site_)
    (reb : Rebuilt (Placed D site.outer owner) publicOps D site.rep a X parent owner site.outer h z)
    (saved : ∀k b,site.rep k b → ChildHeader parent node owner site.outer k b.store) :
    ∃sib ys cm tab,z.tree=.fork sib (.leaf ys) cm tab ∧ Header site.rep h parent owner node sib.store := by
  obtain ⟨b,ans,dir,l,r,A,B,es,bound,out,eq,sep,ready,_,_,_,_,_,_,_,
    k,low,after,lower,changes,fields,_⟩ := reb.layout
  have pre := saved _ _ after
  obtain ⟨inner,thread,_,outer,_⟩ := site.results k b after
  obtain ⟨row,lk,n⟩ := fetch pre.count
  refine ⟨b.tree,UpperChain area_,ans.state,⟨locate es,publicOps.read ans.state⟩,congrArg TraversalState.tree eq,
    (fields 3 (by decide)).trans pre.left,(fields 4 (by decide)).trans pre.right,?_,
    fun _ _ state => Finmap.mem_of_lookup_eq_some (fetch (saved _ _ state).count).choose_spec.1,
    pre.different,pre.distinct⟩
  have away : ExtractorInstall.Away node site.outer low := by
    intro c hc
    obtain ⟨edge,data⟩ := Chain.hasPayload outer.cells hc
    have no := pre.directory c hc
    refine ⟨fun same => no (same.symm ▸ edge),?_,fun e => no ((lower _ hc).leaf node e).1.1⟩
    intro same
    obtain ⟨old,found,_,y⟩ := data
    have pointer := thread.forward.1
    rw [same] at pointer
    cases inner <;> simp [FingerTree.Code.read,found,y,nextAt] at pointer
  have keep := changes.rows node pre.different pre.distinct away row lk
  simpa only [FingerTree.Code.read,keep,Option.map_some,TraversalState.store] using
    (congrArg some n)

theorem next_check (site : site_) (cacheState : Cache) (table : LocatorTable) (f : Form)
    (source : m.reg 12=.ptr parent) (size : m.size≤limit) (counts : Counts m.heap parent node owner a.store X.toFinset)
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆vertexFinset (a.store∪X.toFinset)) (need : needsExtraction a.store X.toFinset)
    (children : ∀k b,site.rep k b → LowerTree D live parent owner k b.store)
    (saved : ∀k b,site.rep k b → ChildHeader parent node owner site.outer k b.store)
    (absent : pivot.point∉a.store∪X.toFinset) :
    let u : TraversalState Cache := ⟨.fork a.tree (.leaf X) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(operation Q).Runs m n (ForkPath.clock z-ForkPath.clock u) limit ∧ ForkPath.clock u≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true f .leaf) step u z ∧ Rebuilt (Placed D site.outer owner) publicOps D site.rep a X parent owner site.outer n.heap z ∧
      Origin D parent owner site.outer site.rep n.heap z ∧
      (send=true → Packet D n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached D n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent ∧
      ∃sib ys cm tab,z.tree=.fork sib (.leaf ys) cm tab ∧
      ∀ (p : Point), p∈UpperChain z.store → (∀q∈newlyVisible z.store (z.store.erase p),live q=true) →
        ∀ (take : Bool) (E : Routine 16 9),
          Decision D live step parent owner node site.outer (n.put 0 (.ptr (D.base p))) z sib ys cm tab p take E := by
  obtain ⟨n,z,run,mon,check,reb,built,packet,slot,dead,root,visit⟩ :=
    rebuild_and_delete site cacheState table f source size counts old vis need children absent
  obtain ⟨sib,ys,cm,tab,tree,head_⟩ := header_after site reb saved
  exact ⟨n,z,run,mon,check,reb,built,packet,slot,dead,root,sib,ys,cm,tab,tree,
    fun p hit living take E => (visit p hit living take E).decision tree head_⟩

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
