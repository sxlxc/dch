module

public import DCH.JoinDelete.ExtractorAscent
import Mathlib.Tactic

/-! After a successful extractor rebuild, the next deletion starts at the stable base, splices the point out of the extracted leaf and performs the first parent call. The returned names and potential refer to this one execution. -/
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

theorem first_from_rebuild {rep_ outer z} (live : Point → Bool) (left : PhysicalStep Cache)
    (reb : Rebuilt (Placed D outer owner) publicOps D rep_ a X parent owner outer m.heap z)
    (hit : p∈UpperChain z.store) (base : m.reg 0=.ptr (D.base p)) :
    let delta := newlyVisible z.store (z.store.erase p)
    ∃(n : Mem) (sibling : Node Cache) (xs : List Point) (cm : Cache) (tab : LocatorTable)
      (dir : ℕ) (t : TraversalState Cache) (ans : CallResult Cache) (next : LocatorTable) (cost : ℕ),
      z.tree=.fork sibling (.leaf xs) cm tab ∧
      firstErase.Runs m n cost (m.size+3*z.store.card) ∧
      PathRun publicOps left (CheckedRun.atForm publicOps live .leaf) z p
        ⟨.fork sibling t.tree ans.state next,z.mergerTime+ans.time,
          z.mergerUnits+1+(1+ans.output.length)⟩ delta ∧
      t.store=xs.toFinset.erase p ∧
      Transfer D n.heap delta (n.reg 0) next (fun k =>
        Paired D dir k ans.state (inputsAt true t.store sibling.store) next) ∧
      Paired D dir n.heap ans.state (inputsAt true t.store sibling.store) next ∧
      (∃u v : Local,v.heap=n.heap ∧ Response Zig.algorithm D dir u v cm
        (inputsAt true xs.toFinset sibling.store) tab true p [] ans next) ∧
      ans.output=delta.map next.locate ∧
      cost+credit_ ans.state≤credit_ cm+(billed_+2056)*(1+delta.length) := by
  obtain ⟨b,ans,dir,l,r,A,B,es,bound,out,eq,sep,mounted,_,_,_,_,parentChain,_⟩ := reb.layout
  let V := area_
  let xs := UpperChain V
  have source : xs.toFinset=V := by
    unfold xs V
    rw [upperChain_vertices,upperChain_toFinset]
  have name : inputsAt false b.store V=inputsAt true xs.toFinset b.tree.store := by
    rw [source];rfl
  have ordered : xs=UpperChain xs.toFinset := by rw [source]
  rw [name] at mounted
  have local_ : p∈(inputsAt true xs.toFinset b.tree.store).visible := by
    rw [inputsAt_visible,Finset.union_comm]
    rw [eq] at hit
    exact hit
  have dis : Disjoint xs.toFinset b.tree.store := by rw [source];exact sep.symm
  obtain ⟨n,t,result,next,cost,run,path,rest⟩ := mounted.upward (live:=live) (left:=left)
    (time:=z.mergerTime) (units:=z.mergerUnits) parentChain.cells ordered dis local_ base
  have restored : TraversalState.mk (.fork b.tree (.leaf xs) ans.state
    ⟨locate es,publicOps.read ans.state⟩) z.mergerTime z.mergerUnits=z := by rw [eq]
  rw [restored] at path rest
  have card : z.store.card=b.tree.store.card+xs.toFinset.card := by
    conv_lhs => rw [←restored]
    exact Finset.card_union_of_disjoint dis.symm
  exact ⟨n,b.tree,xs,ans.state,_,dir,t,result,next,cost,congrArg TraversalState.tree eq,
    run.mono le_rfl (by omega),path,rest⟩

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
