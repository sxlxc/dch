module

public import DCH.JoinDelete.ExtractorSettled
import Mathlib.Tactic

/-! The first deletion paid by a rebuilt extractor. Start at the public point base and compute the report of the entire current subtree, including points previously hidden in the other child. -/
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

private theorem change {S : Finset Point} (old : Disjoint S area_)
    (hit : p∈UpperChain (S∪area_)) (present : p∈area_) :
    (inputsAt false S area_).replace true p []=inputsAt false S ((area_).erase p) ∧
    S∪(area_).erase p=(S∪area_).erase p := by
  let V := area_
  have del : Removal (fun _ => true) V (V.erase p) p :=
    ⟨Finset.erase_subset ..,by simp,fun _ h ne _ => Finset.mem_erase.mpr ⟨ne,h⟩⟩
  have empty : newlyVisible V (V.erase p)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq yes
    apply of_decide_eq_true yes
    rw [show UpperChain V=UpperChain (a.store∪X.toFinset) from upperChain_vertices _]
    exact mem_upperChain.mpr (mem_vertexFinset.mp (del.subset (upperVertices_subset _ (mem_upperChain.mp hq))))
  obtain ⟨_,eq⟩ := del.legal_call true (R:=S) (by rw [Finset.union_comm];exact hit) present
  rw [empty] at eq
  refine ⟨eq,?_⟩
  have away : p∉S := Finset.disjoint_right.mp old present
  ext q
  by_cases same : q=p
  · simp [same,away]
  · simp [same]

theorem following {rep_ outer z}
    (reb : Rebuilt (Placed D outer owner) publicOps D rep_ a X parent owner outer u.heap z)
    (hit : p∈UpperChain z.store) (base : u.reg 0=.ptr (D.base p)) :
    ∃b cm tab dir t ans next,
      let I := inputsAt false (Node.store (σ:=Cache) b) area_
      z.tree=.fork b (.leaf (UpperChain area_)) cm tab ∧
      Response (fun _ => erase) D dir u t cm I tab true p [] ans next ∧
      (I.replace true p []).visible=UpperChain (z.store.erase p) ∧
      ans.output=(newlyVisible z.store (z.store.erase p)).map next.locate ∧
      ans.time+credit_ ans.state≤credit_ cm+billed_*(1+(newlyVisible z.store (z.store.erase p)).length) := by
  obtain ⟨b,ans,dir,l,r,A,B,es,bound,out,eq,sep,mounted,rest⟩ := reb.layout
  let I := inputsAt false b.store area_
  have store : z.store=b.store∪area_ := by
    rw [eq]
    simp [TraversalState.store,Node.store]
  have before : I.visible=UpperChain z.store := (inputsAt_visible ..).trans (congrArg UpperChain store.symm)
  have vis : p∈I.visible := before ▸ hit
  obtain ⟨t,result,next,edit⟩ := mounted.remove vis base
  have here : p∈area_ := by
    have located : p∈I.right := by rw [←show I.visible=I.right from mounted.right];exact vis
    exact upperVertices_subset _ (mem_upperChain.mp located)
  obtain ⟨updated,union_⟩ := change (a:=a) (X:=X) sep (store ▸ hit) here
  have after : (I.replace true p []).visible=UpperChain (z.store.erase p) := by
    unfold I
    rw [updated,inputsAt_visible,union_,store]
  have report : I.report (I.replace true p [])=newlyVisible z.store (z.store.erase p) := by
    unfold Inputs.report newlyVisible
    rw [before,after]
  refine ⟨b.tree,ans.state,_,dir,t,result,next,congrArg TraversalState.tree eq,edit,after,?_,?_⟩
  · rw [←report];exact edit.ordered
  · rw [←report];exact edit.work

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
