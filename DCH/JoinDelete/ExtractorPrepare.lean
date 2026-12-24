module

public import DCH.JoinDelete.ExtractorBuild
import Mathlib.Tactic

/-! After reclamation the left child receives the recursive moves.
The density inequality pays for fresh threads, bridge initialization,
and publication, including the visible vertices produced by deletion. -/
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
private theorem sizes {S X T : Finset Point} (old : Disjoint S X) (vis : X⊆vertexFinset (S∪X))
    (need : needsExtraction S X) (sub : T⊆S) (absent : Disjoint T (vertexFinset S∩vertexFinset (S∪X))) :
    let V := vertexFinset (S∪X)
    let P := vertexFinset S∩V
    Disjoint T V ∧ UpperChain (T∪V)=UpperChain (S∪X) ∧
      (vertexFinset T).card + V.card ≤3*P.card+(newlyVisible S T).length := by
  let V := vertexFinset (S∪X)
  let P := vertexFinset S ∩ V
  have split : X ∪ P=V := (extract_relocate S X old vis).2.1
  have dis : Disjoint T V := split ▸ Finset.disjoint_union_right.mpr ⟨old.mono_left sub,absent⟩
  have shr : T∪V⊆S∪X := Finset.union_subset (sub.trans Finset.subset_union_left)
    (fun _ hp => upperVertices_subset _ (mem_vertexFinset.mp hp))
  have clos := closure_eq_of_vertices_live shr (show V⊆T∪V from Finset.subset_union_right)
  have verts : vertexFinset (T∪V)=V := by ext p;simp only [V,mem_vertexFinset,upperVertices,clos]
  have charge := extractor_rebuild_charge S X T old vis need
  change (X∪P).card+(vertexFinset T).card<3*P.card+(vertexFinset T \ (vertexFinset S \ P)).card at charge
  have diff : vertexFinset T \ (vertexFinset S \ P)=vertexFinset T \ vertexFinset S := by
    ext q
    have no : q∈vertexFinset T → q∉P := fun hp => Finset.disjoint_left.mp absent (upperVertices_subset _ (mem_vertexFinset.mp hp))
    simp only [Finset.mem_sdiff];tauto
  rw [split,diff,←newlyVisible_length] at charge
  exact ⟨dis,by unfold UpperChain;rw [verts],by dsimp only [P,V] at charge;omega⟩


def prepare (Q : Routine 16 9) : Routine 16 9 := .seq 0 (prepareRenew.code 0)
  (.seq 0 Reclaim.owned (.seq 0 (ExtractorMove.programFull Q) build))

theorem prepare_runs (site : site_) (arg : m.reg 12=.ptr parent) (size : m.size≤limit)
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆area_) (need : needsExtraction a.store X.toFinset) :
    ∃ (w : Mem) (b : TraversalState Cache) (k : Mem), ∃ kept dir l r left right out entries ans,
      (prepare Q).Runs atStart w (601*(promoted_).card+163*(newlyVisible a.store b.store).length+
        247+(clock b-clock a)) limit ∧
      clock a≤clock b ∧ MoveRun step a (extractList a.store X.toFinset) b ∧ Disjoint b.store area_ ∧
      UpperChain (b.store∪area_)=UpperChain (a.store∪X.toFinset) ∧ site.rep k.heap b ∧
      Made k w D (inputsAt false b.store area_) kept dir l r left right out entries ans ∧
      w.reg 11=.ptr owner ∧ w.reg 15=head site.outer := by
  let s := atStart
  let v := armed s parent node owner site.oldDir site.outer
  have root : s.reg 12=.ptr parent := by simpa [s,loaded,Store.put,Function.update] using arg
  have childArg : s.reg 3=.ptr node := by simp [s,loaded,Store.put,Function.update]
  have ownerArg : s.reg 4=.ptr owner := by simp [s,loaded,Store.put,Function.update]
  have outerHead : FingerTree.Code.read s.heap parent 1=some (head site.outer) := site.first
  obtain ⟨row,lk,first⟩ := fetch outerHead
  have directory : FingerTree.Code.read s.heap parent 0=some (.ptr site.oldDir) := site.directory
  have old_ := by simpa [FingerTree.Code.read,lk] using directory
  have init : prepareRenew.exec s=some v := by
    simp [prepareRenew,BridgeCode.ops,BridgeCode.Script.exec,BridgeCode.Atom.exec,Assignment.eval,
      root,childArg,ownerArg,lk,first,old_,v,armed,setField,Store.put,Function.update]
  obtain ⟨unique,count⟩ := Reclaim.operand_bounds old vis need site.cache
  obtain ⟨w,clear_,heap,freed,_,cur,extNode,inner,_⟩ := Reclaim.owned_runs v site.cache unique
  have sz : v.size=m.size := congrArg Finset.card (set_keys ..)
  obtain ⟨st,vw,space⟩ := site.pre
  obtain ⟨k,b,move,mon,used,ok,view,own,childNode,_,hd,batch,shr,absent⟩ :=
    ExtractorMove.programFull_runs site.child w a (heap ▸ st) (heap ▸ vw) (by omega)
      site.points old vis need cur extNode inner
  obtain ⟨xs,th,atChild,outerTh,bases,owns⟩ := site.results k.heap b ok
  have nonempty : site.outer≠[] := by
    intro empty
    have eq := congrArg List.length site.points
    simp only [empty,List.map_nil,List.length_nil,chain_length] at eq
    unfold needsExtraction at need;omega
  obtain ⟨c,cs,front⟩ := List.exists_cons_of_ne_nil nonempty
  have atOuter : JoinVisibility.HullList D k.heap area_ site.outer :=
    ⟨view.chain,site.points.trans (upperChain_vertices _).symm,bases⟩
  obtain ⟨n,kept,dir,l,r,left,right,out,entries,ans,made,full⟩ :=
    build_runs k D xs site.outer th outerTh atChild atOuter front (owns c (front ▸ List.mem_cons_self)) childNode hd
  obtain ⟨sep,equal,within⟩ := sizes old vis need shr absent
  have lengthL : xs.length=(vertexFinset b.store).card := by simpa [chain_length] using congrArg List.length atChild.points
  have lengthR : site.outer.length= (area_).card := by simpa [chain_length] using congrArg List.length site.points
  have go := Routine.seq_runs 0 (prepareRenew.sound 0 init).1 (Routine.seq_runs 0 clear_ (Routine.seq_runs 0 move made))

  have room := site.room _ _ ok
  refine ⟨n,b,k,kept,dir,l,r,left,right,out,entries,ans,go.mono ?_ ?_,mon,batch,sep,equal,ok,
    full,full.owner.trans own,full.outer.trans hd⟩
  · change 10+1+(12*(site.A.length+site.B.length)+49+1+((40+2*24)*_+9+(clock b-clock a)+1+
      (163*(xs.length+site.outer.length)+176)))≤_
    omega
  · have initSize : s.size=m.size := rfl
    omega

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
