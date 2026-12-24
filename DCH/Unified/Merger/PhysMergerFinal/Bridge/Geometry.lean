module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedReplace
public import DCH.Unified.Merger.DisjointCoreBack.LocalLoop
public import DCH.Unified.Merger.PhysMergerImpl.LocalSearch
public import DCH.Unified.Merger.DisjointCoreFront.ShadowRays
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Filter MergerBands
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {h : Heap} {i j : ℕ} {d : Bool} {τ : PerturbCmp.Params}
open Set
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreBack LocalSearch
open MergerReplace.Search (model atAddr)
variable {A : Inputs} {g : Heap} {e : Point} {vs rest l r : List Loc}
  {F : Fence} {links : Links} {v : Loc} {y : Word}

open SymbolicBridgeSearch
open MergerReplace.Search (node)
open GuardWindowBridge Schedule
variable {S T : Finset Point} {L R : List Loc} {a c : Links} {Z : SymSep}

def vals (vs : List Loc) (τ : PerturbCmp.Params) := vs.map (Loc.eval τ)

theorem piece (chain : ChainAt vs τ S) (part : l.Sublist vs) :
    BaseChain (vals l τ).toFinset (vals l τ) := by
  have sub : (vals l τ).Sublist (UpperChain S) := by
    rw [←chain.order];exact part.map _
  have inc : (↑(vals l τ).toFinset : Set Point) ⊆ ↑S := fun _ m =>
    upperVertices_subset _ (mem_upperChain.mp (sub.subset (List.mem_toFinset.mp m)))
  refine ⟨(upperChain_increasing S).sublist sub,fun p => ⟨fun m => ?_,fun m => ?_⟩,by simp⟩
  · exact upperVertex_persists (upperClosure_mono inc) (mem_upperChain.mp (sub.subset m))
      (List.mem_toFinset.mpr m)
  exact List.mem_toFinset.mp (upperVertices_subset _ m)

theorem align (base : BaseChain (vals l τ).toFinset (vals l τ)) :
    (model (l.map Loc.point)).MatchesAt τ base.search := by
  have len : (vals l τ).length = l.length := List.length_map _
  have at_ (i) (hi : i < l.length) :
      (vals l τ)[i]? = some ((node (l.map Loc.point) i).eval τ) := by
    simp [vals,node,hi,Loc.eval]
  refine ⟨by simp [BaseChain.search,model,len],?_⟩
  intro i hi
  have h : i < l.length := by simpa [model] using hi
  simp only [BaseChain.search,links,List.getLast?_take,List.head?_drop,
    model,SymNeighbors.eval,at_ i h,Option.getD_some,len,List.length_map]
  congr 1
  · by_cases z : i = 0
    · simp [z]
    simp [z,at_ (i-1) (by omega)]
  by_cases e : i+1 = l.length
  · simp [e,List.getElem?_eq_none (show (vals l τ).length ≤ l.length by omega)]
  simp [e,at_ (i+1) (by omega)]

def ask (l r : List Loc) (a c : Links) (Z : SymSep) (i : ℕ) : Update.Query :=
  ⟨model (l.map Loc.point),model (r.map Loc.point),Z,(fun d => if d then c else a),
   atAddr (l.map Loc.node),atAddr (r.map Loc.node),i,⟨⟨0,l.length-1,l.length⟩,⟨0,0,r.length⟩⟩⟩

def Feasible (qry : Update.Query) (τ : PerturbCmp.Params) :=
  ∃ (U V : Finset Point) (a : SearchChain U) (b : SearchChain V),
    qry.A.MatchesAt τ a ∧ qry.B.MatchesAt τ b ∧
    (∀ x ∈ U, x.1 < qry.z.evalX τ) ∧ (∀ x ∈ V, qry.z.evalX τ < x.1) ∧
    qry.z.denomNeZero τ ∧ ∃ i j slope,
      BridgeContacts U V (a.node i).point (b.node j).point slope ∧
      qry.start.Valid qry.A.length qry.B.length i j

theorem feasible (left : BaseChain (vals l τ).toFinset (vals l τ))
    (right : BaseChain (vals r τ).toFinset (vals r τ))
    (nl : l ≠ []) (nr : r ≠ [])
    (lo : ∀ v ∈ l, (v.eval τ).1 < Z.evalX τ)
    (hi : ∀ v ∈ r, Z.evalX τ < (v.eval τ).1)
    (den : Z.denomNeZero τ) : Feasible (ask l r a c Z i) τ := by
  have u : (vals l τ).toFinset.Nonempty := by
    obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil l nl
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Loc.eval τ) m)⟩
  have v : (vals r τ).toFinset.Nonempty := by
    obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil r nr
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Loc.eval τ) m)⟩
  have west : ∀ x ∈ (vals l τ).toFinset, x.1 < Z.evalX τ := by simpa [vals] using lo
  have east : ∀ x ∈ (vals r τ).toFinset, Z.evalX τ < x.1 := by simpa [vals] using hi
  obtain ⟨x,y,t,hit⟩ := exists_separated_bridge u v (fun x m y n => (west _ m).trans (east _ n))
  obtain ⟨j,hj,ej⟩ := left.search.all x ((left.vertices x).mp ((left.inputs x).mpr hit.mem_left))
  obtain ⟨k,hk,ek⟩ := right.search.all y ((right.vertices y).mp ((right.inputs y).mpr hit.mem_right))
  refine ⟨_,_,left.search,right.search,align left,align right,west,east,den,j,k,t,?_,?_⟩
  · rwa [ej,ek]
  simp only [BaseChain.search,vals,List.length_map] at hj hk
  simp [ask,model,SearchPosition.Valid,Window.Inside]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
