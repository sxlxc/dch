module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Geometry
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

def Preserves (h g : Heap) := ∀ i p, TaggedPointRow h i p → TaggedPointRow g i p

theorem move_sep (sep : SymSepRow h i Z) (same : g.lookup i = h.lookup i) (keep : Preserves h g) :
    SymSepRow g i Z := by
  cases Z with
  | point =>
    obtain ⟨v,rd,e,t,u⟩ := sep
    exact ⟨v,same.trans rd,e,t,keep _ _ u⟩
  | meet =>
    obtain ⟨v,rd,e,s,t,u,w,p,q,r,z⟩ := sep
    exact ⟨v,same.trans rd,e,s,t,u,w,keep _ _ p,keep _ _ q,keep _ _ r,keep _ _ z⟩

theorem preserve_cut (ok : F.live h) : Preserves h (F.cut h) := by
  rintro i p ⟨v,rd,a,b,c⟩
  by_cases e : i = F.r
  · subst i
    cases Option.some.inj (ok.2.symm.trans rd)
    exact ⟨_,Finmap.lookup_insert _,a,b,c⟩
  by_cases d : i = F.l
  · subst i
    cases Option.some.inj (ok.1.symm.trans rd)
    refine ⟨Function.update F.a 4 .nil,?_,a,b,c⟩
    rw [Fence.cut,Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert]
  exact ⟨_,(F.free d e).trans rd,a,b,c⟩

def reset (h : Heap) (l : List Loc) :=
  eraseField7 h (atAddr (l.map Loc.node)) (model (l.map Loc.point)).length

theorem reset_free (off : ∀ v ∈ l, i ≠ v.node) : (reset h l).lookup i = h.lookup i := by
  apply eraseField7_frame
  intro hit
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hit
  have m : j < l.length := by simpa [model] using hj
  apply off _ (List.getElem_mem m)
  exact eq.symm.trans (at_node m)

theorem reset_points (tag : Tagged h l a) : Preserves h (reset h l) := by
  rintro i p ⟨v,rd,c,b,t⟩
  by_cases off : ∀ u ∈ l, i ≠ u.node
  · exact ⟨_,(reset_free off).trans rd,c,b,t⟩
  push Not at off
  obtain ⟨u,mu,rfl⟩ := off
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mu
  have m : j < (model (l.map Loc.point)).length := by simpa [model] using hj
  have old := tag.nodeRow j m
  have new := tag.erase7.nodeRow j m
  rw [at_node hj] at old new
  rw [Option.some.inj (rd.symm.trans old)] at c b t
  exact ⟨_,new,c,b,t⟩

theorem project (west : Tagged h l a) (east : Tagged h r c)
    (sep : SymSepRow h i Z)
    (different : ∀ v ∈ l, ∀ u ∈ r, v.node ≠ u.node)
    (lo : ∀ v ∈ l, i ≠ v.node) (hi : ∀ v ∈ r, i ≠ v.node) :
    let qry := ask l r a c Z i
    ∃ g : Heap, PtrChainStored g qry.a qry.A (qry.jump false) ∧
      PtrChainStored g qry.b qry.B (qry.jump true) ∧ SymSepRow g qry.sep qry.z := by
  have east' : Tagged (reset h l) r c := by
    refine ⟨east.toLayout,?_⟩
    intro j hj
    have m : j < r.length := by simpa [SymChain.length,model] using hj
    rw [reset_free]
    · exact east.nodeRow j hj
    intro u mu
    rw [at_node m]
    exact (different _ mu _ (List.getElem_mem m)).symm
  have mid := move_sep sep (reset_free (h:=h) lo) (reset_points west)
  refine ⟨reset (reset h l) r,⟨west.toLayout,?_⟩,east'.erase7,
    move_sep mid (reset_free hi) (reset_points east')⟩
  intro j hj
  have m : j < l.length := by simpa [ask,model] using hj
  rw [reset_free]
  · exact west.erase7.nodeRow j hj
  intro u mu
  change atAddr (l.map Loc.node) _ ≠ _
  rw [at_node m]
  exact different _ (List.getElem_mem m) _ mu

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
