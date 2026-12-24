module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Divide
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

variable {k : ℕ}

theorem unique_index (nd : (vs.map Loc.node).Nodup)
    (a : (vs.map Loc.node)[i]? = some k) (b : (vs.map Loc.node)[j]? = some k) :
    i = j := by
  obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨_,eq'⟩ := List.getElem?_eq_some_iff.mp b
  exact nd.getElem_inj_iff.mp (eq.trans eq'.symm)

theorem Left.spec (m : Left vs l k) :
    ∃ i, (vs.map Loc.node)[i]? = some k ∧ vs.take (i+1) = l := by
  obtain ⟨t,rfl,stop⟩ := m
  cases l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l v =>
    rw [before,List.getLast?_concat] at stop
    have n : v.node = k := Word.ptr.inj stop
    refine ⟨l.length,by simp [n],?_⟩
    rw [← show (l ++ [v]).length = l.length + 1 by simp,List.take_left]

theorem Right.spec (m : Right vs r k) :
    ∃ i, (vs.map Loc.node)[i]? = some k ∧ vs.drop i = r := by
  obtain ⟨t,rfl,first⟩ := m
  cases r with
  | nil => contradiction
  | cons v r =>
    have n : v.node = k := Word.ptr.inj first
    exact ⟨t.length,by simp [n],List.drop_left⟩

theorem Left.unique (nd : (vs.map Loc.node).Nodup) (x : Left vs l k) (y : Left vs L k) :
    l = L := by
  obtain ⟨i,hi,rfl⟩ := x.spec
  obtain ⟨j,hj,rfl⟩ := y.spec
  rw [unique_index nd hi hj]

theorem Right.unique (nd : (vs.map Loc.node).Nodup) (x : Right vs r k) (y : Right vs R k) :
    r = R := by
  obtain ⟨i,hi,rfl⟩ := x.spec
  obtain ⟨j,hj,rfl⟩ := y.spec
  rw [unique_index nd hi hj]

theorem Left.mem (m : Left vs l k) : ∃ v ∈ vs, v.node = k := by
  obtain ⟨i,hi,_⟩ := m.spec
  exact List.mem_map.mp (List.mem_of_getElem? hi)

theorem Right.mem (m : Right vs r k) : ∃ v ∈ vs, v.node = k := by
  obtain ⟨i,hi,_⟩ := m.spec
  exact List.mem_map.mp (List.mem_of_getElem? hi)

theorem Left.sub (m : Left vs l k) : l.Sublist vs := by
  obtain ⟨_,rfl,_⟩ := m;exact List.sublist_append_left ..

theorem Right.sub (m : Right vs r k) : r.Sublist vs := by
  obtain ⟨_,rfl,_⟩ := m;exact List.sublist_append_right ..

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
