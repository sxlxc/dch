module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Mask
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

open PhysMergerImpl
open PhysMergerImpl.Link.Interval (startRegs)
variable {pool : Finset Point} {row : Row} {item : Event}

def InPool (l : List Loc) (pool : Finset Point) :=
  ∀ v ∈ l, v.point ∈ activePool pool

theorem points (ok : InPool l pool) : (model (l.map Loc.point)).pointsIn pool := by
  have inside (i) (m : i < l.length) :
      node (l.map Loc.point) i ∈ activePool pool := by
    simpa [node,m] using ok _ (List.getElem_mem m)
  intro i hi v mv
  have m : i < l.length := by simpa [model] using hi
  simp only [model,List.length_map,SymNeighbors.points,List.mem_append,List.mem_singleton] at mv
  rcases mv with (prev|rfl)|next
  · by_cases z : i = 0
    · simp [z] at prev
    simp [z] at prev
    subst v;exact inside _ (by omega)
  · exact inside _ m
  by_cases z : i+1 = l.length
  · simp [z] at next
  simp [z] at next
  subst v;exact inside _ (by omega)

def retarget (e : Event) (q : Update.Query) : Event := {e with query := q}

theorem prepared (west : Tagged h l a) (east : Tagged h r c)
    (sep : SymSepRow h i Z)
    (different : ∀ v ∈ l, ∀ u ∈ r, v.node ≠ u.node)
    (lo : ∀ v ∈ l, i ≠ v.node) (hi : ∀ v ∈ r, i ≠ v.node)
    (pl : InPool l pool) (pr : InPool r pool) (pz : ∀ v ∈ Z.points, v ∈ activePool pool)
    (good : ∀ᶠ τ in levels, Feasible (ask l r a c Z i) τ) :
    ∃ g regs, Repair.Ready (ask l r a c Z i) pool ⟨regs,g⟩ := by
  obtain ⟨g,s,t,y⟩ := project west east sep different lo hi
  refine ⟨g,startRegs (ask l r a c Z i) (fun _ => .nil),
    points pl,points pr,pz,s,t,y,?_,?_,?_,?_,?_,?_,?_,good⟩
  all_goals simp +decide [startRegs,rU,rV,rZ,rULo,rUHi,rVLo,rVHi]

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
