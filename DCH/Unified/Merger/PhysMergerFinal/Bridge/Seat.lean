module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Ready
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

variable {pool : Finset Point} {item : Event}

structure Seating (item : Event) (F : Fence) : Prop where
  left : item.row 0 = .ptr F.l
  right : item.row 1 = .ptr F.r
  sep : item.row 2 = .ptr item.query.sep
  ul : item.row 4 = .nil
  uh : item.row 5 = .nil
  vl : item.row 6 = .nil
  vh : item.row 7 = .nil
  first : item.row 8 = .ptr F.l
  last : item.row 9 = .ptr F.r

theorem seat (live : F.live g) (shape : Seating item F)
    (stop : before l = .ptr F.l) (first : after r = .ptr F.r)
    (west : Tagged (F.cut g) l a) (east : Tagged (F.cut g) r c)
    (sep : SymSepRow g item.query.sep item.query.z)
    (different : ∀ v ∈ l, ∀ u ∈ r, v.node ≠ u.node)
    (lo : ∀ v ∈ l, item.query.sep ≠ v.node) (hi : ∀ v ∈ r, item.query.sep ≠ v.node)
    (pl : InPool l pool) (pr : InPool r pool) (pz : ∀ v ∈ item.query.z.points, v ∈ activePool pool)
    (good : ∀ᶠ τ in levels, Feasible (ask l r a c item.query.z item.query.sep) τ) :
    let e := retarget item (ask l r a c item.query.z item.query.sep)
    (∃ base, Schedule.Valid base pool [] e) ∧ Nonempty (Clipped g e) := by
  have left : atAddr (l.map Loc.node) (l.length-1) = F.l ∧ item.query.sep ≠ F.l := by
    cases l using List.reverseRecOn with
    | nil => contradiction
    | append_singleton l v =>
      rw [before,List.getLast?_concat] at stop
      have eq := Word.ptr.inj stop
      exact ⟨by simp [atAddr,←eq],eq ▸ lo v (by simp)⟩
  have right : atAddr (r.map Loc.node) 0 = F.r ∧ item.query.sep ≠ F.r := by
    cases r with
    | nil => contradiction
    | cons v r =>
      have eq := Word.ptr.inj first
      exact ⟨eq,eq ▸ hi v (by simp)⟩
  have new := move_sep sep (F.free left.2 right.2) (preserve_cut live)
  obtain ⟨base,regs,ready⟩ := prepared west east new different lo hi pl pr pz good
  refine ⟨⟨base,⟨regs,ready⟩,?_,shape.sep,?_,?_,?_,?_⟩,
    ⟨F,live,shape.first,shape.last,_,_,west,east,new⟩⟩
  · change (item.row 0,item.row 1) = (Word.ptr (atAddr (l.map Loc.node) (l.length-1)),Word.ptr (atAddr (r.map Loc.node) 0))
    rw [left.1,right.1,shape.left,shape.right]
  · exact shape.ul
  · simpa [retarget,ask,PtrWindow.ofWindow,model] using shape.uh
  · exact shape.vl
  · simpa [retarget,ask,PtrWindow.ofWindow,model] using shape.vh

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
