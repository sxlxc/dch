module
public import DCH.Unified.Merger.PhysMergerStep.Alignment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Opening SideQueue CutList RetireQueue SearchBounds
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

structure PatchRows (lane : List Loc) (lo hi : Loc) (flip b : Bool) (xs : List Point) where
  pre : List Loc
  west : Loc
  fresh : List Loc
  east : Loc
  post : List Loc
  cut : lane = pre ++ west :: (fresh ++ east :: post)
  low : west.point = lo.point
  newPoints : fresh.map Loc.point = packet flip b xs
  high : east.point = hi.point

namespace PatchRows
variable {lane : List Loc} (patch : PatchRows lane lo hi flip b xs)

def rows : List Loc := patch.west :: (patch.fresh ++ [patch.east])

theorem contiguous : lane = patch.pre ++ patch.rows ++ patch.post := by
  simp [rows,patch.cut]

theorem length : patch.rows.length = 2 + xs.length := by
  have len := congrArg List.length patch.newPoints
  simp only [packet,List.length_map] at len
  simp only [rows,List.length_cons,List.length_append,List.length_nil];omega

theorem eval {τ : Params} {view : SpliceView}
    (left : view.leftEnd = some (lo.eval τ)) (right : view.rightEnd = some (hi.eval τ))
    (eq : view.fresh = (packet flip b xs).map (TaggedPoint.eval τ)) :
    patch.rows.map (Loc.eval τ) = view.patch := by
  have pts : patch.fresh.map (Loc.eval τ) = view.fresh := by
    rw [eq,←patch.newPoints,List.map_map];rfl
  simp only [rows,List.map_cons,List.map_append,List.map_nil,pts,SpliceView.patch,left,right]
  simp [Loc.eval,patch.low,patch.high]

end PatchRows

theorem lane_patch (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone) :
    Nonempty (PatchRows (data.lane b) lo hi flip b xs) := by
  obtain ⟨pre,post,vs,_,pts,_,src,_⟩ := out.edit.edit.routed.names.edit
  have shape := (out.paths b).1.trans src.symm
  simp only [List.map_append,List.map_cons,List.append_assoc,
    List.singleton_append,pts] at shape
  obtain ⟨before,tail,cut,_,rem⟩ := List.map_eq_append_iff.mp shape
  obtain ⟨west,rest,rfl,l,rem⟩ := List.map_eq_cons_iff.mp rem
  obtain ⟨mid,last,rfl,eq,rem⟩ := List.map_eq_append_iff.mp rem
  obtain ⟨east,after_,rfl,h,_⟩ := List.map_eq_cons_iff.mp rem
  exact ⟨before,west,mid,east,after_,cut,l,eq,h⟩

theorem patch_live (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    (patch : PatchRows (data.lane b) lo hi flip b xs) :
    ∀ z ∈ patch.rows, (∃ row, t.heap.lookup z.cache = some row ∧ row 6 = .ptr z.addr) ∧
      (∃ row, t.heap.lookup z.node = some row ∧ row 7 = .ptr z.addr) ∧
      ∃ rec_, IndexedLoc t.heap z rec_ := by
  intro z hit
  exact out.locators b z (by rw [patch.contiguous];simp [hit])

end DCH.Unified.Merger.PhysMergerStep
