module
public import DCH.Unified.Merger.SpineBack.Window
public import DCH.Unified.Merger.SpineCore.PinSupport
import Mathlib.Tactic

/-! A scan visits clear vertices and the first interior vertex of each marked interval. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinCourse
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}

structure SortedLane (x : Data) (d : Bool) : Prop where
  nd : (x.lane d).Nodup
  side : ∀ v ∈ x.lane d, v.side = d
  valid : ∀ v ∈ x.lane d, ∀ i ∈ v.shortcut, i ∈ (x.cuts d).map Cut.addr
  bounds : ∀ c ∈ x.cuts d, ∃ a b, DisjointCore.Bracket (x.lane d) c a b

def visible (x : Data) (v : Loc) := decide (Enabled x v)
def course (x : Data) (d : Bool) := (x.lane d).filter (visible x)

theorem SortedLane.previous (lane : SortedLane x d) (pair : Consecutive (x.lane d) u v) :
    Enabled x v ↔ v.shortcut = none ∨ u.shortcut ≠ v.shortcut := by
  rw [Enabled,lane.side _ pair.mem.2]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨q,h,n⟩
    obtain ⟨l,r,eq⟩ := pair
    have f : x.lane d = (l++[u]) ++ v::r := by simpa using eq
    have same := unique_before lane.nd f h
    simp at same
    exact same.symm ▸ n
  exact fun e => ⟨_,pair,e⟩

theorem SortedLane.clear (lane : SortedLane x d) (p : x.lane d = pre ++ v :: raw)
    (plain : v.shortcut = none) : Ends.first raw = Ends.first (raw.filter (visible x)) := by
  cases raw with
  | nil => rfl
  | cons u rest =>
    have pair : Consecutive (x.lane d) v u := ⟨_,_,p⟩
    have en : Enabled x u := (lane.previous pair).mpr (by rw [plain];tauto)
    have on : visible x u = true := decide_eq_true en
    rw [List.filter_cons_of_pos on]
    rfl

theorem entry_left (pair : Consecutive (x.lane d) u v)
    (guard : DisjointCore.Bracket (x.lane d) c a b)
    (start : Ends.enter c.addr u v) : u = a := by
  obtain ⟨_,ord,run⟩ := guard.run.exists
  have low := ((run _ pair.mem.2).mp start.2).1
  have high := ((run _ pair.mem.2).mp start.2).2
  obtain ⟨l,k,split⟩ := pair
  have ha := guard.left
  rw [split] at ord ha
  rcases List.mem_append.mp ha with m|m
  · have left := (List.pairwise_append.mp ord).2.2 _ m u List.mem_cons_self
    have right := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 v List.mem_cons_self
    have hit := (run u (by simp [split])).mpr ⟨left,right.trans high⟩
    exact (start.1 (hit.trans start.2.symm)).elim
  rcases List.mem_cons.mp m with rfl|m
  · rfl
  rcases List.mem_cons.mp m with rfl|m
  · exact (lt_irrefl _ low).elim
  have sub := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
  exact (low.not_ge ((List.pairwise_cons.mp sub).1 _ m).le).elim

theorem interior (p : x.lane d = pre ++ v :: raw)
    (guard : DisjointCore.Bracket (x.lane d) c a b) (tag : v.shortcut = some c.addr) :
    ∃ mid post, raw = mid ++ b::post ∧ ∀ z ∈ mid, z.shortcut = some c.addr := by
  obtain ⟨_,ord,run⟩ := guard.run.exists
  have hit := (run v (by simp [p])).mp tag
  have mb := guard.right
  rw [p] at ord mb
  have sub := (List.pairwise_append.mp ord).2.1
  rcases List.mem_append.mp mb with m|m
  · exact (hit.2.not_ge ((List.pairwise_append.mp ord).2.2 _ m _ List.mem_cons_self).le).elim
  rcases List.mem_cons.mp m with rfl|m
  · exact (lt_irrefl _ hit.2).elim
  obtain ⟨mid,post,eq⟩ := List.append_of_mem m
  refine ⟨_,_,eq,?_⟩
  intro z n
  rw [eq] at sub
  obtain ⟨front,rest⟩ := List.pairwise_cons.mp sub
  exact (run z (by simp [p,eq,n])).mpr
    ⟨hit.1.trans (front _ (List.mem_append_left _ n)),
      (List.pairwise_append.mp rest).2.2 _ n _ List.mem_cons_self⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
