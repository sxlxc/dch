module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCourse
import Mathlib.Tactic

/-! The filtered lane follows exactly the hops performed by the pin program. -/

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


theorem SortedLane.cross (lane : SortedLane x d)
    (p : x.lane d = pre ++ v::(mid ++ b::post)) (tag : v.shortcut = some c.addr)
    (same : ∀ u ∈ mid, u.shortcut = some c.addr) (out : b.shortcut ≠ some c.addr) :
    (mid ++ b::post).filter (visible x) = b::post.filter (visible x) := by
  induction mid generalizing pre v with
  | nil =>
    have pair : Consecutive (x.lane d) v b := ⟨_,_,p⟩
    have ok : Enabled x b := (lane.previous pair).mpr (.inr (fun e => out (e.symm.trans tag)))
    exact List.filter_cons_of_pos (show visible x b = true from decide_eq_true ok)
  | cons u rest ih =>
    have pair : Consecutive (x.lane d) v u := ⟨_,_,p⟩
    have hit := same u List.mem_cons_self
    have hidden : ¬Enabled x u := by
      rw [lane.previous pair,tag,hit]
      simp
    rw [List.cons_append,List.filter_cons_of_neg (show ¬visible x u = true from
      mt of_decide_eq_true hidden)]
    exact ih (pre:=pre++[v]) (by simpa using p) hit (fun _ h => same _ (List.mem_cons_of_mem _ h))

theorem SortedLane.hop (lane : SortedLane x d)
    (p : x.lane d = pre ++ v::raw) (enabled : Enabled x v) :
    Hop x d v raw (raw.filter (visible x)) := by
  cases tag : v.shortcut with
  | none => exact .direct tag (lane.clear p tag)
  | some i =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (lane.valid v (by simp [p]) _ tag)
    obtain ⟨a,b,br⟩ := lane.bounds c mc
    obtain ⟨u,pair,ne⟩ := enabled.resolve_left (by simp [tag])
    rw [lane.side v (by simp [p])] at pair
    obtain rfl := entry_left pair br ⟨ne,tag⟩
    obtain ⟨mid,post,rfl,inside⟩ := interior p br tag
    exact .across mc tag ⟨_,pair,br⟩ (by rw [lane.cross p tag inside br.neRight];rfl)

theorem unique_tail {l r : List Loc} (nd : (pre ++ v::raw).Nodup)
    (eq : pre ++ v::raw = l ++ v::r) : raw = r := by
  have other := eq ▸ nd
  have off : v ∉ pre := fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  have out : v ∉ l := fun m => (List.nodup_append.mp other).2.2 _ m _ List.mem_cons_self rfl
  have n := congrArg (List.idxOf v) eq
  rw [List.idxOf_append_of_notMem off,List.idxOf_append_of_notMem out,List.idxOf_cons_self,
    List.idxOf_cons_self,Nat.add_zero,Nat.add_zero] at n
  exact (List.cons.inj (List.append_inj_right eq n)).2

theorem SortedLane.path (lane : SortedLane x d) : Track x d (course x d) [] := by
  refine ⟨by rw [List.append_nil]; exact List.filter_sublist,?_⟩
  intro l v r eq
  rw [List.append_nil]
  have mem : v ∈ course x d := by simp [eq]
  obtain ⟨mv,ok⟩ := List.mem_filter.mp mem
  obtain ⟨pre,raw,cut⟩ := List.append_of_mem mv
  have e : course x d = pre.filter (visible x) ++ v::raw.filter (visible x) := by
    rw [course,cut,List.filter_append,List.filter_cons_of_pos ok]
  have nd : (course x d).Nodup := lane.nd.filter _
  rw [e] at nd
  have tail := unique_tail nd (e.symm.trans eq)
  rw [←tail]
  exact ⟨_,_,cut,lane.hop cut (of_decide_eq_true ok)⟩

theorem SortedLane.interval (lane : SortedLane x d) (eq : course x d = pre ++ (vs ++ post)) :
    Track x d vs post := by
  have all := lane.path
  have sub := all.sub
  rw [List.append_nil,eq] at sub
  refine ⟨(List.sublist_append_right _ _).trans sub,?_⟩
  intro l v r split
  simpa using all.step (pre++l) v (r++post) (by simp [eq,split])

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
