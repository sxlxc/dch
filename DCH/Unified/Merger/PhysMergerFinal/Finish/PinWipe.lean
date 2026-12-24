module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinTraverse
public import DCH.Unified.Merger.SpineFront.Sheltered
import Mathlib.Tactic

/-! A bounded interval of the same filtered lane also supplies a valid cache-clearing walk. -/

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


open DisjointCoreBack.Hull

structure Physical (x : Data) (d : Bool) (h : Heap) : Prop extends SortedLane x d where
  addresses : ((x.lane d).map Loc.addr).Nodup
  cache : ∀ v ∈ x.lane d, Field h v.cache 6 (.ptr v.addr)
  loc : ∀ pre v raw, x.lane d = pre ++ v::raw →
    Field h v.addr 1 (Ends.first raw) ∧ Field h v.addr 2 (.ptr v.cache) ∧
      (Field h v.addr 7 (optPtr v.shortcut) ∨
        Field h v.addr 7 (.scalar 1) ∧ SpineFront.Sheltered (x.lane d) v)
  exits : ∀ c ∈ x.cuts d, ∃ a b, DisjointCore.Bracket (x.lane d) c a b ∧
    Field h c.addr 9 (.ptr b.cache)

theorem SortedLane.exposed (lane : SortedLane x d) (en : Enabled x v) :
    ¬SpineFront.Sheltered (x.lane d) v := by
  rintro ⟨l,w,z,tail,cut,_,nv,_,same,_⟩
  exact ((lane.previous (u:=w) ⟨_,_,cut⟩).mp en).elim nv (fun h => h same)

theorem SortedLane.nearby (lane : SortedLane x d) (en : Enabled x v)
    (p : x.lane d = pre ++ u::v::raw) : ¬SpineFront.Sheltered (x.lane d) u := by
  intro deep
  obtain ⟨_,_,z,_,right,_,marked,_,same⟩ := deep.neighbors lane.nd p
  obtain rfl := Option.some.inj (show some v = some z from right)
  exact ((lane.previous (u:=u) ⟨_,_,p⟩).mp en).elim marked (fun h => h same.symm)

theorem Physical.step (lane : Physical x d h) (split : course x d = pre ++ v::vs) :
    v.cache ∈ h ∧ Field h v.addr 2 (.ptr v.cache) ∧ Wipe.Next h (.ptr v.addr) (Ends.first vs) := by
  have mem : v ∈ course x d := by simp [split]
  obtain ⟨mv,ok⟩ := List.mem_filter.mp mem
  obtain ⟨l,raw,cut⟩ := List.append_of_mem mv
  have e : course x d = l.filter (visible x) ++ v::raw.filter (visible x) := by
    rw [course,cut,List.filter_append,List.filter_cons_of_pos ok]
  have nd : (course x d).Nodup := lane.nd.filter _
  rw [e] at nd
  have tail := unique_tail nd (e.symm.trans split)
  obtain ⟨_,read,_⟩ := lane.cache _ mv
  obtain ⟨next,cache,info⟩ := lane.loc _ _ _ cut
  have mark := info.resolve_right (fun hit => lane.exposed (of_decide_eq_true ok) hit.2)
  refine ⟨Finmap.mem_of_lookup_eq_some read,cache,?_⟩
  rw [←tail]
  cases tag : v.shortcut with
  | none =>
    rw [tag] at mark
    rw [←lane.clear cut tag]
    exact .free mark next
  | some i =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (lane.valid _ mv _ tag)
    obtain ⟨a,b,br,exit⟩ := lane.exits _ mc
    obtain ⟨mid,post,rfl,inside⟩ := interior cut br tag
    rw [lane.cross cut tag inside br.neRight]
    rw [tag] at mark
    exact .skip mark exit (lane.cache _ br.right)

theorem Physical.route (lane : Physical x d h)
    (split : course x d = pre ++ (vs ++ post)) : Wipe.Route h vs (Ends.first post) := by
  intro l v r eq
  have e : course x d = (pre ++ l) ++ v::(r ++ post) := by simp [split,eq]
  have nd := lane.addresses.sublist ((List.filter_sublist (p:=visible x)).map Loc.addr)
  change ((course x d).map Loc.addr).Nodup at nd
  rw [e,List.map_append,List.map_cons,List.map_append,List.map_append] at nd
  refine ⟨?_,?_⟩
  · cases post with
    | nil => exact Word.noConfusion
    | cons w rest =>
      intro same
      have eq : v.addr = w.addr := Word.ptr.inj same
      have no := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      exact no (List.mem_append_right _ (by simp [eq]))
  have step := lane.step e
  cases r <;> exact step

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
