module

public import DCH.Unified.Merger.PosState.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Reverse

def both (on : Bool) : Code := .seq 8 (loop on) (.seq 8 (rCopy 11 10) (loop on))

variable {h g f : Rows 10} {xs ys : List Site} {on : Bool} {s : State}

theorem Change.frame (c : Change on xs h g) : Change on xs (h ∪ f) (g ∪ f) := by
  constructor
  · intro a ma
    obtain ⟨r,l,k⟩ := c.write a ma
    exact ⟨r,(Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l)).trans l,
      (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some k)).trans k⟩
  intro i n
  have e : i ∈ g ↔ i ∈ h := by rw [← Finmap.mem_keys,c.keys,Finmap.mem_keys]
  by_cases m : i ∈ h
  · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left (e.mpr m),c.other i n]
  rw [Finmap.lookup_union_right m,Finmap.lookup_union_right (mt e.mp m)]

theorem both_runs (out : Change on (xs ++ ys) s.heap g)
    (nd : ((xs ++ ys).map Site.node).Nodup) (apart : Apart (xs ++ ys))
    (l : Route s.heap xs) (r : Route s.heap ys)
    (cur : s.reg 10 = front xs) (other : s.reg 11 = front ys) (nil : s.reg 8 = .nil) :
    ∃ t, (both on).Runs s t (7*(xs.length+ys.length)+5) s.size ∧
      t.heap = g ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  rw [List.map_append,List.nodup_append] at nd
  have ax := fun a (m : a ∈ xs) => List.mem_append_left ys m
  have ay := fun a (m : a ∈ ys) => List.mem_append_right xs m
  obtain ⟨u,go,keep,z,reads⟩ := loop_runs (on:=on) (g:=g) cur nil nd.1
    (fun a m b n => apart _ (ax a m) _ (ax b n)) l (fun a m => out.write _ (ax a m))
  let v := u.put 10 (u.reg 11)
  have same (i) (n : i ∉ xs.map Site.node) : v.heap.lookup i = s.heap.lookup i := by
    change u.heap.lookup i = _
    rw [reads,ite_eq_right n]
  have path := r.move (g:=v.heap) (by
    intro b m w lk
    apply Eq.trans _ lk
    apply same
    intro hit
    obtain ⟨a,ma,e⟩ := List.mem_map.mp hit
    exact apart _ (ax a ma) _ (ay b m) e.symm)
  obtain ⟨t,run,save,_,rd⟩ := loop_runs (s:=v) (on:=on) (g:=g)
    (by simp [v,Store.put,keep.2.2,other] : v.reg 10 = front ys)
    (by simp +decide [v,Store.put,z]) nd.2.1
    (fun a m b n => apart _ (ay a m) _ (ay b n)) path (by
      intro a m
      rw [same _ (fun hit => nd.2.2 _ hit _ (List.mem_map_of_mem m) rfl)]
      exact out.write _ (ay a m))
  have sz : v.size = u.size := rfl
  have le := go.output_size
  refine ⟨t,(Routine.seq_runs 8 go (Routine.seq_runs 8 (rCopy_runs u 11 10) run)).mono
    (by omega) (by omega),?_,?_,?_⟩
  · apply Finmap.ext_lookup
    intro i
    rw [rd,show v.heap = u.heap from rfl,reads]
    split_ifs with a b <;> try rfl
    exact (out.other i (by simp [a,b])).symm
  · simp +decide [save.1,v,Store.put,keep.1]
  simp +decide [save.2.1,v,Store.put,keep.2.1]

theorem framed (c : Change on (xs ++ ys) h g) (heap : s.heap = h ∪ f)
    (nd : ((xs ++ ys).map Site.node).Nodup) (apart : Apart (xs ++ ys))
    (l : Route h xs) (r : Route h ys)
    (cur : s.reg 10 = front xs) (other : s.reg 11 = front ys) (nil : s.reg 8 = .nil) :
    ∃ t, (both on).Runs s t (7*(xs.length+ys.length)+5) s.size ∧
      t.heap = g ∪ f ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  have sub : Seed.Contains h s.heap := fun _ _ e => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some e),e]
  exact both_runs (by rw [heap];exact c.frame) nd apart
    (l.move (fun _ _ => sub _)) (r.move (fun _ _ => sub _)) cur other nil

end Reverse

end DCH.Unified.Merger.PosState
