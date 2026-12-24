module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkTable
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Relabel (loc data cut)
namespace Mark

structure Plan (x : Data) (ws : Writes) : Prop where
  pair : ∃ l r, ws = l++r ∧ Trace false (x.lane false) (x.cuts false) l ∧
    Trace false (x.lane true) (x.cuts true) r

variable {x : Data} {ws : Writes} {v : Loc} {c : Cut} {b : Bool} {h : Heap}
  {t : Params} {I J : Inputs}

theorem side (p : Assembled x h) (m : v ∈ x.lane b) : v.side = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ((p.lanes b).cells i hi).1

theorem Plan.sub (a : Plan x ws) : (keys ws).Sublist (x.all.map Loc.addr) := by
  obtain ⟨l,r,rfl,u,w⟩ := a.pair
  have e := (u.sub.append w.sub).map Loc.addr
  simpa [keys,List.map_map,Function.comp_def,Data.all] using e

theorem Plan.mem (a : Plan x ws) (p : Assembled x h) (m : (v,c) ∈ ws) :
    v ∈ x.all ∧ c ∈ x.cuts v.side := by
  obtain ⟨l,r,rfl,u,w⟩ := a.pair
  rcases List.mem_append.mp m with n|n
  · obtain ⟨i,j⟩ := u.mem n
    exact ⟨inAll i,by rw [side p i];exact j⟩
  obtain ⟨i,j⟩ := w.mem n
  exact ⟨inAll i,by rw [side p i];exact j⟩

theorem Plan.hit (a : Plan x ws) (p : Assembled x h) (m : v ∈ x.lane b) (n : c ∈ x.cuts b) :
    table v.addr ws = some c.addr ↔ (v,c) ∈ ws := by
  have nd := (Relabel.apart p).1
  rw [lookup (a.sub.nodup nd)]
  refine ⟨?_,fun z => ⟨_,_,z,rfl,rfl⟩⟩
  rintro ⟨u,d,q,eq,addr⟩
  obtain ⟨vu,cd⟩ := a.mem p q
  obtain rfl := List.inj_on_of_nodup_map nd (inAll m) vu eq
  rw [side p m] at cd
  have simple := p.unique
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at simple
  have cuts : ((x.cuts b).map Cut.addr).Nodup := by
    have z := (Cut.addr_sub _).nodup simple.1.2.1
    rw [List.map_append,List.nodup_append] at z
    cases b
    · exact z.1
    exact z.2.1
  obtain rfl := List.inj_on_of_nodup_map cuts n cd addr
  exact q

theorem Plan.entry (a : Plan x ws) (p : Assembled x h) (m : v ∈ x.lane b) :
    ∃ l, Trace false (x.lane b) (x.cuts b) l ∧ ∀ c, (v,c) ∈ ws ↔ (v,c) ∈ l := by
  obtain ⟨l,r,rfl,u,w⟩ := a.pair
  have s := side p m
  cases b
  · refine ⟨l,u,fun c => List.mem_append.trans (or_iff_left ?_)⟩
    intro n;have e := side p (w.mem n).1;rw [s] at e;contradiction
  refine ⟨r,w,fun c => List.mem_append.trans (or_iff_right ?_)⟩
  intro n;have e := side p (u.mem n).1;rw [s] at e;contradiction

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
