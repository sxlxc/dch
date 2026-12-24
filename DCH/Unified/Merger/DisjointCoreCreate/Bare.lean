module
public import DCH.Unified.Merger.DisjointCoreCreate.Layout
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

open TieBookWrapper (Split)
open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (atAddr)
variable {d : Directory} {I : Inputs} {f h : Heap} {xs ys out : List Loc} {s : Store R_core 10}
  {x : DisjointCore.Data} {b : Bool}

structure Bare (x : DisjointCore.Data) : Prop where
  cuts : ∀ b, x.cuts b = []
  sites : ∀ b, x.archive b = []
  clean : ∀ v ∈ x.all, v.incident = none ∧ v.shortcut = none
  hull : x.hull ⊆ x.all
  jumps : ∀ b i d, x.jump b i d = none

theorem clean {p : Word} (rows : RowsAt d b true h p xs) :
    ∀ v ∈ xs, v.incident = none ∧ v.shortcut = none := by
  induction xs generalizing p with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨_,_,a,c,_,_,tail⟩ := rows
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨a,c⟩
    exact ih tail _ m

theorem bare (p : Pair d I f s xs ys) (a : Hull I xs ys out) : Bare (scanned xs ys out) := by
  obtain ⟨_,l,r⟩ := p.lanes
  refine ⟨fun _ => rfl,fun _ => rfl,?_,a.subset,fun _ _ _ => rfl⟩
  intro v m
  exact (List.mem_append.mp (show v ∈ xs++ys from m)).elim (clean l.rows v) (clean r.rows v)

theorem Bare.ids_eq (a : Bare x) :
    x.bodyIds = ids x.all ++ x.all.map Loc.cache ++ x.all.map Loc.node := by
  simp [Data.bodyIds,Data.ids,Data.both,a.cuts,a.sites,ids]

theorem refs {v : Loc} (m : v ∈ x.all) :
    v.addr ∈ x.bodyIds ∧ v.cache ∈ x.bodyIds ∧ v.node ∈ x.bodyIds := by
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.mem_append]
  have a := List.mem_map_of_mem (f:=Loc.addr) m
  have c := List.mem_map_of_mem (f:=Loc.cache) m
  have n := List.mem_map_of_mem (f:=Loc.node) m
  tauto

theorem node_mem (vs : List Loc) {i : ℕ} (hi : i < (vs.map Loc.point).length)
    (f : Loc → ℕ) : atAddr (vs.map f) i ∈ vs.map f := by
  have lt : i < (vs.map f).length := by simpa using hi
  rw [atAddr,List.getElem?_eq_getElem lt];exact List.getElem_mem lt

theorem refs_map {i : ℕ} {f : Loc → ℕ} (mem : i ∈ (x.lane b).map f)
    (pick : ∀ v ∈ x.all, f v ∈ x.bodyIds) : i ∈ x.bodyIds := by
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
  exact pick v (inAll m)

theorem lane_owned {k : Heap} (p : Split k h f) (inv : Inventory h x.bodyIds)
    (a : Bare x) (lane_ : Lane x k b) : Lane x h b := by
  have read {i : ℕ} := inv.read (k:=k) (i:=i) (fun _ _ => p.read)
  refine ⟨?_,⟨lane_.tagged.toLayout,?_⟩,?_,?_⟩
  · intro i hi
    have m := refs (x:=x) (inAll (b:=b) (List.getElem_mem hi))
    obtain ⟨side,e,lk,u,v,links,rd⟩ := lane_.cells i hi
    exact ⟨side,e,read m.2.1 lk,u,v,links,read m.1 rd⟩
  · intro i hi
    exact read (refs_map (b:=b) (node_mem _ hi Loc.node) (fun _ m => (refs m).2.2))
      (lane_.tagged.nodeRow i hi)
  · intro i hi;rw [a.cuts] at hi;contradiction
  rw [a.cuts];exact ⟨rfl,trivial⟩

theorem Bare.resident (a : Bare x) (h : Heap) (b : Bool) : Resident x h b := by
  constructor
  · intro i hi;rw [a.sites] at hi;contradiction
  · intro s m;rw [a.sites] at m;contradiction
  intro s m;rw [a.sites] at m;contradiction

end DCH.Unified.Merger.DisjointCoreCreate
