module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseScalar
import Mathlib.Tactic

/-! The physical pass and the complete logical relabeling agree after
applying the new scalar mask. The logical account can therefore use a
normal heap with a cut pointer on every hidden vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem} {data : Data}

def discard (x : Data) (d : Bool) (cs : List Cut) : Data :=
  {x with cuts := fun b => if d = b then cs else x.cuts b}

def result (x : Data) (d : Bool) (cs : List Cut) (c : Cut) (vs : List Loc) :=
  augment d c vs (discard x d cs)

theorem shaded_live (sub : vs ⊆ x.lane d) (hit : Shaded x vs i) :
    i ∈ x.all.map Loc.addr := by
  rcases hit with m|m
  · exact m.addr
  obtain ⟨_,mv,rfl⟩ := List.mem_map.mp m
  exact List.mem_map_of_mem (mem_all (sub mv))

theorem shaded_off (a : State x root h) (sub : vs ⊆ x.lane d) (hit : Shaded x vs i) :
    i ∉ root :: (x.cuts b).flatMap Cut.ids := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (shaded_live sub hit)
  rcases List.mem_append.mp mv with m|m <;> exact (off_addr a m).1

theorem Frame.packed (fr : Frame x h root d vs gone cs g)
    (sub : vs ⊆ x.lane d) (del : Removed root d h (x.cuts d) gone cs k)
    (eq : agrees root (x.cuts d) g k) : Packed (Shaded x vs) k g := by
  refine ⟨fun i => ?_⟩
  by_cases m : i ∈ root :: (x.cuts d).flatMap Cut.ids
  · have no : ¬Shaded x vs i := fun n => shaded_off fr.state sub n m
    rw [eq i m]
    cases k.lookup i <;> simp [compress,no]
  rw [fr.mask _ m,del.outside m]

theorem label_both (a : State x root h) (mask : Packed (Shaded x vs) k g)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (first : vs.head? = some y) (last : vs.getLast? = some z) :
    Compressed (result x d cs c vs) (label k c.addr vs) (label g c.addr [y,z]) := by
  refine ⟨fun i => ?_⟩
  rw [label_lookup,label_lookup,mask.lookup]
  have dep := depth (k:=result x d cs c vs) (j:=c.addr) (i:=i)
    a (fun _ => rfl) lane west east first last
  cases lk : k.lookup i with
  | none => rfl
  | some row =>
    simp only [Option.map_some,Option.some.injEq,List.map_cons,List.map_nil,
      List.mem_cons,List.not_mem_nil,or_false,compress,dep]
    by_cases eq : i = y.addr ∨ i = z.addr
    · have inside : i ∈ vs.map Loc.addr := by
        rcases eq with rfl | rfl
        · exact List.mem_map_of_mem (List.mem_of_head? first)
        exact List.mem_map_of_mem (List.mem_of_getLast? last)
      have hit : Shaded x vs i := .inr inside
      have n : ¬ (Shaded x vs i ∧ i ≠ y.addr ∧ i ≠ z.addr) :=
        fun m => eq.elim m.2.1 m.2.2
      rw [ite_eq_left eq,ite_eq_left inside,ite_eq_left hit,ite_eq_right n]
      simp
    rw [ite_eq_right eq]
    by_cases m : Shaded x vs i
    · have on_ : Shaded x vs i ∧ i ≠ y.addr ∧ i ≠ z.addr := ⟨m,not_or.mp eq⟩
      rw [ite_eq_left m,ite_eq_left on_]
      split <;> simp
    rw [ite_eq_right m,ite_eq_right (fun hit => m hit.1),ite_eq_right (fun hit => m (.inr hit))]

theorem placed_both (a : State x root h) (mask : Packed (Shaded x vs) k g)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (first : vs.head? = some y) (last : vs.getLast? = some z) (sub : cs ⊆ x.cuts d) :
    let head := (cs.map Cut.addr).head?
    Compressed (result x d cs c vs) (placed k root d vs head c.addr)
      (placed g root d [y,z] head c.addr) := by
  have inside : vs ⊆ x.lane d := by intro v m;simp [lane,m]
  have off {i} (m : Deep (result x d cs c vs) i) :
      i ∉ root :: (x.cuts d).flatMap Cut.ids :=
    shaded_off a inside ((depth a (j:=c.addr) (fun _ => rfl) lane west east first last).mp m).1
  dsimp only
  apply Packed.update
  · apply Packed.update
    · exact label_both a mask lane west east first last
    rintro i ⟨⟩ n
    exact (off n List.mem_cons_self).elim
  intro i e n
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp (List.mem_of_head? e)
  exact (off n (.tail _ ((Cut.addr_sub _).subset (List.mem_map_of_mem (sub m))))).elim

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
