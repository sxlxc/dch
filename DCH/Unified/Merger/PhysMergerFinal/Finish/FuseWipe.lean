module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeparate
import Mathlib.Tactic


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
variable {I : Params → Inputs} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



variable {y : Data}

def wipe (vs : List Loc) (v : Loc) :=
  {v with shortcut := if v.addr ∈ vs.map Loc.addr then none else v.shortcut}

theorem wipe_ne {v : Loc} (m : (wipe vs v).shortcut ≠ none) :
    v.addr ∉ vs.map Loc.addr ∧ wipe vs v = v := by
  have no : v.addr ∉ vs.map Loc.addr := fun n => m (ite_eq_left n)
  exact ⟨no,by simp [wipe,no]⟩

theorem wipe_deep (lanes : ∀ b, y.lane b = (x.lane b).map (wipe vs))
    (inside : Deep y i) :
    Deep x i ∧ i ∉ vs.map Loc.addr := by
  obtain ⟨b,ps,l,v,r,ys,eq,rfl,one,two,three,both⟩ := inside
  rw [lanes] at eq
  obtain ⟨us,as,cut,rfl,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨a,as₁,rfl,rfl,rest₁⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨b',as₂,rfl,rfl,rest₂⟩ := List.map_eq_cons_iff.mp rest₁
  obtain ⟨c,as₃,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rest₂
  have no := (wipe_ne two).1
  rw [(wipe_ne one).2] at both one
  rw [(wipe_ne two).2] at both two
  rw [(wipe_ne three).2] at both three
  exact ⟨⟨_,_,_,_,_,_,cut,rfl,one,two,three,both⟩,no⟩

theorem wiped_clear (lanes : ∀ b, y.lane b = (x.lane b).map (wipe vs)) :
    ∀ i ∈ vs.map Loc.addr, ¬ Deep y i := fun _ m z => (wipe_deep lanes z).2 m

theorem wipe_shaded (a : State x root h) (lane : x.lane d = pre ++ vs ++ tail)
    (left : Separate vs pre) (right : Separate vs tail)
    (lanes : ∀ b, y.lane b = (x.lane b).map (wipe vs)) (i : ℕ) :
    Shaded x vs i ↔ Shaded y vs i := by
  refine ⟨fun hit => ?_,fun hit => hit.imp_left fun deep_ => (wipe_deep lanes deep_).1⟩
  by_cases mi : i ∈ vs.map Loc.addr
  · exact .inr mi
  obtain ⟨b,ps,l,v,r,ys,eq,rfl,one,two,three,lm,rm⟩ := hit.resolve_right mi
  have inc : vs ⊆ x.lane d := fun _ m => by simp [lane,m]
  have p : v ∈ x.lane b := by simp [eq]
  have fixed (w : Loc) (mw : w ∈ x.lane b) (mark : w.shortcut = v.shortcut) :
      wipe vs w = w := by
    have off : w.addr ∉ vs.map Loc.addr := by
      intro bad
      obtain ⟨mem,rfl⟩ := a.mem_marked mw inc bad
      obtain ⟨j,ev⟩ := Option.ne_none_iff_exists'.mp two
      rw [lane] at p
      rcases List.mem_append.mp p with m|m
      · rcases List.mem_append.mp m with m|m
        · exact left w mem _ (mark.trans ev) _ m ev
        exact mi (List.mem_map_of_mem m)
      exact right w mem _ (mark.trans ev) _ m ev
    simp [wipe,off]
  refine .inl ⟨b,ps.map (wipe vs),l,v,r,ys.map (wipe vs),?_,rfl,one,two,three,lm,rm⟩
  rw [lanes,eq,List.map_append,List.map_cons,List.map_cons,List.map_cons,
    fixed l (by simp [eq]) lm,fixed v p rfl,fixed r (by simp [eq]) rm]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
