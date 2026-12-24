module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTips
import Mathlib.Tactic

/-! Split an interval bounded by two exposed vertices into one-edge
steps and entire closed runs. The interior of a run may have any size. -/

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
variable {I : Params → Inputs} {y : Loc} {rest : List Loc}

structure Chunk (x : Data) (h : Heap) (d : Bool) (l : Loc) (mid : List Loc)
    (r : Loc) (del : Option Cut) : Prop where
  west : l.shortcut = none
  east : r.shortcut = none
  block : match del with
    | none => mid = []
    | some c => c ∈ x.cuts d ∧ SpineFront.PinnedRow h c l r ∧ Bracket (x.lane d) c l r ∧
      mid ≠ [] ∧ ∀ v ∈ mid, v.shortcut = some c.addr

theorem split_run (lane : x.lane d = pre ++ l::(v::vs ++ tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (end_ : (v::vs).getLast? = some r)
    (m : v.shortcut = some c.addr) (br : Bracket (x.lane d) c a z) :
    l = a ∧ ∃ mid rest, vs = mid ++ z::rest ∧ ∀ w ∈ mid, w.shortcut = some c.addr := by
  obtain ⟨τ,ord,run⟩ := br.run.exists
  rw [lane,List.pairwise_append,List.pairwise_cons,List.cons_append,List.pairwise_cons] at ord
  have marked := (run v (by simp [lane])).mp m
  have left : l = a := by
    have ml := br.left
    rw [lane,List.cons_append] at ml
    rcases List.mem_append.mp ml with early | ml
    · have lt := ord.2.2 _ early _ List.mem_cons_self
      have lt' := ord.2.1.1 v (by simp)
      have cut := (run l (by simp [lane])).mpr ⟨lt,lt'.trans marked.2⟩
      cases west.symm.trans cut
    rcases List.mem_cons.mp ml with eq|ml
    · exact eq.symm
    rcases List.mem_cons.mp ml with eq|ml
    · subst a;exact (lt_irrefl _ marked.1).elim
    exact (marked.1.not_ge (ord.2.1.2.1 _ ml).le).elim
  have rz : z ∈ vs ++ tail := by
    have mz := br.right
    rw [lane,List.cons_append] at mz
    rcases List.mem_append.mp mz with early|mz
    · exact (marked.2.not_ge (ord.2.2 _ early v (by simp)).le).elim
    rcases List.mem_cons.mp mz with eq|mz
    · subst z;exact (marked.2.not_ge (ord.2.1.1 v (by simp)).le).elim
    rcases List.mem_cons.mp mz with eq|mz
    · subst z;exact (lt_irrefl _ marked.2).elim
    exact mz
  have mz : z ∈ vs := by
    rcases List.mem_append.mp rz with early|late
    · exact early
    have mr := List.mem_of_getLast? end_
    have after : r ∈ vs := (List.mem_cons.mp mr).resolve_left (by
      rintro rfl
      cases east.symm.trans m)
    have inside := ord.2.1.2.1 r (List.mem_append_left _ after)
    have before_ := (List.pairwise_append.mp ord.2.1.2.2).2.2 r after z late
    have cut := (run r (by simp [lane,after])).mpr ⟨marked.1.trans inside,before_⟩
    cases east.symm.trans cut
  obtain ⟨mid,rest,eq⟩ := List.append_of_mem mz
  refine ⟨left,mid,rest,eq,?_⟩
  intro w mw
  have mw' : w ∈ vs := by simp [eq,mw]
  have after := ord.2.1.2.1 _ (List.mem_append_left _ mw')
  have before_ := (List.pairwise_append.mp ord.2.1.2.2).1
  rw [eq,List.pairwise_append] at before_
  exact (run w (by simp [lane,mw'])).mpr
    ⟨marked.1.trans after,before_.2.2 w mw z List.mem_cons_self⟩

theorem first_chunk (a : State x root h) (geo : Geometry x I)
    (lane : x.lane d = pre ++ l::(v::vs ++ tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (end_ : (v::vs).getLast? = some r) :
    ∃ mid z rest del, v::vs = mid ++ z::rest ∧ Chunk x h d l mid z del := by
  cases m : v.shortcut with
  | none => exact ⟨[],v,vs,none,rfl,west,m,rfl⟩
  | some i =>
    have mv : v ∈ x.lane d := by simp [lane]
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (a.marks d v mv _ m)
    obtain ⟨u,z,br,pin⟩ := a.guards d _ mc
    obtain ⟨rfl,mid,rest,eq,mark⟩ := split_run lane west east end_ m br
    refine ⟨v::mid,z,rest,some c,by simp [eq],west,free_tip a geo mc br (.inr rfl),
      mc,pin,br,by simp,?_⟩
    intro w mw
    rcases List.mem_cons.mp mw with rfl|hit
    · exact m
    exact mark _ hit

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
