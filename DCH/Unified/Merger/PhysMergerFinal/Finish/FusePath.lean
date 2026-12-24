module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseStep
import Mathlib.Tactic

/-! A walk exists for every pair of visibleInside endpoints. Its number of
iterations is exactly one plus the number of newly hidden vertices. -/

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


def visibleInside (vs : List Loc) := vs.filter (fun v => v.shortcut.isNone)

theorem Chunk.hidden {del : Option Cut} (p : Chunk x h d l mid r del) :
    visibleInside mid = [] := by
  obtain ⟨_,_,block⟩ := p
  cases del with
  | none =>
    change mid = [] at block
    rw [block];rfl
  | some c =>
    obtain ⟨_,_,_,_,mark⟩ := block
    exact List.filter_eq_nil_iff.mpr fun v m => by simp [mark v m]

theorem ends_ne (a : State x root h)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail)) : l.addr ≠ r.addr := by
  have nd := (a.lanes d).unique
  rw [lane,List.map_append,List.map_cons] at nd
  intro eq
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [eq])

theorem first (a : State x root h) (geo : Geometry x I)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail)) (west : l.shortcut = none)
    (east : r.shortcut = none) :
    ∃ mid z rest del, vs++[r] = mid ++ z::rest ∧ Chunk x h d l mid z del := by
  cases vs with
  | nil => exact ⟨[],r,[],none,rfl,west,east,rfl⟩
  | cons v vs =>
    exact first_chunk (d:=d) (pre:=pre) (v:=v) (vs:=vs++[r]) (tail:=tail) a geo
      (by simp [lane]) west east (by change ((v::vs)++[r]).getLast? = some r;rw [List.getLast?_concat])

theorem walk_of_frame (fr : Frame x h root d past gone cs g) (geo : Geometry x I)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail)) (west : l.shortcut = none)
    (east : r.shortcut = none) (inc : past ⊆ pre++[l]) (bound : vs.length ≤ n) :
    ∃ f removed keep,
      Walk root d r g l f ((visibleInside vs).length+1) removed ∧
      Frame x h root d (past++vs) (gone++removed) keep f := by
  induction n generalizing g l vs pre past gone cs with
  | zero =>
    have nil : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst vs
    have key : Chunk x h d l [] r none := ⟨west,east,rfl⟩
    obtain ⟨_,_,step,later⟩ := fr.one lane inc key
    have live := later.live (v:=r) (by simp [lane])
    refine ⟨_,[],_,.pass (ends_ne fr.state lane) step live ?_,later⟩
    rw [tint,ite_eq_left rfl]
    exact .done _
  | succ n ih =>
  obtain ⟨mid,z,rest,del,eq,chunk⟩ := first fr.state geo lane west east
  have loc : x.lane d = pre ++ l::(mid ++ z::(rest++tail)) := by
    calc
      _ = pre ++ l::((vs++[r])++tail) := by simp [lane]
      _ = _ := by rw [eq];simp
  obtain ⟨u,next_,step,later⟩ := fr.one loc inc chunk
  have more := ends_ne fr.state lane
  have mz : z ∈ x.lane d := by simp [loc]
  have live := later.live mz
  cases rest using List.reverseRecOn with
  | nil =>
    have len : vs.length = mid.length := by simpa using congrArg List.length eq
    have same := List.append_inj_left eq len
    have end_ : r = z := by simpa using List.append_inj_right eq len
    subst z
    subst mid
    rw [chunk.hidden]
    refine ⟨u,del.toList++[],next_,.pass more step live ?_,by simpa using later⟩
    rw [tint,ite_eq_left rfl]
    exact .done _
  | append_singleton ys last =>
    have eq' : vs++[r] = (mid++z::ys)++[last] := by simpa using eq
    have len : vs.length = (mid++z::ys).length := by
      have n := congrArg List.length eq'
      simp only [List.length_append,List.length_singleton] at n ⊢;omega
    have same := List.append_inj_left eq' len
    have end_ : r = last := by simpa using List.append_inj_right eq' len
    subst last
    subst vs
    have newlane : x.lane d = (pre++l::mid) ++ z::(ys++r::tail) := by simp [lane]
    have fresh := ends_ne fr.state newlane
    have old : past++mid++[z] ⊆ (pre++l::mid)++[z] := by
      intro v mv
      simp at mv ⊢
      rcases mv with m|m|m
      · have n := inc m;simp at n;tauto
      · tauto
      tauto
    obtain ⟨f,removed,keep,path,done⟩ :=
      ih (later.extend mz chunk.east) newlane chunk.east old (by simp at bound;omega)
    have count : (visibleInside (mid++z::ys)).length = (visibleInside ys).length+1 := by
      have no := chunk.hidden
      simp only [visibleInside] at no ⊢
      simp [List.filter_append,no,chunk.east]
    rw [count]
    refine ⟨f,del.toList++removed,keep,.pass more step live ?_,?_⟩
    · rw [tint,ite_eq_right fresh]
      exact path
    simpa only [List.append_assoc,List.singleton_append] using done

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
