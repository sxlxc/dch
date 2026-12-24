module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseProcess
import Mathlib.Tactic

/-! Run-time distinction between a short interval and a genuine installation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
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

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem short_packed {us : List Loc}
    (p : Stripped x h root d us gone cs k s.heap) (short : inside us = []) :
    Compressed (cleared x d cs us) (cleaned k us) s.heap := by
  have packed := p.packed
  rw [short] at packed
  have eq : Shaded (cleared x d cs us) [] = Deep (cleared x d cs us) :=
    by funext i;simp [Shaded]
  rwa [eq] at packed

theorem place_two
    (p : Stripped x h root d [l,r] gone cs k s.heap)
    (lane : x.lane d = pre ++ [l,r] ++ tail)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t dst g, (place d).Runs s t 70 (s.size+3) ∧
      Installed (cleared x d cs [l,r]) dst (cleaned k [l,r]) g root d [l,r] t ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  let us := [l,r]
  have packed := short_packed p rfl
  have fr := Frame.init p.state (p.links d) packed
  have loc : (cleared x d cs us).lane d =
      pre.map (wipe us) ++ wipe us l::wipe us r::tail.map (wipe us) := by
    change (x.lane d).map (wipe us) = _
    rw [lane,List.map_append,List.map_append]
    simp [us]
  have ne : l.addr ≠ r.addr := ends_ne p.state (l:=wipe us l) (r:=wipe us r) (vs:=[]) loc
  have go := next_test (l:=wipe us l) (v:=wipe us r) lo (fr.next loc)
  let u := s.put 5 (.ptr r.addr)
  have lt : s.reg 0 ≠ s.reg 1 := by simp [lo,hi,ne]
  have done : u.reg 5 = u.reg 1 := hi.symm
  have branch := ifEq_true (Q:=Fuse.install d) done (Routine.skip_runs u)
  have full := ifEq_false (P:=Routine.skip 16 10) lt (Routine.seq_runs 8 go branch)
  exact ⟨u,_,_,full.mono (by decide) (by simp [u,Store.size,Store.put]),
    ⟨.inl ⟨by simp,rfl,rfl⟩,p.state,p.links,packed⟩,lo,hi,tag⟩

theorem place_runs
    (p : Stripped x h root d (l::vs) gone cs k s.heap)
    (lane : x.lane d = pre ++ (l::vs) ++ tail)
    (stop : (l::vs).getLast? = some r)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t dst g, (place d).Runs s t 70 (s.size+3) ∧
      Installed (cleared x d cs (l::vs)) dst (cleaned k (l::vs)) g root d (l::vs) t ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  cases vs using List.reverseRecOn with
  | nil =>
    have eq : l = r := Option.some.inj stop
    subst r
    have full : (place d).Runs s s _ _ := ifEq_true (x:=0) (y:=1)
      (s:=s) (lo.trans hi.symm) (Routine.skip_runs s)
    exact ⟨s,_,_,full.mono (by decide) (by omega),
      ⟨.inl ⟨by simp,rfl,rfl⟩,p.state,p.links,short_packed p rfl⟩,lo,hi,tag⟩
  | append_singleton mid last =>
    change ((l::mid)++[last]).getLast? = some r at stop
    rw [List.getLast?_concat] at stop
    have eq := Option.some.inj stop
    subst r
    by_cases ne : mid = []
    · subst mid
      exact place_two p lane lo hi tag
    let us := l::(mid++[last])
    let y := cleared x d cs us
    have loc : y.lane d =
        pre.map (wipe us) ++ wipe us l::(mid.map (wipe us) ++ wipe us last::tail.map (wipe us)) := by
      change (x.lane d).map (wipe us) = _
      rw [lane]
      simp [us]
    have inc : mid.map (wipe us) ⊆ y.lane d := by
      intro v mv;rw [loc]
      exact List.mem_append_right _ (.tail _ (List.mem_append_left _ mv))
    have blank : ∀ v ∈ mid.map (wipe us), v.shortcut = none := by
      intro v mv
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mv
      exact ite_eq_left (List.mem_map_of_mem (a:=q) (show q ∈ us by simp [us,mq]))
    have pack : Packed (Shaded y (mid.map (wipe us))) (cleaned k us) s.heap := by
      have eq : inside us = mid.map (wipe us) := by
        rw [inside,show us = l::(mid++[last]) from rfl,List.tail_cons,List.dropLast_concat]
      rw [←eq]
      exact p.packed
    have next := fresh_frame p.state (p.links d) inc blank pack
    exact place_large next p.links loc rfl ne lo hi tag

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
