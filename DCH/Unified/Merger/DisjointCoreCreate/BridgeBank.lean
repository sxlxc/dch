module
public import DCH.Unified.Merger.DisjointCoreCreate.BridgeSeek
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

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name)

abbrev Bank := Store R_core 10
def inCore (p : TieBookWrapper.Code) := (p.bank 19).bank spare

theorem inCore_runs {p : TieBookWrapper.Code} {s : Bank} {t : Mem} {k n}
    (go : p.Runs (small s) t k n) :
    ∃ u, (inCore p).Runs s u k n ∧ small u = t := by
  let v := wide s
  let a := v.extra (R:=16) (K:=19)
  let b := s.extra (R:=35) (K:=spare)
  have run := p.bank_runs a go
  change (p.bank 19).Runs ((v.base (R:=16) (K:=19)).extend v.extra) _ _ _ at run
  rw [Store.extend_base] at run
  have call := (p.bank 19).bank_runs b run
  rw [show v.extend b = s from Store.extend_base s] at call
  exact ⟨_,call,by simp only [small,Store.base_extend]⟩

namespace Bridge
variable {d : Directory} {I : Inputs} {f h : Heap} {s t : Bank} {x : Data} {u : Name}
  {xs ys : List Loc}

theorem bank_runs {port : Fin 16} (path : Path s.heap xs) (cur : (small s).reg port = first xs) :
    ∃ t, ∃ ys : List Loc, (inCore (program port)).Runs s t (13*(xs.length-ys.length)+9) s.size ∧
      Found (small s) (small t) xs ys := by
  obtain ⟨v,ys,go,res⟩ := program_runs path cur
  obtain ⟨t,run,e⟩ := inCore_runs go
  exact ⟨_,_,run,by rw [e];exact res⟩

theorem preserve (m : Merged d I f s x u h) (a : Frame (small s) (small t)) :
    Merged d I f t x u h := by
  have eq : t.heap = s.heap := a.heap
  refine {m with part := eq.symm ▸ m.part,heads := ?_}
  intro i
  exact (a.low _ i.isLt).trans (m.heads i)

theorem start_runs (m : Merged d I f s x u h) :
    ∃ t, ∃ p q : Loc, ∃ qs : List Loc, (inCore (program 8)).Runs s t (13*(x.hull.length-(q::qs).length)+9) s.size ∧
      Merged d I f t x u h ∧ (small t).reg 14 = .ptr p.addr ∧ (small t).reg 10 = .ptr q.addr ∧
      Path t.heap (q::qs) ∧ mixed x.hull = (p,q)::mixed (q::qs) ∧ (q::qs).length < x.hull.length := by
  have path : Path s.heap x.hull := path_from (xs:=[]) m.body m.part rfl
  obtain ⟨t,ys,go,res⟩ := bank_runs (s:=s) (port:=8) path (m.heads 8)
  have edge := res.edge
  generalize eq : (small t).reg 14 = w at edge
  cases edge with
  | done empty => exact (m.has_bridge empty).elim
  | @hit p q qs e lt =>
    exact ⟨_,p,q,qs,go,preserve m res.toFrame,eq,res.right,res.path,e,lt⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
