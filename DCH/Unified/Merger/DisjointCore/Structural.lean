module
public import DCH.Unified.Merger.DisjointCore.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open Tie.Book (scope mem_scope)
variable {d e : Directory} {r : ℕ} {I : Inputs} {H : Finset Point}
  {u : Point → ℕ} {k : ℕ} {h : Heap}

namespace DraftRep
variable (rep : DraftRep d r I H u k h)
include rep

theorem inj_loc : Set.InjOn u (scope I) := by
  intro p mp q mq same
  obtain ⟨a,la,pa,_⟩ := rep.locator_base p (mem_scope.mp mp)
  obtain ⟨b,lb,pb,_⟩ := rep.locator_base q (mem_scope.mp mq)
  rw [same] at la
  have eq := congrFun (Option.some.inj (la.symm.trans lb)) 0
  exact rep.base_disjoint.2 (Tie.visible_point (mem_scope.mp mp))
    (Tie.visible_point (mem_scope.mp mq)) (Word.ptr.inj (pa.symm.trans (eq.trans pb)))

theorem closed_ptrs : ∀ i row, h.lookup i = some row → ∀ j : Fin 10, ∀ a, row j = .ptr a →
    a ∈ h.keys ∨ ∃ p ∈ I.points, a = d.base p := by
  obtain ⟨_,g,_,dir,_⟩ := rep.layout
  intro i row lk j a ptr
  rcases g.targets i row lk j a ptr with m|⟨v,m,_,_,base⟩
  · exact .inl m
  exact .inr ⟨v.point.pt,dir.realBase v m a base⟩

theorem rep_congr_dir (same : ∀ p ∈ I.points, e.base p = d.base p) :
    DraftRep e r I H u k h := by
  obtain ⟨x,g,l,dir,cost⟩ := rep.layout
  refine ⟨x,g,l,⟨?_,?_,?_⟩,cost⟩
  · intro p m
    rw [same p m]
    exact dir.outside p m
  · intro p mp q mq eq
    exact dir.inj mp mq ((same p mp).symm.trans (eq.trans (same q mq)))
  intro v m a ma
  obtain ⟨p,eq⟩ := dir.realBase v m a ma
  exact ⟨p,eq.trans (same _ p).symm⟩

end DraftRep

def reclaimDraftRoutine : Routine R_core 10 := dispose.bank spare

theorem reclaimDraft_runs {d r I H u k h} (s : Store R_core 10) (f : Heap)
    (rep : DraftRep d r I H u k h) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (top : s.reg ⟨9,by have := hregs; omega⟩ = .ptr r) :
    ∃ t w, reclaimDraftRoutine.Runs s t w s.size ∧ t.heap = f ∧ w ≤ C_core*(1+h.keys.card) := by
  obtain ⟨_,g,_⟩ := rep.layout
  have cur : (s.base (K:=spare) (R:=35)).reg 9 = .ptr r := top
  obtain ⟨t,go,out⟩ := dispose_runs (s.base (K:=spare) (R:=35))
    (by rw [cur]; exact g.partition) heap sep
  have run := dispose.bank_runs (s.extra (K:=spare) (R:=35)) go
  rw [Store.extend_base (R:=35) (K:=spare) s] at run
  exact ⟨_,_,run,out,Nat.mul_le_mul_right _ ((show core.rate+2 ≤ core.rate+80 by omega).trans bound.property.2.1)⟩

end DCH.Unified.Merger.DisjointCore
