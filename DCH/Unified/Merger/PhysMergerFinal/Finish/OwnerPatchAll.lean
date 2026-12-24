module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchRun
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Service
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open Start.Ticket (caption atEnd Eligible Captured)
open TieBookWrapper (Row)
variable {s t : Bank} {v : Saved} {g h f : Heap} {i : ℕ} {d : Bool} {j : Fin 6} {x : Data}

variable {dest : Map} {ps : List Key} {p : Key}

def Consistent (v : Saved) (dest : Map) :=
  ∀ p q, enabled v p → enabled v q → dest p = dest q →
    v (caption p.2 2) = v (caption q.2 2) ∧ v (caption p.2 3) = v (caption q.2 3)

theorem Effect.unique (a : Effect h g v dest ps) (b : Effect h f v dest ps)
    (agree : Consistent v dest) : g = f := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : hit v dest ps i
  · obtain ⟨p,_,up,hp,_,r,one,l,lo,hi,same⟩ := a.wrote i m
    obtain ⟨q,_,uq,hq,_,s,two,k,first,last,keep⟩ := b.wrote i m
    cases Option.some.inj (one.symm.trans two)
    obtain ⟨ll,rr⟩ := agree p q up uq (hp.trans hq.symm)
    rw [l,k]
    apply congrArg some
    funext j
    by_cases e : j = 6
    · subst j
      exact (lo.trans ll).trans first.symm
    by_cases t : j = 7
    · subst j
      exact (hi.trans rr).trans last.symm
    exact (same _ e t).trans (keep _ e t).symm
  exact (a.off i m).trans (b.off i m).symm

theorem Effect.delivery (a : Effect h g v dest ps) : Repair.DeliveryRows h g := by
  refine ⟨a.keys,?_⟩
  intro i r lk
  obtain ⟨_,old⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (a.keys ▸
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)))
  obtain ⟨_,rd,eq⟩ := a.record old
  cases Option.some.inj (lk.symm.trans rd)
  exact ⟨_,old,fun j lt => (eq _ (by omega) (by omega)).symm⟩

def Returns (v : Saved) (h g : Heap) :=
  ∀ s : Bank, log s = v → ∀ {extra}, Split s.heap h extra →
    ∃ t, (scan keys).Runs s t 169 s.size ∧ Split t.heap g extra

theorem run (ready : Ready h v dest) (agree : Consistent v dest) :
    ∃ g, Effect h g v dest keys ∧ Returns v h g := by
  let s : Bank := ⟨fun i => if l : i.val < 64 then v ⟨i.val,l⟩ else .nil,h⟩
  have eq : log s = v := by
    funext i
    exact dite_eq_left i.isLt
  have whole : Split h h ∅ := ⟨Finmap.union_empty.symm,fun _ _ => Finmap.notMem_empty⟩
  obtain ⟨_,g,_,_,steps⟩ := scan_runs keys ready (s:=s) whole eq
  refine ⟨g,steps,?_⟩
  intro s' e f sp
  obtain ⟨t,_,go,done,eff⟩ := scan_runs keys ready sp e
  rw [eff.unique steps agree] at done
  exact ⟨t,go.mono (by simp [keys]) le_rfl,done⟩

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
