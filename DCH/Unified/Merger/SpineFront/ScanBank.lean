module
public import DCH.Unified.Merger.SpineFront.ScanLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Release TaggedLane Extract

def selectPins := Routine.seq (main 19) (rCopy (linkPort 34) (main 105)) (chooseGuards.bank R_win)

variable {m y : Full} {xs : List Point} {x : Data} {a : Anchors} {lo hi : Loc}
  {patch owned ext dst f : Heap} {vs : List Loc} {root : ℕ} {b : Bool} {gone : Finset Cut}
  {pkt : Word} {l r : Row}

theorem selectPins_runs
    (step : CutStep root x b gone (core y) (core m) owned ext dst (patch ∪ f))
    (kf : patch.Disjoint f) (ready : PacketReady x a lo hi xs patch vs m)
    (cand : Candidates (bank (core m)) x lo a.pivot hi pkt)
    (left : dst.lookup lo.addr = some l) (lc : l 2 = .ptr lo.cache)
    (right : dst.lookup hi.addr = some r) (rc : r 2 = .ptr hi.cache) :
    ∃ t, selectPins.Runs m t (20*xs.length+18) m.size ∧ t.heap = m.heap ∧
      Preserved (core m) (core t) ∧ (core t).reg 106 = .ptr (westGuard lo hi vs).cache ∧
      (core t).reg 107 = .ptr (eastGuard lo hi vs).cache ∧ aux t = aux m := by
  obtain ⟨e,ends⟩ := ready.ends
  obtain ⟨_,_,frame⟩ := patchSplit step.split step.apart kf
  have part := (step.split.swap step.apart).1
  have top : m.reg (linkPort 34) = after vs := by
    have eq : after vs = front (vs.map Loc.node) := by cases vs <;> rfl
    rw [eq]
    change (mainBank (aux m)).reg 34 = _
    generalize (vs.map Loc.node) = ns at *
    generalize (vs.map Loc.addr) = ls at ends
    cases ends with
    | empty h => exact h
    | segment ready _ _ _ first _ => exact ready.1.trans first.symm
  let w := m.put (main 105) (m.reg (linkPort 34))
  have eq : (core w).reg 105 = after vs := by
    have e : w.reg (main 105) = m.reg (linkPort 34) := by simp [w,Store.put]
    exact e.trans top
  obtain ⟨z,go,hp,save,west,east⟩ := chooseGuards_runs (s:=core w) ready.tagged ready.assets
    (fun v mv => by obtain ⟨_,lk,ptr,_⟩ := ready.pointers.rows v mv; exact ⟨_,lk,ptr⟩) frame eq cand.before cand.after (part.read left) lc (part.read right) rc cand.west cand.east
  let extra := w.extra (R:=140) (K:=R_win)
  let t := z.extend extra
  have two := chooseGuards.bank_runs extra go
  rw [show (core w).extend extra = w from Store.extend_base _] at two
  have one := rCopy_runs m (linkPort 34) (main 105)
  have len : vs.length = xs.length := by simpa [packet] using congrArg List.length ready.points
  have back : core t = z := Store.base_extend ..
  have hold : t.heap = m.heap := hp
  refine ⟨t,(Routine.seq_runs (main 19) one two).mono (by omega) (max_le le_rfl le_rfl),
    hold,?_,by rw [back];exact west,by rw [back];exact east,?_⟩
  · rw [back]
    intro i m
    have ne : main i ≠ main 105 := by
      intro e;have q : i.val = 105 := congrArg Fin.val e;unfold safe at m;omega
    exact (save i m).trans (Function.update_of_ne ne ..)
  apply Store.mk.injEq .. |>.mpr
  refine ⟨?_,hold⟩
  funext j
  simp only [Function.comp_apply]
  have eqv : scratch j = Fin.natAdd 140 j := rfl
  rw [eqv]
  have ne : Fin.natAdd 140 j ≠ main 105 := (ne_main 105 j).symm
  simp [t,Store.extend,extra,Store.extra,w,Store.put,ne]

end DCH.Unified.Merger.SpineFront
