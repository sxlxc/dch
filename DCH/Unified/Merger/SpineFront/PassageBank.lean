module
public import DCH.Unified.Merger.SpineFront.PassageChoice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Release TaggedLane Extract SymbolicApply
namespace Passage

def selectPassage := Routine.seq (main 19) (rCopy (linkPort 34) (main 105)) (choose.bank R_win)

variable {m y : Full} {xs : List Point} {x : Data} {a : Anchors} {lo hi : Loc}
  {patch owned ext dst f : Heap} {vs : List Loc} {root : ℕ} {b : Bool} {gone : Finset Cut}
  {pkt : Word} {l r : Row}

theorem selectPassage_runs
    (step : CutStep root x b gone (core y) (core m) owned ext dst (patch ∪ f))
    (kf : patch.Disjoint f) (ready : PacketReady x a lo hi xs patch vs m)
    (cand : Candidates (bank (core m)) x lo a.pivot hi pkt)
    (left : dst.lookup lo.addr = some l) (lc : l 2 = .ptr lo.cache)
    (right : dst.lookup hi.addr = some r) (rc : r 2 = .ptr hi.cache) :
    ∃ t, selectPassage.Runs m t (34*xs.length+49) m.size ∧ t.heap = m.heap ∧
      Same (core m) (core t) ∧ (core t).reg 111 = value (picked lo a.pivot hi vs false) ∧
      (core t).reg 112 = value (picked lo a.pivot hi vs true) ∧ aux t = aux m := by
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
  obtain ⟨z,go,hp,save,west,east⟩ := choose_runs (s:=core w) ready.tagged ready.assets
    (fun v mv => by obtain ⟨_,lk,ptr,_⟩ := ready.pointers.rows v mv; exact ⟨_,lk,ptr⟩) frame eq cand.before cand.after (part.read left) lc (part.read right) rc cand.west cand.east cand.center
  let extra := w.extra (R:=140) (K:=R_win)
  let t := z.extend extra
  have two := choose.bank_runs extra go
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
      intro e;have q : i.val = 105 := congrArg Fin.val e;unfold saved at m;omega
    exact (save i m).trans (Function.update_of_ne ne ..)
  apply Store.mk.injEq .. |>.mpr
  refine ⟨?_,hold⟩
  funext j
  simp only [Function.comp_apply]
  have eqv : scratch j = Fin.natAdd 140 j := rfl
  rw [eqv]
  have ne : Fin.natAdd 140 j ≠ main 105 := (ne_main 105 j).symm
  simp [t,Store.extend,extra,Store.extra,w,Store.put,ne]

def pair := Routine.seq (main 19) selectPins selectPassage

theorem pair_runs
    (step : CutStep root x b gone (core y) (core m) owned ext dst (patch ∪ f))
    (kf : patch.Disjoint f) (ready : PacketReady x a lo hi xs patch vs m)
    (cand : Candidates (bank (core m)) x lo a.pivot hi pkt)
    (left : dst.lookup lo.addr = some l) (lc : l 2 = .ptr lo.cache)
    (right : dst.lookup hi.addr = some r) (rc : r 2 = .ptr hi.cache) :
    ∃ t, pair.Runs m t (54*xs.length+68) m.size ∧ t.heap = m.heap ∧
      Preserved (core m) (core t) ∧
      (core t).reg 106 = .ptr (westGuard lo hi vs).cache ∧
      (core t).reg 107 = .ptr (eastGuard lo hi vs).cache ∧
      (core t).reg 111 = value (picked lo a.pivot hi vs false) ∧
      (core t).reg 112 = value (picked lo a.pivot hi vs true) ∧ aux t = aux m := by
  obtain ⟨v,one,hp,save,west,east,ports⟩ := selectPins_runs step kf ready cand left lc right rc
  have back : bank (core v) = bank (core m) :=
    funext fun j => save (Fin.natAdd 124 j) (.inr (by simp;omega))
  have same : (core v).heap = (core m).heap := hp
  have sz : v.size = m.size := by simp only [Store.size,hp]
  have next : CutStep root x b gone (core y) (core v) owned ext dst (patch ∪ f) := by
    refine {step with
      split := by rw [same];exact step.split
      keys := by rw [same];exact step.keys
      size := by rw [show (core v).size = (core m).size from sz];exact step.size
      keep := fun i n h => (save i h).trans (step.keep i n h)}
  have loaded : PacketReady x a lo hi xs patch vs v := by
    refine {ready with ends := by rw [ports];exact ready.ends
                       nil := by rw [ports];exact ready.nil
                       flag := by
                         change (aux v).reg (markBank centerAliveReg) = _
                         rw [ports];exact ready.flag}
  obtain ⟨t,two,hp',keep,L,R,extra⟩ :=
    selectPassage_runs next kf loaded (back.symm ▸ cand) left lc right rc
  exact ⟨t,(Routine.seq_runs (main 19) one two).mono (by omega) (max_le le_rfl sz.le),
    hp'.trans hp,fun i m => (keep.safe i m).trans (save i m),
    (keep 106 (by unfold saved;decide)).trans west,(keep 107 (by unfold saved;decide)).trans east,
    L,R,extra.trans ports⟩

end Passage
end DCH.Unified.Merger.SpineFront
