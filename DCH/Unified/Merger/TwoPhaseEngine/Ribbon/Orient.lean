module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Inspect
import Mathlib.Tactic

/-! Finish a raw edge at its unmarked endpoint, or continue from there. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

def orient (r r' w : Fin 32) : Machine :=
  .seq (port 27) (checkOrient w)
    (ifEq (port 14) (port 31) ((setCurStep w).toRoutine (port 27))
      ((setEdgeStep r r').toRoutine (port 27)))

theorem Probe.orient_runs {w : Fin 32} {v : Loc} {cont : State → Prop}
    (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b)
    (mv : v ∈ x.lane sd)
    (face : Across back T H (a.eval τ) (b.eval τ) P (v.eval τ))
    (under : Below back cert τ j₀ P) (side : axis back cert.origin.1 ≤ axis back (v.eval τ).1)
    (safe : r'.val ≠ 28) (i : 16 ≤ r.val) (i' : 16 ≤ r'.val) (iw : 16 ≤ w.val)
    (lo : s.reg (port r) = .ptr a.addr) (hi : s.reg (port r') = .ptr b.addr)
    (end_ : s.reg (port w) = .ptr v.addr)
    (rest : ∀ t, LoopRegs t v → Below back cert τ j₀ (v.eval τ) → cont t) :
    Good (orient r r' w) s cutTailFee (Result x sd back τ cert j₀ cont) := by
  obtain ⟨u,first,keep,bit⟩ := checkOrient_runs (d:=j₀.line) iw arm.regs.2.1 arm.regs.2.2.1 end_
    (link_of_mem mv probe.surface.lane.pin) (Refine.cache_tag probe.ends.1)
    (Refine.cache_tag probe.ends.2) (probe.surface.lane.pin.caches _ mv) arm.sub
  have orient_iff := probe.signs.orient_iff probe.ends probe.setup.edge.2.2.1 mv
  cases eq : Shadow.accepts true (decidePred polyOrient ![j₀.line.a.point,j₀.line.b.point,v.point])
  · have miss : Below back cert τ j₀ (v.eval τ) := by
      intro _
      exact lt_of_not_ge fun h => by have e := orient_iff.mpr h;rw [eq] at e;contradiction
    obtain ⟨t,go,hp,sv,rr,lp⟩ := setCur_runs (arm.keep keep).regs ((keep.2.2 w iw).trans end_)
    have yes : u.reg (port 14) = u.reg (port 31) := by
      rw [bit,eq,keep.2.2 _ (by decide),arm.regs.2.2.2]; rfl
    exact ⟨t,(Routine.seq_runs (port 27) first (ifEq_true yes go)).mono (by unfold cutTailFee;omega)
      (by simp [Store.size,keep.1]),hp.trans keep.1,sv.trans keep.2.1,rr,.inr (rest _ lp miss)⟩
  obtain ⟨t,go,hp,sv,got⟩ := probe.on_edge (arm.keep keep) pair face under
    ⟨side,orient_iff.mp eq⟩ safe ((keep.2.2 r i).trans lo) ((keep.2.2 r' i').trans hi) cont
  have no : u.reg (port 14) ≠ u.reg (port 31) := by
    rw [bit,eq,keep.2.2 _ (by decide),arm.regs.2.2.2]; decide
  exact ⟨t,(Routine.seq_runs (port 27) first (ifEq_false no go)).mono (by unfold cutTailFee;omega)
    (by simp [Store.size,keep.1]),hp.trans keep.1,sv.trans keep.2.1,got⟩

def tail (l r guard mark : Fin 32) : Machine :=
  .seq (port 27) ((Step.read (port guard) 7 (port 0)).toRoutine (port 27))
    (ifEq (port 0) (port 31) (orient l r guard) ((setCurStep mark).toRoutine (port 27)))

theorem Probe.tail_runs {guard mark : Fin 32} {v w : Loc} {cont : State → Prop}
    (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b)
    (mv : v ∈ x.lane sd)
    (face : v.shortcut = none → Across back T H (a.eval τ) (b.eval τ) P (v.eval τ))
    (under : Below back cert τ j₀ P) (side : axis back cert.origin.1 ≤ axis back (v.eval τ).1)
    (safe : r'.val ≠ 28) (i : 16 ≤ r.val) (i' : 16 ≤ r'.val)
    (ig : 16 ≤ guard.val) (im : 16 ≤ mark.val)
    (lo : s.reg (port r) = .ptr a.addr) (hi : s.reg (port r') = .ptr b.addr)
    (end_ : s.reg (port guard) = .ptr v.addr) (point : s.reg (port mark) = .ptr w.addr)
    (rest : v.shortcut = none → ∀ t, LoopRegs t v → Below back cert τ j₀ (v.eval τ) → cont t)
    (marked : v.shortcut ≠ none → ∀ t, LoopRegs t w → cont t) :
    Good (tail r r' guard mark) s (cutTailFee+3) (Result x sd back τ cert j₀ cont) := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem mv
  obtain ⟨row,rd,_,_,_,owner⟩ := probe.surface.lane.pin.links pre v post eq
  have isNil : row 7 = .nil ↔ v.shortcut = none := by
    rcases owner with own|⟨tag,_,_,_,_,_,_,nv,_⟩
    · rw [own]; cases v.shortcut <;> simp [JoinDelete.optPtr]
    simp [tag,nv]
  let u := s.put (port 0) (row 7)
  have rd' : ((Step.read (port guard) 7 (port 0)).toRoutine (port 27)).Runs s u 1 s.size :=
    (Step.sound _ _ (by simp [Step.exec,end_,arm.sub _ _ rd,u])).1
  have keep : KeepHigh s u := by
    refine ⟨rfl,?_,?_⟩
    · funext j;simp [u,Store.put,Fusion.reg_saved,apart]
    intro j hj
    simp (disch := apply Fusion.ports; omega) [u,Store.put]
  have eq : u.reg (port 0) = u.reg (port 31) ↔ v.shortcut = none := by
    rw [keep.2.2 31 (by decide),arm.regs.2.2.2,←isNil]
    simp [u,Store.put]
  by_cases cl : v.shortcut = none
  · obtain ⟨t,go,hp,sv,q⟩ := probe.orient_runs (arm.keep keep) pair mv (face cl) under side
      safe i i' ig ((keep.2.2 _ i).trans lo) ((keep.2.2 _ i').trans hi)
      ((keep.2.2 _ ig).trans end_) (rest cl)
    exact ⟨t,(Routine.seq_runs (port 27) rd' (ifEq_true (eq.mpr cl) go)).mono (by omega)
      (by simp [Store.size,keep.1]),hp.trans keep.1,sv.trans keep.2.1,q⟩
  obtain ⟨t,go,hp,sv,rr,lp⟩ := setCur_runs (arm.keep keep).regs ((keep.2.2 _ im).trans point)
  exact ⟨t,(Routine.seq_runs (port 27) rd' (ifEq_false (mt eq.mp cl) go)).mono
    (by unfold cutTailFee;omega) (by simp [Store.size,keep.1]),
    hp.trans keep.1,sv.trans keep.2.1,rr,.inr (marked cl _ lp)⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
