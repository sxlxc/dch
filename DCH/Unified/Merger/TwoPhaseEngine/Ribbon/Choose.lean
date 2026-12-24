module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Full
import Mathlib.Tactic

/-! One scan iteration examines the next visible point or the two corners of the next run. -/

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

open DisjointCoreCreate.Bridge (Consecutive)
variable {u v w m n : Loc} {R : State → Prop}

def direct (back : Bool) : Machine :=
  orient (if back then 20 else 19) (if back then 19 else 20) 20

def choose (back : Bool) : Machine :=
  .seq (port 27) ((Step.read (port 20) 7 (port 25)).toRoutine (port 27))
    (ifEq (port 25) (port 31) (direct back)
      (.seq (port 27) (loadCutStep.toRoutine (port 27)) (full back)))

def Moved (x : Data) (sd back : Bool) (τ : Params) (cert : PointCertificate S T H)
    (j : ColumnRay.Shot) (a : Loc) (P : Point) :=
  Result x sd back τ cert j (Advance x sd back τ cert j (Progress back cert τ a P))

theorem Probe.direct_runs (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (adj : Pair (x.lane sd) back a u)
    (mark : Mark x sd back τ a P) (under : Below back cert τ j₀ P)
    (side : axis back cert.origin.1 ≤ col τ back u) (clear : u.shortcut = none)
    (lo : s.reg (port 19) = .ptr a.addr) (hi : s.reg (port 20) = .ptr u.addr) :
    Good (direct back) s cutTailFee (Moved x sd back τ cert j₀ a P) := by
  have edge := mark.edge probe.surface adj
  have lt := adj.lt probe.surface
  have eq : P = a.eval τ ∧ a.shortcut = none := by
    cases mark with
    | clear _ cl => exact ⟨rfl,cl⟩
    | between pr _ _ _ not_clear =>
      exact (not_clear ((pr.same probe.surface adj).symm ▸ clear)).elim
  have next (t : State) (lp : LoopRegs t u) (low : Below back cert τ j₀ (u.eval τ)) :
      Advance x sd back τ cert j₀ (Progress back cert τ a P) t :=
    ⟨_,_,lp,⟨.clear adj.mem.2 clear,low,.inl side⟩,lt,by rw [eq.1];exact lt,.inr eq.2⟩
  cases back
  · exact probe.orient_runs arm adj adj.mem.2 (probe.surface.edge adj edge (.clear clear)) under
      side (by decide) (by decide) (by decide) (by decide) lo hi hi next
  exact probe.orient_runs arm adj adj.mem.2 (probe.surface.edge adj (.clear clear) edge)
    under side (by decide) (by decide) (by decide) (by decide) hi lo hi next

theorem Surface.unique (srf : Surface x sd f τ T H) : (x.lane sd).Nodup := by
  have h := upperChain_increasing T
  rw [←srf.lane.chain.order,List.pairwise_map] at h
  exact h.imp fun lt eq => lt.ne (congrArg (fun v => (v.eval τ).1) eq)

theorem Surface.read_next (srf : Surface x sd f τ T H)
    (adj : Pair (x.lane sd) back a u) (_mark : Mark x sd back τ a P) :
    ∃ r, f.lookup u.addr = some r ∧ r 7 = JoinDelete.optPtr u.shortcut := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem adj.mem.2
  obtain ⟨row,read,_,_,_,sc⟩ := srf.lane.pin.links pre u post eq
  refine ⟨row,read,?_⟩
  have diff : a.shortcut ≠ u.shortcut ∨ a.shortcut = none := by
    cases _mark with
    | clear _ cl => exact .inr cl
    | between pr _ own ne _ =>
      obtain rfl := pr.same srf adj
      exact .inl (by rw [own];exact Ne.symm ne)
  have bad : ¬ (row 7 = .scalar 1 ∧ u.shortcut ≠ none ∧ a.shortcut = u.shortcut) :=
    fun h => diff.elim (fun ne => ne h.2.2) (fun cl => h.2.1 (h.2.2.symm.trans cl))
  cases back
  · exact (sc.left srf.unique adj).resolve_right bad
  exact (sc.right srf.unique adj).resolve_right bad

theorem Probe.choose_runs (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (adj : Pair (x.lane sd) back a u)
    (mark : Mark x sd back τ a P) (under : Below back cert τ j₀ P)
    (side : axis back cert.origin.1 ≤ col τ back u)
    (lo : s.reg (port 19) = .ptr a.addr) (hi : s.reg (port 20) = .ptr u.addr) :
    Good (choose back) s (Wing.cutFee back + 20) (Moved x sd back τ cert j₀ a P) := by
  obtain ⟨row,read,pointer⟩ := probe.surface.read_next adj mark
  let y := s.put (port 25) (JoinDelete.optPtr u.shortcut)
  have load : ((Step.read (port 20) 7 (port 25)).toRoutine (port 27)).Runs s y 1 s.size :=
    (Step.sound _ _ (by simp [Step.exec,hi,arm.sub _ _ read,pointer,y])).1
  have keep : saved y = saved s := by funext i;simp [y,Store.put,Fusion.reg_saved,apart]
  have ry : Armed f j₀ y := by
    refine ⟨⟨?_,?_,?_,?_⟩,arm.sub⟩
    all_goals simp (disch := apply Fusion.ports;decide)
      [y,Store.put,arm.regs.1,arm.regs.2.1,arm.regs.2.2.1,arm.regs.2.2.2]
  have own : y.reg (port 25) = JoinDelete.optPtr u.shortcut := by simp [y,Store.put]
  cases eq : u.shortcut with
  | none =>
    have yes : y.reg (port 25) = y.reg (port 31) := by rw [own,eq,ry.regs.2.2.2];rfl
    obtain ⟨t,go,hp,sv,m⟩ := probe.direct_runs ry adj mark under side eq
      (by simp (disch := apply Fusion.ports;decide) [y,Store.put,lo])
      (by simp (disch := apply Fusion.ports;decide) [y,Store.put,hi])
    exact ⟨t,(Routine.seq_runs (port 27) load (ifEq_true yes go)).mono
      (by unfold Wing.cutFee;omega) (by simp [Store.size,y,Store.put]),hp,sv.trans keep,m⟩
  | some i =>
    obtain ⟨k,mk,rfl⟩ := probe.surface.lane.pin.owner _ adj.mem.2 _ eq
    obtain ⟨l,p,v,b,run⟩ := probe.surface.run back mk
    obtain ⟨rfl,rfl⟩ := run.starts probe.surface adj mark eq
    have no : y.reg (port 25) ≠ y.reg (port 31) := by
      rw [own,eq,ry.regs.2.2.2];simp [JoinDelete.optPtr]
    obtain ⟨t,go,hp,sv,m⟩ := probe.load ry run (by rw [own,eq];rfl)
      (fun _ az ld => probe.full_runs az run ld mark under side)
    exact ⟨t,(Routine.seq_runs (port 27) load (ifEq_false no go)).mono
      (by omega) (by simp [Store.size,y,Store.put]),hp,sv.trans keep,m⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
