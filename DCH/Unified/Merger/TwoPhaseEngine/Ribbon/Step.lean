module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Choose
import Mathlib.Tactic

/-! Test one more visible interval or report a terminal wall. -/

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

def step (back : Bool) : Machine :=
  .seq (port 27) ((Step.read (port 19) (if back then 3 else 1) (port 20)).toRoutine (port 27))
    (ifEq (port 20) (port 31) (setWallStep.toRoutine (port 27)) (choose back))

theorem Probe.step_runs {cur : Loc} (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (ptr : s.reg (port 19) = .ptr cur.addr) (mark : Mark x sd back τ cur P)
    (under : Below back cert τ j₀ P)
    (pos : axis back cert.origin.1 ≤ axis back P.1 ∨
      ∃ v, Pair (x.lane sd) back cur v ∧ axis back cert.origin.1 ≤ col τ back v) :
    Good (step back) s (Wing.stepFee back) (Moved x sd back τ cert j₀ cur P) := by
  have surf := probe.surface
  have p := probe.setup
  have rr := arm.regs
  have sub := arm.sub
  have mem : cur ∈ ColumnRay.order back (x.lane sd) := by
    cases back <;> simpa [ColumnRay.order] using mark.mem
  obtain ⟨pre,suf,eq⟩ := List.append_of_mem mem
  have hlane : if back then x.lane sd = suf.reverse ++ cur :: pre.reverse else x.lane sd = pre ++ cur :: suf := by
    cases back <;> [exact eq; simpa [ColumnRay.order] using congrArg List.reverse eq]
  have mCur : cur ∈ x.lane sd := by cases back <;> [rw [hlane]; rw [hlane]] <;> simp
  have ⟨rowC, rdC, nxtC, _, prvC, _⟩ : ∃ row, f.lookup cur.addr = some row ∧
      row 1 = Direct.first (if back then pre.reverse else suf) ∧ row 2 = .ptr cur.cache ∧
      row 3 = Direct.last (if back then suf.reverse else pre) ∧ True := by
    cases back
    · obtain ⟨r,a,b,c,d,_⟩ := surf.lane.pin.links pre cur suf hlane
      exact ⟨r,a,b,c,d,trivial⟩
    obtain ⟨r,a,b,c,d,_⟩ := surf.lane.pin.links suf.reverse cur pre.reverse hlane
    exact ⟨r,a,b,c,d,trivial⟩
  have r1 : ((Step.read (port 19) (if back then 3 else 1) (port 20)).toRoutine (port 27)).Runs s
      (s.put (port 20) (if back then Direct.last suf.reverse else Direct.first suf)) 1 s.size :=
    (Step.sound _ _ (by cases back <;> simp [Step.exec, ptr, sub _ _ rdC, nxtC, prvC])).1
  cases hsuf : suf with
  | nil =>
    rw [hsuf, show (if back then Direct.last ([] : List Loc).reverse else Direct.first []) = .nil by cases back <;> rfl] at r1
    let u := s.put (port 20) .nil
    have eqNil : u.reg (port 20) = u.reg (port 31) := by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.2.2]
    have rru : RayRegs u j₀ := ⟨by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.1], by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.1],
      by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.2.1], by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.2.2]⟩
    obtain ⟨t, rW, ht, st, rrt, hrt⟩ := setWall_runs rru (by simp (disch := apply Fusion.ports; decide) [u, Store.put, ptr]) (link_of_mem mCur surf.lane.pin) sub
    have ext : ∀ z ∈ UpperChain T, if back then (cur.eval τ).1 ≤ z.1 else z.1 ≤ (cur.eval τ).1 := by
      have ord := upperChain_increasing T; rw [← surf.lane.chain.order] at ord
      intro z mz; rw [← surf.lane.chain.order] at mz
      cases back <;> simp only [↓reduceIte, Bool.false_eq_true, hsuf] at hlane ⊢ <;> rw [hlane, List.map_append, List.map_cons] at ord mz
      · exact (List.mem_append.mp mz).elim (fun m => ((List.pairwise_append.mp ord).2.2 _ m _ List.mem_cons_self).le) (fun m => by rw [List.mem_singleton.mp m])
      · simp at ord mz; exact mz.elim (fun e => e ▸ le_rfl) (fun ⟨a, ma, e⟩ => e ▸ (ord.1 a ma).le)
    have terminal : ∀ z ∈ UpperChain T, axis back z.1 ≤ col τ back cur := by
      intro z m
      have h := ext z m
      cases back <;> simpa [axis,col] using h
    have impossible {v} (adj : Pair (x.lane sd) back cur v) : False :=
      (adj.lt surf).not_ge (terminal _ (mem_upperChain.mpr (surf.vertex adj.mem.2)))
    have same : P = cur.eval τ := by
      cases mark with
      | clear => rfl
      | between adj _ _ _ _ => exact (impossible adj).elim
    have ab := under (pos.resolve_right (fun ⟨v,adj,_⟩ => impossible adj))
    have le := pos.resolve_right (fun ⟨v,adj,_⟩ => impossible adj)
    have hit := (mark.vertex surf).1
    subst P
    have side : if back then (cur.eval τ).1 ≤ cert.origin.1 else cert.origin.1 ≤ (cur.eval τ).1 := by
      cases back <;> simpa [axis] using le
    exact ⟨t, (Routine.seq_runs (port 27) r1 (ifEq_true eqNil rW)).mono (by unfold Wing.stepFee Wing.cutFee cutTailFee; omega)
      (by simp [Store.size, u, Store.put]), ht, st.trans (by funext i; simp [u, Store.put, Fusion.reg_saved, apart]), rrt,
      .inl ⟨cur, none, none, hrt, exit_wall p.edge p.origin ext side (extreme_span _ hit) (by rw [extreme_height _ hit]; exact ab.le), by simp, by
        apply RayHit.wall
        cases back <;> simp [hsuf] at hlane <;> simp [hlane]⟩⟩
  | cons nxt rest =>
    rw [hsuf, show (if back then Direct.last (nxt :: rest).reverse else Direct.first (nxt :: rest)) = .ptr nxt.addr by cases back <;> simp [Direct.first, Direct.last, front, JoinDelete.optPtr]] at r1
    let u := s.put (port 20) (.ptr nxt.addr)
    have neNil : u.reg (port 20) ≠ u.reg (port 31) := by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.2.2]
    have pair : Pair (x.lane sd) back cur nxt := by
      cases back <;> [exact ⟨pre, rest, by simpa [hsuf] using hlane⟩; exact ⟨rest.reverse, pre.reverse, by simpa [hsuf] using hlane⟩]

    have side : axis back cert.origin.1 ≤ col τ back nxt := by
      rcases pos with le | ⟨v,adj,le⟩
      · exact le.trans (mark.before surf pair)
      rw [pair.same surf adj]
      exact le
    have ru : Armed f j₀ u := by
      refine ⟨⟨?_,?_,?_,?_⟩,sub⟩
      all_goals simp (disch := apply Fusion.ports;decide)
        [u,Store.put,rr.1,rr.2.1,rr.2.2.1,rr.2.2.2]
    obtain ⟨t,go,hp,sv,got⟩ := probe.choose_runs ru pair mark under side
      (by simp (disch := apply Fusion.ports;decide) [u,Store.put,ptr])
      (by simp [u,Store.put])
    exact ⟨t,(Routine.seq_runs (port 27) r1 (ifEq_false neNil go)).mono
      (by unfold Wing.stepFee; omega) (by simp [Store.size,u,Store.put]),
      hp,sv.trans (by funext i;simp [u,Store.put,Fusion.reg_saved,apart]),got⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
