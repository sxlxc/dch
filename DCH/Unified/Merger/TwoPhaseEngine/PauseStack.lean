module
public import DCH.Unified.Merger.TwoPhaseEngine.PauseLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreTwoPhase CertRefine Archive Fusion
open TieBookWrapper (Heap Row)
open PerturbCmp
open scoped Classical

variable {h g : Heap} {b : Bool} {w : Word} {zs : List SiteData} {i : ℕ}

theorem push_below (stack : Pushed b g w h zs) (off : i ∉ h) (r : TieBookWrapper.Row) :
    Pushed b (g.insert i r) w (h.insert i r) zs := by
  induction stack with
  | nil => exact .nil
  | @cons a h w z zs sep fresh lo hi shape tree paths tail ih =>
    have before : i ∉ (z.storage ∪ a).insert z.addr (heldRow z w) := by
      intro mem
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mem
      exact off (Finmap.mem_of_lookup_eq_some (tail.contains _ _ lk))
    rw [Finmap.mem_insert,Finmap.mem_union,not_or,not_or] at before
    have inc := Divide.include_insert before.2.2 r
    have apart : z.storage.Disjoint (a.insert i r) := rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm sep) before.2.1)
    refine .cons apart ?_ (inc _ _ lo) (inc _ _ hi) shape tree (paths.mono inc) ?_
    · simp only [Finmap.mem_union,Finmap.mem_insert,not_or] at fresh ⊢
      exact ⟨fresh.1,Ne.symm before.1,fresh.2⟩
    rw [rows_union_comm apart,←Finmap.insert_union,rows_union_comm (rows_disjoint_comm sep),
      Finmap.insert_insert_of_ne _ before.1]
    exact ih off

private theorem overwrite {r : TieBookWrapper.Row} (lk : h.lookup i = some r) : h.insert i r = h := by
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j = i
  · subst j;rw [Finmap.lookup_insert,lk]
  exact Finmap.lookup_insert_of_ne _ eq

variable {s t : State} {y : SiteData} {S T : Finset Point} {H : Finset Shortcut}
  {j : Refine.Job S T H} {x : Data} {τ : Params} {q : PayloadQuery j.state j.a j.d}
  {stop : PayloadPause q}

theorem Parked.stack (park : Parked x b τ (Phase.ready s w) t j w y stop)
    (pushed : Pushed (!b) g .nil s.heap (zs ++ [j.z])) (empty : j.z.entries = []) :
    ∃ f, Seed.Contains g f ∧ Pushed (!b) f .nil t.heap zs := by
  obtain ⟨prior,tail,heap,_,fresh,lo,hi,_⟩ := pushed_last pushed
  have closed := (pushed.rows.1 j.z (by simp)).tree
  have bare : j.z.storage = ∅ := by
    have tr : ∃ c, SplitterFast.fastSplitter.closed j.z.handle j.z.entries c
        j.z.splitterPhi j.z.storage := ⟨_,closed⟩
    rw [empty] at tr
    exact (SplitterFast.closed_empty tr.choose_spec).2.2
  rw [bare,Finmap.empty_union] at heap fresh
  obtain ⟨_,_,cl,_,_,_,_,_,_,a,p,d,l,r,root,phi,o,_,sp,det,rfl,part⟩ := park
  have tr := cl.suspended.2
  change ∃ c, SplitterFast.fastSplitter.closed root j.z.entries c phi o at tr
  rw [empty] at tr
  have out := part.eq
  rw [(SplitterFast.closed_empty tr.choose_spec).2.2,Finmap.empty_union] at out
  have eq := sp.eq
  change s.heap.insert _ _ = _ at eq
  rw [bare,Finmap.empty_union,heap,Finmap.insert_insert] at eq
  subst a
  let u := siteRow (suspend j.z root phi ∅) (saved (Phase.ready s w) (arg 2)) (saved (Phase.ready s w) (arg 3))
  have back : t.heap = prior.insert j.z.addr u := by
    rw [out,Archive.clean]
    change (((prior.insert j.z.addr _).insert j.z.lo.addr (boundRow j.z.lo)).insert
      j.z.hi.addr (boundRow j.z.hi)).insert j.z.addr u = _
    have sub := Divide.include_insert fresh (siteRow j.z p d l r)
    rw [overwrite (sub _ _ lo),overwrite (sub _ _ hi),Finmap.insert_insert]
  have off : j.z.addr ∉ g := by
    intro m
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact fresh (Finmap.mem_of_lookup_eq_some (tail.contains _ _ lk))
  rw [back]
  exact ⟨_,Divide.include_insert off u,push_below tail fresh u⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
