module
public import DCH.Unified.Merger.DisjointCoreWindow.SideRoutine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open FingerTree24Mut (Step)
open Handoff (cell cells apart flags HeadFlags)
open Cursor (keys ranges)

def activateStep (d : Bool) : Step R_win 10 :=
  .seq Handoff.init (.seqList [.copy (win (head d)) (win 0),
    .const ((d.toNat+2 : ℕ) : ℝ) (cell 1),.const (d.toNat : ℝ) (cell 4)])

def activate (d : Bool) := (activateStep d).toRoutine (win 8)

variable {s t : Store R_win 10} {h g f : Heap} {zs : List SiteData} {table : Bool → Cursor.Ends}

structure Active (s t : Store R_win 10) (zs : List SiteData) (d : Bool) : Prop where
  ready : Handoff.Initialized (s.put (win 1) (s.reg (win (head d)))) t
  heads : ∀ b, t.reg (win (head b)) = front ((side zs b).map SiteData.addr)
  current : t.reg (win 0) = front ((side zs d).map SiteData.addr)
  headFlags : HeadFlags t (side zs d)
  allFlags : ∀ z ∈ side zs d, t.reg (cell 1) = {z with closed := true}.flags ∧
    t.reg (cell 4) = {z with closed := false}.flags

theorem activate_runs (heads : ∀ b, s.reg (win (head b)) = front ((side zs b).map SiteData.addr))
    (d : Bool) : ∃ t, (activate d).Runs s t 33 s.size ∧ t.heap = s.heap ∧ Active s t zs d := by
  obtain ⟨v,ev,hp,init⟩ := Handoff.init_exec s
  have save (b) : v.reg (win (head b)) = s.reg (win (head b)) := by
    simp only [Handoff.init,Step.seqList,Step.exec,Option.bind_some,Option.some.injEq] at ev
    subst v
    cases b <;> simp +decide [head,Store.put]
  let u := v.put (win 0) (v.reg (win (head d)))
  let t := (u.put (cell 1) (.scalar ((d.toNat+2 : ℕ) : ℝ))).put (cell 4) (.scalar d.toNat)
  have go : (activateStep d).exec s = some t := by rw [activateStep,Step.exec,ev];rfl
  have run : (activate d).Runs s t 33 s.size := (Step.sound _ _ go).1
  have same (i : Fin 35) (a : i ≠ 1) (b : i ≠ 4) : t.reg (cell i) = v.reg (cell i) := by
    simp [t,u,Store.put,mt Handoff.cells.mp a,mt Handoff.cells.mp b,Handoff.off (j:=0) i (by decide)]
  have low (i : Fin 124) (lt : i.val < 32) (ne : i ≠ 0) : t.reg (win i) = v.reg (win i) := by
    simp [t,u,Store.put,apart lt,show win i ≠ win 0 from mt Fin.castAdd_inj.mp ne]
  have cur : t.reg (win 0) = s.reg (win (head d)) := by
    simp [t,u,Store.put,apart (i:=0) (by decide),save]
  have all (z) (m : z ∈ side zs d) : (t.reg (cell 1),t.reg (cell 4)) = flags z := by
    obtain ⟨a,b,c⟩ := uniform m
    simp +decide [flags,SiteData.flags,a,b,c,t,Store.put,show cell 1 ≠ cell 4 by simp +decide [Handoff.cells]]
  have hf : HeadFlags t (side zs d) := fun z m => all z (List.mem_of_mem_head? m)
  refine ⟨t,run,hp,⟨?_,?_,cur.trans (heads d),hf,hf.all_iff.mpr (same_flags _ _)⟩⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [Store.put] using cur
    · exact (same _ (by decide) (by decide)).trans init.directory
    · exact (same _ (by decide) (by decide)).trans init.initial
    · exact (same _ (by decide) (by decide)).trans init.zero
    · exact (same _ (by decide) (by decide)).trans init.retired
    · exact (same _ (by decide) (by decide)).trans init.jobs
    · exact (same _ (by decide) (by decide)).trans init.retained
    · exact (same _ (by decide) (by decide)).trans init.forward
    · exact (same _ (by decide) (by decide)).trans init.previous
    · exact (same _ (by decide) (by decide)).trans init.events
    · exact (same _ (by decide) (by decide)).trans init.spans
    · exact ⟨(same _ (by decide) (by decide)).trans init.emit.1,
        (same _ (by decide) (by decide)).trans init.emit.2.1,
        (same _ (by decide) (by decide)).trans init.emit.2.2⟩
    exact ⟨(low _ (by decide) (by decide)).trans init.hull.1,
      (low _ (by decide) (by decide)).trans init.hull.2⟩
  intro b
  exact (low _ (by cases b <;> decide) (by cases b <;> decide)).trans ((save b).trans (heads b))

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
