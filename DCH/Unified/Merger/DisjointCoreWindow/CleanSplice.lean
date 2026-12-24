module
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
open DCH.JoinDelete.Physical (Directory)

structure CleanSplice (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point) (u : Name)
    (cost : ℕ) (b : Bool) (p : Point) (xs : List Point) (J : Inputs) (G : Finset Point)
    (flip : Bool) (pkt : Word) (h f : Heap) (x : Data) (a : Anchors) (lo hi : Loc)
    (t : Store R_win 10) : Prop where
  plan : RowPlan x a lo hi b flip xs J G
  selection : ∀ i, selected t i ↔ relevant x lo a.pivot hi i
  hull : (mainBank t).reg 20 = a.preHull ∧ (mainBank t).reg 21 = a.postHull
  state : ∃ v s y w saved tab,
    CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab ∧
    EditedRows D xs flip a (scrubIncident v (tab a.pivot)) w (saved ∪ f) (mainBank s) (mainBank y) ∧
    LinkedRows D b flip xs a lo hi (scrubIncident v (tab a.pivot)) w (saved ∪ f)
      (mainBank y) (mainBank t) ∧
    (mainBank t).reg 19 = (mainBank s).reg 19 ∧ (detailBank t).reg = (detailBank s).reg

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}

theorem cleanLane_runs (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (edit : PerturbedEdit I K b p xs J G flip) (input : Supplied D f pkt flip xs) :
    ∃ t, (spliceLaneRoutine flip).Runs s t (96*xs.length+87) (s.size+4*xs.length) ∧
      CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t := by
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  have packet : (mainBank s).reg 30 = pkt := (st.regs 30 (by decide)).trans st.stage.packet
  rw [← packet] at input
  obtain ⟨pivot,left,right⟩ := st.pivot
  obtain ⟨y,one,made,detail⟩ := editRowsRoutine_runs pivot st.heap st.nodes.1 ready.point
    (supplied_frame st.apart input)
  have plan := rowPlan ready edit
  have same (i : Fin 35) (l : 16 ≤ i.val) (r : i.val < 20) :=
    made.ports.other i l (.inl r) (by omega)
  obtain ⟨t,two,res,detail'⟩ := finishLaneRoutine_runs made plan.side st.heap.sep left right
    ⟨made.ports.lo.trans ready.near.lo,(same 17 (by decide) (by decide)).trans st.nodes.2.1⟩
    ⟨made.ports.hi.trans ready.near.hi,(same 18 (by decide) (by decide)).trans st.nodes.2.2⟩
  have keep := res.regs
  have run := Routine.seq_runs (win 8) one two
  refine ⟨t,run.mono (by omega) (max_le le_rfl one.output_size),plan,?_,
    ⟨(keep 20 (by decide) (by decide)).trans made.ports.pre,
      (keep 21 (by decide) (by decide)).trans made.ports.post⟩,
    v,s,y,w,saved,tab,st,made,res,(keep 19 (by decide) (by decide)).trans
      (same 19 (by decide) (by decide)),detail'.trans detail⟩
  intro i
  rw [← st.stage.selection,← keep_selected st.regs,← made.ports.selected_iff detail]
  have hdr (j) := keep (headerPort j) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  unfold selected
  simp_rw [hdr]
  unfold windowResults hitBank rightStore
  rw [show (detailBank t).extra (R:=35) (K:=54) = (detailBank y).extra (R:=35) (K:=54)
    by unfold Store.extra;rw [detail']]

def cleanSpliceRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (win 8) prepareAndClearOwnersRoutine (.seq (win 8) scrubAndTrim (spliceLaneRoutine flip))

theorem cleanSpliceRoutine_runs (rep : CoreRep D r I K u cost h)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t x a lo hi, (cleanSpliceRoutine flip).Runs s t (56987 + 96*xs.length)
      (C_core * volume I + f.keys.card + 12 + 4*xs.length) ∧
      CleanSplice D r I K u cost b p xs J G flip ((mainBank s).reg 1) h f x a lo hi t := by
  obtain ⟨v,x,a,lo,hi,one,stage⟩ := prepareAndClearOwnersRoutine_runs rep edit part cur root
  obtain ⟨y,_,_,_,two,clean⟩ := scrubAndTrim_runs stage
  obtain ⟨t,three,post⟩ := cleanLane_runs clean edit input
  have run := Routine.seq_runs (win 8) one (Routine.seq_runs (win 8) two three)
  have l := one.output_size
  have m := two.output_size
  exact ⟨t,x,a,lo,hi,run.mono (by omega) (by omega),post⟩

end DCH.Unified.Merger.DisjointCoreWindow
