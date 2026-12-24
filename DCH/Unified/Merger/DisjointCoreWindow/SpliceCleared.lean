module
public import DCH.Unified.Merger.DisjointCoreWindow.AfterTrim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

structure SplicedWindow (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point) (u : Name)
    (cost : ℕ) (b : Bool) (p : Point) (xs : List Point) (J : Inputs) (G : Finset Point)
    (flip : Bool) (pkt : Word) (h f : Heap) (x : Data) (a : Anchors) (lo hi : Loc)
    (t : Store R_win 10) : Prop where
  plan : RowPlan x a lo hi b flip xs J G
  selection : ∀ i, selected t i ↔ relevant x lo a.pivot hi i
  hull : (mainBank t).reg 20 = a.preHull ∧ (mainBank t).reg 21 = a.postHull
  state : ∃ s y old base k tab w saved,
    ClearedWindow D r I K u cost b p pkt h f x a lo hi s ∧ LiveGraph x r old h base ∧
    ReleaseLog x h base ∅ k tab ((damageOwners x lo a.pivot hi).image OwnerRec.addr) ∧
    Detached x r k w s ∧ Split s.heap w (saved ∪ f) ∧ saved.Disjoint f ∧
    EditedRows D xs flip a (tab a.pivot) w (saved ∪ f) (mainBank s) (mainBank y) ∧
    LinkedRows D b flip xs a lo hi (tab a.pivot) w (saved ∪ f) (mainBank y) (mainBank t) ∧
    ∃ params A B, TieBookWrapper.Padded A B ∧ Certificate params B x ∧
      Snapshot x params lo a.pivot hi saved ((mainBank t).reg 19)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem spliceLaneRoutine_cleared_runs
    (st : ClearedWindow D r I K u cost b p pkt h f x a lo hi s)
    (edit : PerturbedEdit I K b p xs J G flip) (input : Supplied D f pkt flip xs) :
    ∃ t, (spliceLaneRoutine flip).Runs s t (96*xs.length+87) (s.size+4*xs.length) ∧
      SplicedWindow D r I K u cost b p xs J G flip pkt h f x a lo hi t := by
  obtain ⟨v,old,base,k,tab,w,saved,stage,live,log,det,part,apart,params,A,B,pad,cert,tape⟩ := st.state
  obtain ⟨_,_,_,_,ready,_⟩ := stage.history
  rw [← st.packet] at input
  obtain ⟨y,one,made,detail⟩ := editRowsRoutine_runs (det.pivot live log ready.loc)
    part st.nodes.1 ready.point (supplied_frame apart input)
  have plan := rowPlan ready edit
  obtain ⟨left,right⟩ := surviving_neighbors live log ready.near
  have same (i : Fin 35) (l : 16 ≤ i.val) (r : i.val < 20) :=
    made.ports.other i l (.inl r) (by omega)
  have keys := stripped_keys a (tab a.pivot) det.keys
  obtain ⟨t,two,res,detail'⟩ := finishLaneRoutine_runs made plan.side part.sep
    (Pair.move left keys) (Pair.move right keys)
    ⟨made.ports.lo.trans ready.near.lo,(same 17 (by decide) (by decide)).trans st.nodes.2.1⟩
    ⟨made.ports.hi.trans ready.near.hi,(same 18 (by decide) (by decide)).trans st.nodes.2.2⟩
  have keep := res.regs
  rw [← same 19 (by decide) (by decide),← keep 19 (by decide) (by decide)] at tape
  have run := Routine.seq_runs (Fin.castAdd spare (8 : Fin 124)) one two
  refine ⟨t,run.mono (by omega) (max_le le_rfl one.output_size),plan,?_,
    ⟨(keep 20 (by decide) (by decide)).trans made.ports.pre,
      (keep 21 (by decide) (by decide)).trans made.ports.post⟩,
    s,y,old,base,k,tab,w,saved,st,live,log,det,part,apart,made,res,params,A,B,pad,cert,tape⟩
  intro i
  rw [← st.selection,← made.ports.selected_iff detail]
  have hdr (j) := keep (headerPort j) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  unfold selected
  simp_rw [hdr]
  unfold windowResults hitBank rightStore
  rw [show (detailBank t).extra (R:=35) (K:=54) = (detailBank y).extra (R:=35) (K:=54)
    by unfold Store.extra;rw [detail']]

def prepareClearSpliceRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (Fin.castAdd spare (8 : Fin 124)) prepareAndReadRoutine
    (.seq (Fin.castAdd spare (8 : Fin 124)) clearWindowRoutine (spliceLaneRoutine flip))

theorem prepareClearSpliceRoutine_runs (rep : CoreRep D r I K u cost h)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t w x a lo hi, (prepareClearSpliceRoutine flip).Runs s t (2187 + 96*xs.length)
      (C_core * volume I + f.keys.card + 12 + 4*xs.length) ∧ w.keys = h.keys ∧
      SplicedWindow D r I K u cost b p xs J G flip ((mainBank s).reg 1) w f x a lo hi t := by
  obtain ⟨v,w,x,a,lo,hi,one,keys,rep',ready,direct,_⟩ := prepareAndReadRoutine_runs rep edit part cur root
  obtain ⟨y,two,out⟩ := clearWindowRoutine_runs rep' ready direct
  obtain ⟨t,three,post⟩ := spliceLaneRoutine_cleared_runs out edit input
  have run := Routine.seq_runs (Fin.castAdd spare (8 : Fin 124)) one
    (Routine.seq_runs (Fin.castAdd spare (8 : Fin 124)) two three)
  have l := one.output_size
  have m := two.output_size
  exact ⟨t,w,x,a,lo,hi,run.mono (by omega) (by omega),keys,post⟩

end DCH.Unified.Merger.DisjointCoreWindow
