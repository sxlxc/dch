module
public import DCH.Unified.Merger.DisjointCoreWindow.LinkStage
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

def spliceLaneRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (Fin.castAdd spare (8 : Fin 124)) (editRowsRoutine flip) (finishLaneRoutine flip)

def frontSpliceRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (Fin.castAdd spare (8 : Fin 124)) prepareAndClearOwnersRoutine (spliceLaneRoutine flip)

structure LaneOutput (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point) (u : Name)
    (cost : ℕ) (b : Bool) (p : Point) (xs : List Point) (J : Inputs) (G : Finset Point)
    (flip : Bool) (pkt : Word) (h f : Heap) (x : Data) (a : Anchors) (lo hi : Loc)
    (t : Store R_win 10) : Prop where
  select : ∀ i, selected t i ↔ relevant x lo a.pivot hi i
  hull : (mainBank t).reg 20 = a.preHull ∧ (mainBank t).reg 21 = a.postHull
  state : ∃ y v w old base k tab saved,
    FrontRows D r I K u cost b p xs J G flip pkt h f x a lo hi y ∧
    OwnerStage D r I K u cost b p pkt h f x a lo hi v ∧ w.keys = h.keys ∧
    LiveGraph x r old w base ∧
    ReleaseLog x w base ∅ k tab ((damageOwners x lo a.pivot hi).image OwnerRec.addr) ∧
    Split v.heap k (saved ∪ f) ∧ saved.Disjoint f ∧
    EditedRows D xs flip a (tab a.pivot) k (saved ∪ f) (mainBank v) (mainBank y) ∧
    LinkedRows D b flip xs a lo hi (tab a.pivot) k (saved ∪ f) (mainBank y) (mainBank t) ∧
    ∃ params A B, TieBookWrapper.Padded A B ∧ Certificate params B x ∧
      Snapshot x params lo a.pivot hi saved ((mainBank t).reg 19)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem spliceLaneRoutine_runs (stage : OwnerStage D r I K u cost b p pkt h f x a lo hi s)
    (edit : PerturbedEdit I K b p xs J G flip) (input : Supplied D f pkt flip xs) :
    ∃ t, (spliceLaneRoutine flip).Runs s t (96*xs.length+87) (s.size+4*xs.length) ∧
      LaneOutput D r I K u cost b p xs J G flip pkt h f x a lo hi t := by
  obtain ⟨y,one,out⟩ := editAfterOwners_runs stage edit input
  obtain ⟨v,w,old,base,k,tab,saved,prior,keys,live,log,sp,apart,made,params,A,B,pad,cert,tape⟩ :=
    out.state
  obtain ⟨_,_,_,_,ready,_⟩ := prior.history
  obtain ⟨left,right⟩ := surviving_neighbors live log ready.near
  obtain ⟨pre,post,ll,rr,ln,rn⟩ := out.anchors
  obtain ⟨t,two,res,detail⟩ := finishLaneRoutine_runs made out.plan.side sp.sep left right
    ⟨ll,ln⟩ ⟨rr,rn⟩
  have keep := res.regs
  rw [← keep 19 (by decide) (by decide)] at tape
  have run := Routine.seq_runs (Fin.castAdd spare (8 : Fin 124)) one two
  refine ⟨t,run.mono (by omega) (max_le le_rfl one.output_size),?_,
    ⟨(keep 20 (by decide) (by decide)).trans pre,(keep 21 (by decide) (by decide)).trans post⟩,
    y,v,w,old,base,k,tab,saved,out,prior,keys,live,log,sp,apart,made,res,params,A,B,pad,cert,tape⟩
  intro i
  rw [← out.select]
  have hdr (j) := keep (headerPort j) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  unfold selected
  simp_rw [hdr]
  unfold windowResults hitBank rightStore
  rw [show (detailBank t).extra (R:=35) (K:=54) = (detailBank y).extra (R:=35) (K:=54)
    by unfold Store.extra;rw [detail]]

theorem frontSpliceRoutine_runs
    (rep : CoreRep D r I K u cost h) (edit : PerturbedEdit I K b p xs J G flip)
    (part : Split s.heap h f) (cur : (mainBank s).reg 0 = .ptr (u p))
    (root : (mainBank s).reg 9 = .ptr r) (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t x a lo hi, (frontSpliceRoutine flip).Runs s t (966 + 96*xs.length)
      (C_core * volume I + f.keys.card + 12 + 4*xs.length) ∧
      LaneOutput D r I K u cost b p xs J G flip ((mainBank s).reg 1) h f x a lo hi t := by
  obtain ⟨v,x,a,lo,hi,one,stage⟩ := prepareAndClearOwnersRoutine_runs rep edit part cur root
  obtain ⟨t,two,out⟩ := spliceLaneRoutine_runs stage edit input
  have run := Routine.seq_runs (Fin.castAdd spare (8 : Fin 124)) one two
  exact ⟨t,x,a,lo,hi,run.mono (by omega)
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right one.output_size _)),out⟩

end DCH.Unified.Merger.DisjointCoreWindow
