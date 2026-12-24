module
public import DCH.Unified.Merger.DisjointCoreWindow.RowPlan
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

def frontRowsRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (Fin.castAdd spare (8 : Fin 124)) prepareAndClearOwnersRoutine (editRowsRoutine flip)

structure FrontRows (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point) (u : Name)
    (cost : ℕ) (b : Bool) (p : Point) (xs : List Point) (J : Inputs) (G : Finset Point)
    (flip : Bool) (pkt : Word) (h f : Heap) (x : Data) (a : Anchors) (lo hi : Loc)
    (t : Store R_win 10) : Prop where
  plan : RowPlan x a lo hi b flip xs J G
  select : ∀ i, selected t i ↔ relevant x lo a.pivot hi i
  reserve : archiveReserve (exterior t (x.archive false)) + archiveReserve (exterior t (x.archive true)) +
    archiveReserve ((extracted t x.both).map unowned) = x.reserve
  anchors : (mainBank t).reg 20 = a.preHull ∧ (mainBank t).reg 21 = a.postHull ∧
    (mainBank t).reg 22 = .ptr lo.addr ∧ (mainBank t).reg 23 = .ptr hi.addr ∧
    (mainBank t).reg 17 = .ptr lo.node ∧ (mainBank t).reg 18 = .ptr hi.node
  state : ∃ v w old base k tab saved,
    OwnerStage D r I K u cost b p pkt h f x a lo hi v ∧ w.keys = h.keys ∧
    LiveGraph x r old w base ∧
    ReleaseLog x w base ∅ k tab ((damageOwners x lo a.pivot hi).image OwnerRec.addr) ∧
    Split v.heap k (saved ∪ f) ∧ saved.Disjoint f ∧
    EditedRows D xs flip a (tab a.pivot) k (saved ∪ f) (mainBank v) (mainBank t) ∧
    ∃ params A B, TieBookWrapper.Padded A B ∧ Certificate params B x ∧
      Snapshot x params lo a.pivot hi saved ((mainBank t).reg 19)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Store R_win 10}

theorem editAfterOwners_runs {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}
    {v : Store R_win 10} (stage : OwnerStage D r I K u cost b p pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip) (input : Supplied D f pkt flip xs) :
    ∃ t, (editRowsRoutine flip).Runs v t (96*xs.length+66) (v.size+4*xs.length) ∧
      FrontRows D r I K u cost b p xs J G flip pkt h f x a lo hi t := by
  obtain ⟨_,w,keys,_,ready,_,cleared⟩ := stage.history
  obtain ⟨old,base,k,tab,saved,live,log,split,sep,params,A,B,pad,cert,tape⟩ := cleared.parts
  obtain ⟨sp,apart⟩ := split.swap sep
  rw [← stage.packet] at input
  obtain ⟨t,two,out,detail⟩ := editRowsRoutine_runs (log.pivot live ready.loc)
    sp cleared.nodes.1 ready.point (supplied_frame apart input)
  have keep (i : Fin 35) (l : 16 ≤ i.val) (r : i.val < 20) :=
    out.ports.other i l (.inl r) (by omega)
  rw [← keep 19 (by decide) (by decide)] at tape
  refine ⟨t,two,rowPlan ready edit,
    fun i => (out.ports.selected_iff detail i).trans (stage.selection _),reserve_split ..,
    ⟨out.ports.pre,out.ports.post,out.ports.lo.trans ready.near.lo,out.ports.hi.trans ready.near.hi,
      (keep 17 (by decide) (by decide)).trans cleared.nodes.2.1,
      (keep 18 (by decide) (by decide)).trans cleared.nodes.2.2⟩,
    v,w,old,base,k,tab,saved,stage,keys,live,log,sp,apart,out,params,A,B,pad,cert,tape⟩

theorem frontRowsRoutine_runs
    (rep : CoreRep D r I K u cost h) (edit : PerturbedEdit I K b p xs J G flip)
    (part : Split s.heap h f) (cur : (mainBank s).reg 0 = .ptr (u p))
    (root : (mainBank s).reg 9 = .ptr r) (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t x a lo hi, (frontRowsRoutine flip).Runs s t (945 + 96*xs.length)
      (C_core * volume I + f.keys.card + 12 + 4*xs.length) ∧
      FrontRows D r I K u cost b p xs J G flip ((mainBank s).reg 1) h f x a lo hi t := by
  obtain ⟨v,x,a,lo,hi,one,stage⟩ := prepareAndClearOwnersRoutine_runs rep edit part cur root
  obtain ⟨t,two,out⟩ := editAfterOwners_runs stage edit input
  have run := Routine.seq_runs (Fin.castAdd spare (8 : Fin 124)) one two
  exact ⟨t,x,a,lo,hi,run.mono (by omega)
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right one.output_size _)),out⟩

end DCH.Unified.Merger.DisjointCoreWindow
