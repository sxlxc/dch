module
public import DCH.Unified.Merger.ColumnRay.PeelLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

/-- Four nullable locator registers. Neither guards nor the empty tree own rows. -/
structure PaddedColumnTree (root first last a b c d : Word) (vs : List Loc)
    (phi : ℕ) (o : Rows) : Prop where
  model : ∃ g : Slots, ∃ m, Padding vs g.left m g.right ∧ g.read a b c d ∧
    ColumnTree root first last m phi o

def Padded (s : StoreCol) := PaddedColumnTree ((low s).reg 0) ((low s).reg 24)
  ((low s).reg 25) (bankRegs s 16) (bankRegs s 17) (bankRegs s 18) (bankRegs s 19)

def savePads : Step R_tp 10 := .seqList [
  .copy (port 16) (high 16),.copy (port 17) (high 17),
  .copy (port 18) (high 18),.copy (port 19) (high 19),
  .copy (port 20) (port 31),.copy (port 21) (port 30)]
def preparePads : Program := .seq (port 27) (embed peel) (savePads.toRoutine (port 27))

variable {s : StoreCol} {z : Peel} {x : Data} {b : Bool}
  {pre vs post l m r : List Loc}

theorem savePads_runs (fit : z.fits (low s)) :
    ∃ t, (savePads.toRoutine (port 27)).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      z.g.read (bankRegs t 16) (bankRegs t 17) (bankRegs t 18) (bankRegs t 19) ∧
      (low t).reg 31 = z.start ∧ (low t).reg 30 = z.stop := by
  let a := ((s.put (high 16) (s.reg (port 16))).put (high 17) (s.reg (port 17))).put
    (high 18) (s.reg (port 18))
  let t := ((a.put (high 19) (s.reg (port 19))).put (port 31) (s.reg (port 20))).put
    (port 30) (s.reg (port 21))
  have ex : savePads.exec s = some t := by
    simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _) [savePads,Step.seqList,Step.exec,
      a,t,Store.put,high]
  refine ⟨_,(Step.sound _ _ ex).1,rfl,?_⟩
  simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _)
    only [bankRegs,Fusion.reg_saved,Fusion.reg_low,t,a,high,Store.put,Function.update_self,
      Function.update_of_ne]
  exact fit

theorem preparePads_runs (live : Direct.Live x s.heap b) (eq : x.lane b = pre ++ vs ++ post)
    (ptr : (low s).reg 31 = Direct.first (vs ++ post)) (stop : (low s).reg 30 = Direct.first post)
    (p : Padding vs l m r) :
    ∃ t, ∃ g : Slots, preparePads.Runs s t (42*vs.length+25) s.size ∧ t.heap = s.heap ∧
      Padding vs g.left m g.right ∧ g.read (bankRegs t 16) (bankRegs t 17)
        (bankRegs t 18) (bankRegs t 19) ∧
      (low t).reg 31 = Direct.first (m++(r++post)) ∧ (low t).reg 30 = Direct.first (r++post) := by
  let u := ((((((low s).put 16 .nil).put 17 .nil).put 18 .nil).put 19 .nil).put
    20 ((low s).reg 31)).put 21 ((low s).reg 31)
  have init : (peelInit.toRoutine 27).Runs (low s) u 11 s.size :=
    (Step.sound _ _ (by simp +decide [peelInit,Step.seqList,Step.exec,u,Store.put])).1
  have cls : ∀ v ∈ vs, West v ∨ Inner v ∨ East v := by
    rw [p.parts]
    intro v h
    simp only [List.mem_append] at h
    exact h.elim (fun a => a.elim (fun i => .inl (p.west v i))
      (fun i => .inr (.inl (p.inner v i)))) (fun i => .inr (.inr (p.east v i)))
  have fit : (initialPeel (Direct.first (vs++post))).fits u :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,ptr,ptr⟩
  obtain ⟨v,go,heap,out⟩ := peelLoop_runs (s:=u) live eq ptr stop fit cls
  obtain ⟨y,run,lowEq,_⟩ := embed_runs (s:=s) (Routine.seq_runs 27 init go)
  rw [←lowEq] at out
  obtain ⟨t,save,ht,slots,a,c⟩ := savePads_runs out
  obtain ⟨l',r',i,j⟩ := walk_shape p post
  have hy : y.heap = s.heap := (congrArg Store.heap lowEq).trans heap
  refine ⟨_,_,(Routine.seq_runs (port 27) run save).mono (by omega) ?_,ht.trans hy,
    ?_,slots,a.trans i,c.trans j⟩
  · change max (max s.size s.size) y.size ≤ _
    simp [Store.size,hy]
  rw [l',r'];exact p

end DCH.Unified.Merger.ColumnRay
