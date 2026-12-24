module
public import DCH.Unified.Merger.DisjointCoreFront.ClearFound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open InitLane (Wide)
open FingerTree24Mut (Step)
open scoped Classical
open Guard

def restorePorts : Step 35 10 := .seq (.copy 16 0) (.copy 26 9)
def unhook : Routine 35 10 := .seq 8 findBoth
  (.seq 8 (clearFound 27) (.seq 8 (clearFound 28) (restorePorts.toRoutine 8)))

variable {x : Data} {r j : ℕ} {h f : Heap} {lo hi : Loc} {b : Bool} {a : Anchors}
  {s : Wide} {I : Inputs} {H : Finset Point} {u : Point → ℕ}

theorem unhook_runs (g : Graph x r h) (l : Logical x I H u) (full : x.Anchored)
    (part : Split s.heap h f)
    (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr) (n : Neighbors x b a lo hi)
    (idx : (x.lane b)[j]? = some a.pivot) :
    ∃ t k y, unhook.Runs s t 1829 s.size ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧
      t.reg 9 = s.reg 9 ∧ Split t.heap k f ∧ k.keys = h.keys ∧ Graph y r k ∧ Logical y I H u ∧
      y = {x with jump := y.jump} ∧ (∀ i d, y.jump b i d ≠ some j) ∧
      Recorded x b j a.pivot false (t.reg 27) ∧ Recorded x b j a.pivot true (t.reg 28) := by
  obtain ⟨v,go,hp,one,back,root,left,right⟩ := findBoth_runs g l full part rd cur n idx
  have sp : Split v.heap h f := by rw [hp];exact part
  obtain ⟨w,k,y,_,west,one',save,sp',keys,graph,logic,step,noL⟩ :=
    clearFound_runs g l sp idx 27 left
  have savedR : w.reg 28 = v.reg 28 := congrFun save 12
  have next : Recorded y b j a.pivot true (w.reg 28) := by
    rw [savedR];exact transfer step right
  have lane := congrArg Data.lane step.same
  change y.lane = x.lane at lane
  have pos : (y.lane b)[j]? = some a.pivot := by rw [lane];exact idx
  obtain ⟨z,k',q,_,east,one'',save',sp'',keys',graph',logic',last,noR⟩ :=
    clearFound_runs graph logic sp' pos 28 next
  let t := (z.put 0 (z.reg 16)).put 9 (z.reg 26)
  have finish : (restorePorts.toRoutine 8).Runs z t 3 z.size := (Step.sound _ _ rfl).1
  have vs := go.output_size
  have ws := west.output_size
  have zs := east.output_size
  have regs := save'.trans save
  have res : z.reg 16 = v.reg 16 := congrFun regs 0
  have hd : z.reg 26 = v.reg 26 := congrFun regs 10
  have first : z.reg 27 = v.reg 27 := congrFun regs 11
  have second : z.reg 28 = v.reg 28 := congrFun regs 12
  refine ⟨t,k',q,(Routine.seq_runs 8 go (Routine.seq_runs 8 west (Routine.seq_runs 8 east finish))).mono
    le_rfl (by omega),res.trans back,one''.trans (one'.trans one),hd.trans root,sp'',
    keys'.trans keys,graph',logic',last.same.trans ?_,?_,?_,?_⟩
  · exact congrArg (fun a : Data => {a with jump := q.jump}) step.same
  · intro i d hit
    cases d
    · exact noL i (last.sub b i false j hit)
    exact noR i hit
  · change Recorded _ _ _ _ _ (z.reg 27)
    rw [first];exact left
  change Recorded _ _ _ _ _ (z.reg 28)
  rw [second];exact right

end DCH.Unified.Merger.DisjointCoreFront
