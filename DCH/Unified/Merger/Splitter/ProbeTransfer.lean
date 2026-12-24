module
public import DCH.Unified.Merger.Splitter.ProbeStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree OracleArray.ProbeTree.Junction

/-- Logical handles survive recycling of packet cells. The measured tower
transfer and the physical tree insertion have the same sequence of handles. -/
theorem dynamicTransfer_runs {s : Mem} {xs ys : List Item} {p h g f} {t : Tape Word}
    {test : Word → Bool × Bool} {colorRoutine : Code} {cost n : ℕ} {c : ProtectedColoring n}
    {row : ℕ → Word} (z : Dynamic.Joined Word)
    (color : ColorSpec colorRoutine test cost)
    (maps : t.Maps n row) (bits : Marks n row test c)
    (bracket : SplitterJoin.Valid c z.start z.stop)
    (a : OpenTreeRep s xs p h g) (packet : Packet f ys g)
    (left : Dynamic.items z.left = xs.map Item.payload) (fresh : z.fresh = ys.map Item.payload)
    (cursor : s.reg 31 = firstPtr ys) (last : Points f (s.reg 30) (row (z.stop+1)))
    (first : Boundary xs = row z.start) (ok : Aligned t (row (z.stop+1)) (row z.start) ys)
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    let ans := SplitterJoin.query c z.start z.stop bracket
    let moved := Dynamic.transfer z ans.transfers
    ∃ u zs q h' g' w,
      (dynamicStageRoutine colorRoutine).Runs s u w (f.keys.card+2*(xs.length+ys.length)+1) ∧
      OpenTreeRep u zs q h' g' ∧ Packet f (ys.drop ans.transfers) g' ∧
      u.reg 31 = firstPtr (ys.drop ans.transfers) ∧ u.reg 30 = s.reg 30 ∧
      StageAnswer u (Dynamic.found row ans.outcome) ∧
      Dynamic.items moved.1.left = zs.map Item.payload ∧
      moved.1.fresh = (ys.drop ans.transfers).map Item.payload ∧ moved.1.right = z.right ∧
      moved.1.rows = z.rows ∧ moved.1.start = z.start+ans.transfers ∧ moved.1.stop = z.stop ∧
      2*ans.transfers+moved.2+moved.1.saved ≤ z.saved+5 ∧
      w + C_pot_ins*q ≤ C_pot_ins*p + stageCharge cost*(ans.transfers+1) := by
  let ans := SplitterJoin.query c z.start z.stop bracket
  have stage := Dynamic.stage maps bits bracket
  have le : ans.transfers ≤ z.fresh.length := by
    have lo : ans.finger = z.start + ans.transfers := (SplitterJoin.query_correct bracket).1
    have hi : ans.finger ≤ z.stop := (SplitterJoin.query_correct bracket).2.1
    unfold Dynamic.Joined.stop at hi
    omega
  obtain ⟨u,zs,q,h',g',w,run,rep,packet',cur,keep,out,eq,fee⟩ :=
    dynamicStageRoutine_runs color stage a packet cursor last first ok
      (by simpa [fresh] using le) ord
  obtain ⟨rows,start,stop,credit⟩ := Dynamic.transfer_spec z le
  refine ⟨u,zs,q,h',g',w,run,rep,packet',cur,keep,out,?_,?_,rfl,rows,start,stop,credit,fee⟩
  · have payload := congrArg (List.map Prod.snd) eq
    simp [values,Function.comp_def] at payload
    simp only [Dynamic.transfer,(Dynamic.append_spec _ _).1,left,fresh]
    exact payload.symm
  · simp [Dynamic.transfer,fresh]

end DCH.Unified.Merger.Splitter
