module

public import DCH.Merger.Machine.ScanPivotDynamicCall
import Mathlib.Tactic

/-! A pause updates the single stored finger. A successful query obtains its two ready child layouts and reads the locator from the selected source address. The bank is conserved across this actual invocation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

def Pause (heap : Storage) (xs : List ℕ) (old : Ptr → Bool × Bool) (z : Index)
    (v : PayloadPause f) (out : Index) (k : ℕ) :=
  out.tree=z.tree ∧ Invoke z.tree s.rows.size (source heap xs) z.finger old
    (evaluate heap p.redExit q.blueExit) (.pause out.finger) k ∧
  Marks v.saved.rows.size (row xs) (evaluate heap p.redExit q.blueExit) v.saved.old

theorem suspend (win : Window heap loc s.rows xs) (ready : Loaded xs z spent (numericToken s))
    (prev : Marks s.rows.size (row xs) old s.old) (v : PayloadPause f) :
    ∃out k u,Pause heap xs old z v out k ∧ Loaded xs out u (numericToken v.saved) ∧
      k+credit out u (numericToken v.saved)≤credit z spent (numericToken s)+20000*f.answer.2 := by
  obtain ⟨out,k,run,spec⟩ := issue win ready prev f
  rw [reply_pause (sl:=s.rows) v.observed] at spec
  rcases out with finger|cut
  · obtain ⟨u,valid,hist,cost⟩ := spec
    refine ⟨⟨z.tree,finger⟩,k,u,⟨rfl,run,win.marks f.bits⟩,⟨ready.1,ready.2.1,hist,valid⟩,?_⟩
    rw [PayloadQuery.answer,clock]
    change k+(Dynamic.bank z.tree+account v.later u)≤Dynamic.bank z.tree+account s.state spent+_
    omega
  · contradiction

structure Cut (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (old : Ptr → Bool × Bool)
    (z : Index) (v : PayloadPivot f) (out : Pieces Ptr) (k : ℕ) : Prop where
  run : Invoke z.tree s.rows.size (source heap xs) z.finger old
    (evaluate heap p.redExit q.blueExit) (.split out) k
  read : ∃u,out.focus=.cell u ∧ Fork heap loc xs v u
  left : Loaded (xs.take (v.rank+1)) (close out.left) 0 (numericToken (.fresh v.left))
  right : Loaded (xs.drop v.rank) (close out.right) 0 (numericToken (.fresh v.right))

theorem fork (win : Window heap loc s.rows xs) (ready : Loaded xs z spent (numericToken s))
    (prev : Marks s.rows.size (row xs) old s.old) (v : PayloadPivot f) :
    ∃out k,Cut heap loc xs old z v out k ∧ k+8+
      credit (close out.left) 0 (numericToken (.fresh v.left))+
      credit (close out.right) 0 (numericToken (.fresh v.right))≤
      credit z spent (numericToken s)+20000*f.answer.2+8 := by
  obtain ⟨out,k,run,spec⟩ := issue win ready prev f
  rw [reply_split (sl:=s.rows) v.observed] at spec
  rcases out with finger|cut
  · contradiction
  obtain ⟨⟨left,focus,right⟩,cost⟩ := spec
  obtain ⟨u,same,key,name⟩ := win.read v.bound
  have bound : v.rank<xs.length := by rw [win.length];exact v.bound
  have eq : xs[v.rank]=u := Ptr.cell.inj ((row_real bound).symm.trans same)
  obtain ⟨l,r⟩ := win.children v
  have seq : items z.tree=xs.map Ptr.cell := ready.1
  rw [seq,←List.map_take] at left
  rw [seq,Nat.add_sub_cancel,←List.map_drop] at right
  rw [seq,Nat.add_sub_cancel,List.getElem?_map,List.getElem?_eq_getElem bound,eq] at focus
  obtain ⟨freshL,creditL⟩ := fresh l left
  obtain ⟨freshR,creditR⟩ := fresh r right
  refine ⟨cut,k,⟨run,⟨u,(Option.some.inj focus).symm,key,name,l,r,eq ▸ endpoints bound⟩,
    freshL,freshR⟩,?_⟩
  rw [creditL,creditR,PayloadQuery.answer,clock]
  change _ ≤ Dynamic.bank z.tree+account s.state spent+_+_
  unfold Pieces.bank at cost
  omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
