module

public import DCH.Merger.Machine.ScanPivotDynamicGap
import Mathlib.Tactic

/-! The same pointer returned by the costed joined-root machine drives subdivision of the two stored wings. Both children are immediately valid ordinary splitters, complete with a fresh search finger and account. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Joined Ptr} {a b : ℕ} {start : Bool}

structure Cut (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (cache : Cache)
    (header : Header) (z : Joined Ptr) (v : PayloadPivot f) (out : Pieces Ptr) (k : ℕ) : Prop where
  work : ∃u i j,out.focus=.cell u ∧ Fork heap loc xs v u ∧
    Driver.Execute heap p.redExit q.blueExit (.found (.cell u)) i (Driver.encode cache) ∧
    Divide z (source heap xs) header.input s.rows.size z.start z.stop (.cell u) out j ∧
    i+64+32*j≤32*k
  left : Ordinary.Loaded (xs.take (v.rank+1)) (Ordinary.close out.left) 0 (numericToken (.fresh v.left))
  right : Ordinary.Loaded (xs.drop v.rank) (Ordinary.close out.right) 0 (numericToken (.fresh v.right))

theorem finish (win : Window heap loc s.rows xs) (ready : Mounted xs s a b start z)
    {header : Header} (stored : header.Matches xs a b) (v : PayloadPivot f) :
    ∃out k,Cut heap loc xs (mount xs a b start (numericToken s)) header z v out k ∧
      k+Ordinary.credit (Ordinary.close out.left) 0 (numericToken (.fresh v.left))+
        Ordinary.credit (Ordinary.close out.right) 0 (numericToken (.fresh v.right))≤
      opening s a b start+z.saved+44*f.answer.2+68 := by
  have near := ready.progress f
  have hit := reply_split (sl:=s.rows) v.observed
  rw [hit] at near
  have head_ := (Header.correct (heap:=heap) stored
    (by rw [win.length];exact ready.live.carried.1.ordered.trans ready.live.carried.1.bounded)).1
  rw [win.length] at head_
  have seq : Fits (row xs) 0 s.rows.size z.rows := by
    rw [ready.rows]
    refine ⟨by simp [win.length],?_⟩
    intro i h
    rw [List.length_map] at h
    rw [List.getElem_map,Nat.zero_add,row_real h]
  obtain ⟨out,j,div,⟨left,focus,right⟩,bill⟩ := divide win.mapping (unique win)
    seq ready.left ready.right (i:=v.rank+1) near v.free.real
  obtain ⟨k,run,_,fee⟩ := work win ready.live f.change f.bits
  obtain ⟨u,same,key,name⟩ := win.read v.bound
  rw [hit,ProbeTree.Junction.observed,same] at run
  rw [hit,ProbeTree.Junction.charged,Nat.add_zero] at fee
  obtain ⟨i,loop,price⟩ := Driver.run (execute win ready.live run)
  have bound : v.rank<xs.length := by rw [win.length];exact v.bound
  have eq : xs[v.rank]=u := Ptr.cell.inj ((row_real bound).symm.trans same)
  obtain ⟨l,r⟩ := win.children v
  rw [ready.rows,←List.map_take] at left
  rw [ready.rows,Nat.add_sub_cancel,←List.map_drop] at right
  rw [ready.rows,Nat.add_sub_cancel,List.getElem?_map,List.getElem?_eq_getElem bound,eq] at focus
  obtain ⟨freshL,creditL⟩ := Ordinary.fresh l left
  obtain ⟨freshR,creditR⟩ := Ordinary.fresh r right
  refine ⟨out,k+j+8,⟨⟨u,i,j,(Option.some.inj focus).symm,
    ⟨key,name,l,r,eq ▸ endpoints bound⟩,loop,?_,by omega⟩,freshL,freshR⟩,?_⟩
  · rw [head_,ready.left,ready.right,←same]
    exact div
  · rw [creditL,creditR,PayloadQuery.answer,clock]
    unfold Pieces.bank at bill
    omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
