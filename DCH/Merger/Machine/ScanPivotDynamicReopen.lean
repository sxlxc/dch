module

public import DCH.Merger.Machine.ScanPivotDynamicOpening
import Mathlib.Tactic

/-! Loss of a ray forces a real splitter success. The pivot read and both ready child towers come from the same invocation, including when the previous root was a suspended join. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open EqualityIndex Publish
open Cslib.Algorithms.Lean
variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Old" => SiteEnd S V G
local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
  {heap : Storage} {loc : Point → ℕ} {layout_ : List ℕ}
  {arr : ColumnArray (UpperChain (discretize T G))}


open EqualityIndex.Pivot Dynamic
variable {tape : List ℕ} {tree : Tower Ptr 0}

open ProbeTree.Replay
variable {K : Finset Shortcut} {p q : PointCertificate S V K} {s : PayloadState S}
  {a : Former p T (discretize T G) G} {b : Former q T (discretize T G) G}
  {xs : List ℕ} {d : Descriptor} {before : ℕ}

inductive Reopen (heap : Storage) (xs : List ℕ) (op : StoredOpening a b s) :
    Descriptor → ℕ → Pieces Ptr → ℕ → Prop
  | ordinary {z : Index} {spent prev out k} (loaded : Loaded xs z spent (numericToken s))
      (bits : Marks s.rows.size (row xs) prev s.old)
      (go : Invoke z.tree s.rows.size (source heap xs) z.finger prev
        (evaluate heap a.red b.blue) (.split out) k) :
      Reopen heap xs op (.ordinary z) (credit z spent (numericToken s)) out (k+8)
  | joined {z l r start k i j} {out : Pieces Ptr} {h : Header}
      (loaded : Gaps.Mounted xs s l r start z) (stored : h.Matches xs l r)
      (loop : Driver.Execute heap a.red b.blue (.found out.focus) i
        (Driver.encode (mount xs l r start (numericToken s))))
      (split_ : Dynamic.Divide z (source heap xs) h.input s.rows.size z.start z.stop out.focus out j)
      (cost : i+64+32*j≤32*k) :
      Reopen heap xs op (.joined z h (mount xs l r start (numericToken s)))
        (opening s l r start+z.saved) out k

theorem Ready.reopen (win : Window heap loc s.rows xs) (ready : Ready heap xs s d before)
    (op : StoredOpening a b s) :
    ∃out k, Reopen heap xs op d before out k ∧ out.Valid (xs.map Ptr.cell) (op.i+1) ∧
      k+out.bank≤before+20000*op.work+68 := by
  have hit := reply_split (sl:=s.rows) op.observed
  cases ready with
  | @ordinary z spent prev _ loaded bits =>
    obtain ⟨seq,len,hist,res⟩ := loaded
    obtain ⟨out,k,run,spec⟩ := invoke (ordered seq len) win.mapping bits (win.marks op.bits)
      res hist op.history (s.rows.oracle _ op.colors op.bits)
    rw [hit] at spec
    rcases out with finger|cut
    · contradiction
    obtain ⟨ok,cost⟩ := spec
    refine ⟨_,_,.ordinary ⟨seq,len,hist,res⟩ bits run,seq ▸ ok,?_⟩
    rw [StoredOpening.work,clock]
    change _ ≤ Dynamic.bank z.tree+account s.state spent+_+_
    omega
  | @joined z l r start header stored ready =>
    have h := ready.live.carried
    have near := actual (h.1.shrinks op.history) (s.state.shrink op.history)
      (by rw [ProbeTree.Replay.shrink];exact ready.localized) (by rw [ProbeTree.Replay.shrink];exact h.2)
      (s.rows.oracle _ op.colors op.bits)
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
    obtain ⟨out,j,div,ok,bill⟩ := Dynamic.divide win.mapping (Gaps.unique win)
      seq ready.left ready.right (i:=op.i+1) near op.free.real
    obtain ⟨k,run,_,fee⟩ := work win ready.live op.history op.bits
    rw [hit,ProbeTree.Junction.observed] at run
    rw [hit,ProbeTree.Junction.charged,Nat.add_zero] at fee
    obtain ⟨i,loop,price⟩ := Driver.run (execute win ready.live run)
    rw [ready.rows] at ok
    have bound : op.i<xs.length := by rw [win.length];exact op.bound
    have eq := ok.2.1
    rw [Nat.add_sub_cancel,List.getElem?_map,List.getElem?_eq_getElem bound,
      Option.map_some,←row_real bound] at eq
    have eq' := (Option.some.inj eq).symm
    refine ⟨out,k+j+8,.joined (i:=i) (j:=j) ready stored ?_ ?_ (by omega),ok,?_⟩
    · rw [eq'];exact loop
    · rw [head_,ready.left,ready.right,eq']
      exact div
    · rw [StoredOpening.work,clock];omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
