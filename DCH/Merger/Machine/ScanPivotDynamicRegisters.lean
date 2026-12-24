module

public import DCH.Merger.Machine.ScanPivotDynamicInterior
import Mathlib.Tactic

/-! The cursor starts at the splice predecessor in register seven and stops one link beyond register eight. These are the actual addresses delivered by the same source program. -/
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

open BridgeCode.Capture
variable {I Z : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi low high : Point} {v : SpliceView} {handle : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model Z d X)}

private theorem splitAtPos {ys u v : List Point} {p : Point} (eq : ys=u++p::v) :
    ∃h : u.length<ys.length,ys[u.length]=p := by
  subst ys
  exact ⟨by simp,by simp⟩

theorem offset {V U : Finset Point} {prior : List Cell} {pre tail : List Cell} {a b c : Cell}
    (edit : v.Valid V U) (left : v.leftEnd=some lo)
    (labels : prior.map Cell.point=UpperChain V)
    (before : prior=pre++[a,b,c]++tail) (mid : b.point=v.old) : pre.length=v.prefixPart.length := by
  have uniq := (upperChain_increasing V).imp (fun h eq => h.ne (congrArg Prod.fst eq))
  obtain ⟨_,h⟩ := splitAtPos (ys:=UpperChain V) (u:=pre.map Cell.point++[a.point])
    (p:=v.old) (v:=c.point::tail.map Cell.point)
    (by rw [←labels,before];simp [mid])
  obtain ⟨_,k⟩ := splitAtPos (ys:=UpperChain V) (u:=v.prefixPart++[lo])
    (p:=v.old) (v:=v.rightEnd.toList++v.suffixPart)
    (by rw [←edit.before.canonical];simp [SpliceView.oldList,left])
  simpa using (List.Nodup.getElem_inj_iff uniq).mp (h.trans k.symm)

theorem base_row {pre tail : List Cell} {a : Cell}
    {i : ℕ} (eq : i=pre.length) :
    row ((pre++a::tail).map Cell.addr) (i+1)=.cell a.addr := by
  rw [row,eq,List.getElem?_map]
  simp [pointer]

def Registers (w : Model I d X) (z : Model Z d X) (handle : ℕ) (v : SpliceView)
    (reuse : Point → Option ℕ) :=
  ∃(t m : Mem) (u a : ℕ),
    SourceRun w.source.heap d handle v.fresh reuse t m ∧ m.reg 7=.ptr u ∧ m.reg 8=.ptr a ∧
    row (layout z d) (v.prefixPart.length+1)=.cell u ∧
    row (layout z d) (v.prefixPart.length+v.patch.length+1)=
      (source z.source.heap (layout z d)).next (.cell a)

theorem registers (edit : v.Valid (I.side d).toFinset (Z.side d).toFinset)
    (left : v.leftEnd=some lo) (right : v.rightEnd=some hi) (ok : w.Valid) (after : ans.state.Valid)
    (call : CandidateRead.Delivered w handle low v.old high v.fresh reuse ans) :
    Registers w ans.state handle v reuse := by
  obtain ⟨t,m,first,⟨pre,tail,fresh,a,b,c,_,prior,post,data_,_,mid,_,_,seven,eight,_⟩,_⟩ := call
  obtain ⟨_,rep⟩ := ok.bridge.ready
  have labels : (Creation.cells d w.source.A w.source.B).map Cell.point=UpperChain (I.side d).toFinset := by
    rw [←ok.legal.side_canonical]
    exact rep.side_points _
  have eq := offset edit left labels prior mid
  have len : fresh.length=v.fresh.length := by simpa using congrArg List.length data_
  refine ⟨_,_,_,_,first,seven,eight,?_,?_⟩
  · rw [layout,post,List.append_assoc,List.cons_append]
    exact base_row eq.symm
  · have above : row (layout ans.state d) (v.prefixPart.length+v.patch.length)=.cell c.addr := by
      rw [layout,post]
      rw [show v.prefixPart.length+v.patch.length=(pre++a::fresh).length+1 by
        simp only [SpliceView.patch,left,right,Option.toList_some,List.length_append,List.length_nil,
          List.length_cons];omega]
      exact base_row rfl
    have bound : v.prefixPart.length+v.patch.length≤(layout ans.state d).length := by
      rw [layout,post]
      simp only [SpliceView.patch,left,right,Option.toList_some,List.length_append,List.length_nil,
        List.length_cons,List.length_map];omega
    rw [←above,source,(maps (Junction.stored after).2.segment _ bound).1]

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
