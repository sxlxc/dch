module

public import DCH.Merger.Machine.ScanPivotDynamicAgain
import Mathlib.Tactic

/-! A repeated joined invocation using the previous header and the exact post-splice search. Even a long sequence of paused searches only pays for the increments of the transferred packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Dynamic TreeSplitter

variable {S T : Finset Point} {G : Finset Shortcut} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {tab : CandidateTable S} {full : Slice (SiteInput S)}
  {p q : PointCertificate S T G} {fallback : SiteInput S}
  {ys : List ℝ} {j : SplitterJoin.Closed ys} {z : Joined Ptr}
  {a : JoinQuery j p q (chainRecord S fallback)} {l r : TreeSplitter.Open ℝ} {x : ℝ} {i : ℕ}

open Reestablish
variable {arr : AlignedArray (UpperChain (discretize T G)) p.origin.1 q.origin.1}
  {ready : HeldSites tab (.selected p) (.selected q)} {charge elapsed : ℕ}

theorem repeat_query {tape : List ℕ} {oracle : ℝ → SiteInput S}
    (agree : Agrees ys oracle fallback) (aligned_ : xs=segmentOf tape full) (win : Window heap loc full xs) (keys : ys=full.items.map (fun u => u.p.1))
    (seq : z.rows=xs.map Ptr.cell) (low : z.start=j.blocks.left.size) (high : z.stop=j.stop)
    (call : JoinExecution j p q oracle tab full arr ready charge elapsed) :
    ∃book work after,Again heap loc xs p q z tab arr ready book work after ∧
      Checked heap tape ready book after ∧
      work+after≤64*(z.stop-z.start)+28+z.saved+63+20068*elapsed := by
  cases call with
  | pause a later said s cols stored_ sep rows frame keys_ =>
    clear keys agree
    subst ys
    obtain rfl := eq_of_heq stored_
    obtain ⟨next,y,k,mode,run,labels,first,last,price⟩ :=
      suspended_stage (rows:=rows) (frame:=frame) (keys:=keys_) (sep:=sep) win seq low high a said
    let cell := HeldCell.joined p q oracle s sep full rows frame keys_
    let st := cell.active.saved
    have active : Deferred st y.start y.stop := by
      rw [first,last]
      exact (gap s sep rows frame keys_ next mode).1
    have held : Ordinary.Ready heap xs st (pointer y xs (numericToken st))
        (opening st y.start y.stop true+y.saved) :=
      .joined (header_ok labels) (mount_join labels rfl rfl active)
    rw [←low,←high] at run
    obtain ⟨eq,_,bill⟩ := moved_right run price
    refine ⟨_,_,_,.pause run (shifted seq labels eq),⟨?_,?_⟩,?_⟩
    · refine .cons (m:=0) ⟨.suspended ?_,?_⟩ .nil
      · change Ordinary.Ready heap (segmentOf tape full) _ _ _
        rw [←aligned_]
        exact held
      · simp [Ordinary.Edge,signal]
    · exact .cons ⟨next,y,_,_,_,_,mode,rfl,first,last⟩ .nil
    · change k+6+(64*(y.stop-y.start)+28+y.saved)≤_
      omega
  | split a l x r said c i lt org sel rankL rankR sepL sepR left right head tail one two pos m n hitL hitR first last =>
    have observed : (via_keys a agree).answer=.split l x r :=
      (agreed a agree).1.trans said
    obtain ⟨out,k,run,aligned,price⟩ := immediate_stage win keys seq low high observed rankL
    obtain ⟨u,focus,read_⟩ := named win lt aligned
    rw [sel] at read_
    obtain ⟨front,back⟩ := child_windows win lt
    obtain ⟨lo,_,hi⟩ := aligned
    rw [←List.map_take] at lo
    rw [Nat.add_sub_cancel,←List.map_drop] at hi
    obtain ⟨_,_,_,h,stH,costH⟩ :=
      Ordinary.refine_arms first front (.fresh front lo)
    obtain ⟨_,_,_,t,stT,costT⟩ :=
      Ordinary.refine_arms last back (.fresh back hi)
    have front_ := Ordinary.take_segment (xs:=tape) full lt
    have back_ := Ordinary.drop_segment (xs:=tape) full lt
    rw [←aligned_] at front_ back_
    have firstHeld := Ordinary.SavedRoots.keep one (h.addresses front_.symm trivial)
    have lastHeld := Ordinary.SavedRoots.keep two (t.addresses back_.symm trivial)
    refine ⟨_,_,_,.cut (pos:=pos) run focus read_ one two h t,
      paste (checked_cells one firstHeld) (checked_cells two lastHeld),?_⟩
    rw [Pieces.bank] at price
    omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
