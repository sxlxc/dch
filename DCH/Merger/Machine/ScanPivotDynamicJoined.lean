module

public import DCH.Merger.Machine.ScanPivotDynamicFulfil
public import DCH.Merger.Machine.ScanPivotDynamicSlice
import Mathlib.Tactic

/-! Both branches of the actual JoinExecution are replayed with resident layouts. Work covers the initial special query, retained packet, locator read, both recursions and every new stored tree. -/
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

theorem execute {tape : List ℕ} (aligned_ : xs=segmentOf tape full) (win : Window heap loc full xs) (keys : ys=full.items.map (fun u => u.p.1))
    (seq : z.rows=xs.map Ptr.cell) (low : z.start=j.blocks.left.size) (high : z.stop=j.stop)
    (call : JoinExecution j p q (chainRecord S fallback) tab full arr ready charge elapsed) :
    ∃book work after,Fulfil heap loc xs p q z tab arr ready book work after ∧
      Held heap loc ready book after ∧ Ordinary.Book heap tape ready book after ∧
      work+after≤Dynamic.bank z.left+Dynamic.bank z.right+158*z.fresh.length+99+20068*elapsed := by
  cases call with
  | pause a later said s cols stored_ sep rows frame keys_ =>
    clear keys
    subst ys
    obtain rfl := eq_of_heq stored_
    obtain ⟨next,y,k,mode,run,labels,first,last,price⟩ :=
      suspended_stage (rows:=rows) (frame:=frame) (keys:=keys_) (sep:=sep) win seq low high a said
    let cell := HeldCell.joined p q (chainRecord S fallback) s sep full rows frame keys_
    let st := cell.active.saved
    have active : Deferred st y.start y.stop := by
      rw [first,last]
      exact (gap s sep rows frame keys_ next mode).1
    have held : Ordinary.Ready heap xs st (pointer y xs (numericToken st))
        (opening st y.start y.stop true+y.saved) :=
      .joined (header_ok labels) (mount_join labels rfl rfl active)
    rw [←low,←high] at run
    refine ⟨_,_,_,.pause run,?_,?_,?_⟩
    · exact .cons (m:=0) win (.suspended held) .nil
    · refine .cons (m:=0) ⟨.suspended ?_,?_⟩ .nil
      · change Ordinary.Ready heap (segmentOf tape full) _ _ _
        rw [←aligned_]
        exact held
      · simp [Ordinary.Edge,signal]
    · have short : y.fresh.length≤z.fresh.length := by
        cases run with
        | pause => simp [transfer]
      simp only [opening,↓reduceIte,Joined.stop,header,Joined.saved] at price ⊢
      omega
  | split a l x r said c i lt org sel rankL rankR sepL sepR left right head tail one two pos m n hitL hitR first last =>
    obtain ⟨out,k,run,aligned,price⟩ := immediate_stage win keys seq low high said rankL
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
    have kept : Held heap loc head _ _ := Ordinary.keep one stH
    have rest : Held heap loc tail _ _ := Ordinary.keep two stT
    have front_ := Ordinary.take_segment (xs:=tape) full lt
    have back_ := Ordinary.drop_segment (xs:=tape) full lt
    rw [←aligned_] at front_ back_
    have firstHeld := Ordinary.SavedRoots.keep one (h.addresses front_.symm trivial)
    have lastHeld := Ordinary.SavedRoots.keep two (t.addresses back_.symm trivial)
    refine ⟨_,_,_,.cut (pos:=pos) run focus read_ one two h t,kept.append rest,?_,?_⟩
    · unfold Ordinary.Book
      rw [Exchange.stored_append]
      exact Ordinary.Anchored.append firstHeld lastHeld
    simp only [header,Joined.saved,Pieces.bank] at price ⊢
    omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
