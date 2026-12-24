module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowFlank
import Mathlib.Tactic

/-! Decompose the stored splitter label into its two real flanks and recover the exact two color specifications. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction

theorem flank {h i right p q}
    (hit : Direct.CandidateRead.flank h (.ptr i) (field right)=some (p,q)) :
    payloadAt h i=some p ∧ edge h i right q := by
  cases a : payloadAt h i with
  | none => simp [Direct.CandidateRead.flank,a] at hit
  | some p' =>
    cases v : FingerTree.Code.read h i (field right) with
    | none => simp [Direct.CandidateRead.flank,a,v] at hit
    | some tag =>
      cases tag with
      | scalar => simp [Direct.CandidateRead.flank,a,v] at hit
      | nil =>
        obtain ⟨rfl,rfl⟩ : p'=p ∧ none=q := by simpa [Direct.CandidateRead.flank,a,v] using hit
        exact ⟨rfl,v⟩
      | ptr j =>
        cases b : payloadAt h j with
        | none => simp [Direct.CandidateRead.flank,a,v,b] at hit
        | some y =>
          obtain ⟨rfl,rfl⟩ : p'=p ∧ some y=q := by simpa [Direct.CandidateRead.flank,a,v,b] using hit
          exact ⟨rfl,j,v,b⟩

theorem unpack {h i row} (stored : decode h i=some row) :
    ∃p l r,payloadAt h i=some p ∧ edge h i true l ∧ edge h i false r ∧ row=CandidateWindow.raw l p r := by
  cases a : Direct.CandidateRead.flank h (.ptr i) 8 with
  | none => simp [decode,a] at stored
  | some x =>
    cases b : Direct.CandidateRead.flank h (.ptr i) 1 with
    | none => simp [decode,a,b] at stored
    | some y =>
      obtain ⟨p,l⟩ := x
      obtain ⟨q,r⟩ := y
      obtain ⟨key,lo⟩ := flank (right:=true) a
      exact ⟨p,l,r,key,lo,(flank (right:=false) b).2,by simpa [decode,a,b] using stored.symm⟩

theorem bits (p : Point) (l r red blue : Option Point) :
    color (CandidateWindow.raw l p r) red blue=(colorBit false p r red,colorBit true p l blue) := by
  have symm (q : Point) : edgeSlope q p=edgeSlope p q := edge_flip q p
  cases red <;> cases blue <;> cases l <;> cases r <;>
    simp [color,CandidateWindow.raw,colorBit,active,under,below,symm]
  all_goals
    try constructor
    all_goals
      congr 2

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
