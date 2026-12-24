module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Code
import Mathlib.Tactic

/-! A postfix expression per probe, with each inverted turn bound to its
actual two exact contact queries and the saved reverse job. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}

def Seal (τ : Params) (e f : EdgeEquality S T H) (job : BandJob) : Prop :=
  ∃ s t g h q r xs ys left right, Contact.Pushed s t q r job g ∧
    Contact.Result h false τ xs ys T e left q ∧ Contact.Result h true τ xs ys T f right r

theorem Seal.of_push {q r : Exact.Query} {xs ys : List Loc} {left right : State}
    (push : Contact.Pushed s v q r d g) (one : Contact.Result h false τ xs ys T e left q)
    (two : Contact.Result h true τ xs ys T f' right r) :
    Seal τ e f' d := ⟨s,v,g,h,q,r,xs,ys,left,right,push,one,two⟩

/-- The first index is the sequence on the stack, the second is in
geometric order, the third is the required reverse-geometric stack. -/
inductive Order (τ : Params) : List Op → List (StoredBand S T H) → List Op → Prop
  | pause {z p a b u} (ok : Matches τ (.normal a b u) z) :
      Order τ [.pause z p] [.normal a b u] [.pause z p]
  | select {i ls rs L R xs ys} (left : Order τ ls L xs) (right : Order τ rs R ys) :
      Order τ (ls ++ rs ++ [.select i]) (L ++ R) (ys ++ xs)
  | invert {d e f ls rs L R xs ys} (proof : Seal τ e f d)
      (left : Order τ ls L xs) (right : Order τ rs R ys) :
      Order τ (rs ++ ls ++ [.invert d]) (L ++ .inverted e f :: R) (ys ++ .invert d :: xs)

inductive Forest (τ : Params) (W : EdgeWindows S (discretize T H)) :
    List (Job S T H) → List Op → List (Report S T H) → Prop
  | nil : Forest τ W [] [] []
  | cons {j : Job S T H} {js os ops bs es out rs}
      (run : CellTrace W j.a j.d j.state bs es) (enc : Order τ os bs out)
      (tail : Forest τ W js ops rs) : Forest τ W (j::js) (ops ++ os) ((bs,es)::rs)

theorem Forest.reports (ok : Forest τ W js os rs) : Reports W js rs := by
  induction ok with
  | nil => exact .nil
  | cons run _ _ ih => exact .cons run ih


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
