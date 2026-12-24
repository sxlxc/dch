module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowPair
public import DCH.Merger.Machine.ScanPivotDynamicReopen
import Mathlib.Tactic

/-! Pointer fields for the ordinary splitter probe path. A branch carries its pivot and two descendants, or two pivots and three descendants. The upper pivot of a tier is the stationary predecessor of its right digit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

abbrev FBody := Body Ptr
abbrev Active := Dynamic.Finger Ptr

inductive Shape where
  | terminal
  | jump (child : FBody)
  | fork (base : Bool) (pivot : Ptr) (left right : FBody)
  | expand (low upper : Ptr) (left center right : FBody)

def shape (h : Storage) (xs : List ℕ) : FBody → Shape
  | .rise .empty | .strip [] | .end_ => .terminal
  | .rise (.single b) => .jump (.down b)
  | .rise (.tier l r m) =>
    let p := (l.rows.getLast (by have := l.small;intro e;rw [e,List.length_nil] at this;omega)).hi
    let q := (r.rows.getLast (by have := r.small;intro e;rw [e,List.length_nil] at this;omega)).lo
    .expand p (move h xs true q) (.strip l.rows) (.rise m) (.strip r.rows.reverse)
  | .strip (x::rest) => .fork false x.hi (.down x) (.strip rest)
  | .down (h:=0) x => .fork true x.hi .end_ .end_
  | .down (h:=_+1) x =>
    let l := (split false x).1
    let r := (split false x).2
    .fork false l.hi (.down l) (.down r)

def decideAt (res : Decision Ptr) (left right : Signal Ptr) : Signal Ptr :=
  match res with
  | .found _ => .hit
  | .pause => .stop
  | .left => left
  | .right => right

def applyShape (h : Storage) (xs : List ℕ) (red blue : Option Point) (a : Ptr) : Shape → Signal Ptr
  | .terminal => decideAt (result h xs red blue a) (.next ⟨a,.end_⟩) (.next ⟨a,.end_⟩)
  | .jump t => .next ⟨a,t⟩
  | .fork before p l r => decideAt (result h xs red blue (if before then a else p)) (.next ⟨a,l⟩) (.next ⟨p,r⟩)
  | .expand p q l m r => decideAt (result h xs red blue p) (.next ⟨a,l⟩)
      (decideAt (result h xs red blue q) (.next ⟨p,m⟩) (.next ⟨q,r⟩))

local notation "way" => (tape h xs.head? xs.getLast?)
local notation "goal_" => (Direct.Junction.evaluate h red blue)

private theorem turn_eq (p : Ptr) (x y : Active) :
    Dynamic.turn way goal_ p x y=decideAt (result h xs red blue p) (.next x) (.next y) := by
  change _=decideAt (testPair goal_ (p,(way).next p)) _ _
  rw [Dynamic.turn]
  cases testPair goal_ (p,(way).next p) <;> rfl

private theorem expand_eq (p q : Ptr) (x y z : Active) :
    expandAt way goal_ p q x y z=decideAt (result h xs red blue p) (.next x)
      (decideAt (result h xs red blue q) (.next y) (.next z)) := by
  change _=decideAt (testPair goal_ (p,(way).next p)) _ _
  rw [expandAt,turn_eq]
  cases testPair goal_ (p,(way).next p) <;> rfl

theorem apply_shape (h : Storage) (xs : List ℕ) (red blue : Option Point) (a : Ptr) (b : FBody) :
    applyShape h xs red blue a (shape h xs b)=
      choose (tape h xs.head? xs.getLast?) (Direct.Junction.evaluate h red blue) a b := by
  cases b with
  | end_ => rw [shape,applyShape,Dynamic.choose,turn_eq]
  | rise t =>
    cases t
    · rw [shape,applyShape,Dynamic.choose,turn_eq]
    · rfl
    simp only [shape,applyShape,Dynamic.choose,expand_eq]
    rfl
  | strip ys => cases ys <;> simp only [shape,applyShape,Dynamic.choose,turn_eq,↓reduceIte,Bool.false_eq_true]
  | @down n x => cases n <;> simp only [shape,applyShape,Dynamic.choose,turn_eq,↓reduceIte,Bool.false_eq_true]

inductive Stored (h : Storage) (xs : List ℕ) : FBody → Word → Prop
  | terminal {b} (kind : shape h xs b=.terminal) : Stored h xs b .nil
  | jump {b t i w} (kind : shape h xs b=.jump t)
      (tag : read h i 0=some (.scalar 0)) (child : read h i 2=some w)
      (ready : Stored h xs t w) : Stored h xs b (.ptr i)
  | fork {b g p l r i u v} (kind : shape h xs b=.fork g p l r) (in_ : member xs p)
      (tag : read h i 0=some (.scalar (if g then 1 else 2))) (pivot : read h i 1=some (encode p))
      (left : read h i 2=some u) (right : read h i 3=some v)
      (one : Stored h xs l u) (two : Stored h xs r v) : Stored h xs b (.ptr i)
  | expand {b p q l c r i u v w} (kind : shape h xs b=.expand p q l c r)
      (lo : member xs p) (hi : member xs q)
      (tag : read h i 0=some (.scalar 3)) (low : read h i 1=some (encode p))
      (high : read h i 4=some (encode q))
      (left : read h i 2=some u) (center : read h i 3=some v) (right : read h i 5=some w)
      (one : Stored h xs l u) (two : Stored h xs c v) (three : Stored h xs r w) : Stored h xs b (.ptr i)

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
