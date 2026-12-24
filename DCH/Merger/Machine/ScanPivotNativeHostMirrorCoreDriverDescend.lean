module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverObserve
import Mathlib.Tactic

/-! Read one child link and optionally its new base pointer. An empty controller needs no allocation and keeps the terminal base when resumed. -/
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

variable {s t v : Mem} {f : Active} {z : Signal Ptr}
local notation "way" => (tape s.heap xs.head? xs.getLast?)
local notation "goal_" => (Direct.Junction.evaluate s.heap red blue)

def descend (field : Fin 9) : Code := .seq (load 140 field 140) (set 141 1)

def changeBase (item child : Fin 9) : Code := .seq (load 140 item 139) (descend child)

theorem descend_exec {p : Ptr} {b : FBody} {i w} (field : Fin 9)
    (ptr : s.reg 140=.ptr i) (next : read s.heap i field=some w)
    (base : s.reg 139=encode p) (valid : member xs p) (hold : Stored s.heap xs b w) :
    Responds s xs (descend field) (.next ⟨p,b⟩) := by
  let u := s.put 140 w
  have rd : (load 140 field 140 : Code).exec s=some u := read_exec ptr next
  have keep : Same s u := ⟨rfl,fun _ m => Function.update_of_ne (safe_ne m 140 (by decide) (by decide)) ..⟩
  exact ⟨u.put 141 (.scalar 1),by simp only [descend,Script.exec,rd,Option.bind_some];rfl,
    keep.trans (Still.put u _).toSame,rfl,base,valid,hold⟩

theorem change_base {p : Ptr} {b : FBody} {i w} (item child : Fin 9)
    (ptr : s.reg 140=.ptr i) (base : read s.heap i item=some (encode p))
    (next : read s.heap i child=some w) (valid : member xs p) (hold : Stored s.heap xs b w) :
    Responds s xs (changeBase item child) (.next ⟨p,b⟩) := by
  let u := s.put 139 (encode p)
  have rd : (load 140 item 139 : Code).exec s=some u := read_exec ptr base
  have keep : Same s u := ⟨rfl,fun _ m => Function.update_of_ne (safe_ne m 139 (by decide) (by decide)) ..⟩
  obtain ⟨v,exec,e,flag_,at_⟩ := descend_exec (s:=u) child ptr next rfl valid hold
  exact ⟨v,by simp only [changeBase,Script.exec,rd,Option.bind_some,exec],keep.trans e,flag_,at_⟩

theorem Still.pivot (s : Mem) (w : Word) : Still s (s.put 147 w) := by
  refine ⟨⟨rfl,fun j m => Function.update_of_ne ?_ ..⟩,rfl,rfl⟩
  intro eq
  subst j
  exact (by decide : ¬safe 147) m

theorem repeat_terminal (at_ : s.reg 140=.nil) (base : s.reg 139=encode a) (valid : member xs a) :
    Responds s xs (set 141 1) (.next ⟨a,.end_⟩) := by
  refine ⟨s.put 141 (.scalar 1),rfl,(Still.put s _).toSame,rfl,base,valid,?_⟩
  change Stored s.heap xs Body.end_ (s.reg 140)
  rw [at_]
  exact .terminal rfl

def terminal : Code := .seq (assign (.copy 139 147)) (observe (set 141 1) (set 141 1))

theorem terminal_exec (win : Direct.Junction.Window s.heap loc sl xs) (args : InputsAt s xs red blue)
    (ptr : s.reg 140=.nil) (base : s.reg 139=encode a) (valid : member xs a) :
    Responds s xs terminal (applyShape s.heap xs red blue a .terminal) := by
  let u := s.put 147 (s.reg 139)
  have same := Still.pivot s (s.reg 139)
  have finish (t : Mem) (m : Still u t) :=
    repeat_terminal (m.body.trans ptr) (m.base.trans base) valid
  exact Responds.seq (show (assign (.copy 139 147) : Code).exec s=some u from rfl) same
    (observe_exec win (args.keep same.toSame) valid (show u.reg 147=encode a from base) finish finish)

theorem read_branch {item : Fin 9} {i : ℕ} {p : Ptr} {l r : Code} {x y : Signal Ptr}
    (win : Direct.Junction.Window s.heap loc sl xs) (args : InputsAt s xs red blue)
    (ptr : s.reg 140=.ptr i) (valid : member xs p) (pivot : read s.heap i item=some (encode p))
    (left : ∀t : Mem,Still s t → Responds t xs l x)
    (right : ∀t : Mem,Still s t → Responds t xs r y) :
    Responds s xs (.seq (load 140 item 147) (observe l r)) (decideAt (result s.heap xs red blue p) x y) := by
  let u := s.put 147 (encode p)
  have same := Still.pivot s (encode p)
  exact Responds.seq (show (load 140 item 147 : Code).exec s=some u from read_exec ptr pivot) same
    (observe_exec win (args.keep same.toSame) valid (show u.reg 147=encode p from rfl)
      (fun t m => left t (same.trans m)) (fun t m => right t (same.trans m)))

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
