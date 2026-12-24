module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverDescend
import Mathlib.Tactic

/-! One descent through a digit, a split block or a full tier. A tier's upper test is evaluated only on the right branch of the lower test. -/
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

def fork (before : Bool) : Code :=
  let readAt : Code := if before then assign (.copy 139 147) else load 140 1 147
  .seq readAt (observe (descend 2) (changeBase 1 3))

def expand : Code :=
  .seq (load 140 1 147) <| observe (descend 2) <|
    .seq (load 140 4 147) (observe (changeBase 1 3) (changeBase 4 5))

theorem fork_exec {p : Ptr} {i u w} {l r : FBody}
    (win : Direct.Junction.Window s.heap loc sl xs) (args : InputsAt s xs red blue)
    (ptr : s.reg 140=.ptr i) (base : s.reg 139=encode a) (mem : member xs a)
    (ok : member xs p) (pivot : read s.heap i 1=some (encode p))
    (left : read s.heap i 2=some u) (right : read s.heap i 3=some w)
    (first : Stored s.heap xs l u) (second : Stored s.heap xs r w) (before : Bool) :
    Responds s xs (fork before) (applyShape s.heap xs red blue a (.fork before p l r)) := by
  have low (t : Mem) (same : Still s t) :=
    descend_exec 2 (same.body.trans ptr) (same.heap ▸ left) (same.base.trans base) mem (same.heap ▸ first)
  have high (t : Mem) (same : Still s t) :=
    change_base 1 3 (same.body.trans ptr) (same.heap ▸ pivot) (same.heap ▸ right) ok (same.heap ▸ second)
  cases before
  · exact read_branch win args ptr ok pivot low high
  let v := s.put 147 (s.reg 139)
  have stable := Still.pivot s (s.reg 139)
  exact Responds.seq (show (assign (.copy 139 147) : Code).exec s=some v from rfl) stable
    (observe_exec (s:=v) win (args.keep stable.toSame) mem base
      (fun _ m => low _ (stable.trans m)) (fun _ m => high _ (stable.trans m)))

theorem expand_exec {p q : Ptr} {i u v w} {l m r : FBody}
    (win : Direct.Junction.Window s.heap loc sl xs) (args : InputsAt s xs red blue)
    (ptr : s.reg 140=.ptr i) (base : s.reg 139=encode a) (mem : member xs a)
    (lo : member xs p) (hi : member xs q)
    (low : read s.heap i 1=some (encode p)) (high : read s.heap i 4=some (encode q))
    (left : read s.heap i 2=some u) (center : read s.heap i 3=some v) (right : read s.heap i 5=some w)
    (one : Stored s.heap xs l u) (two : Stored s.heap xs m v) (three : Stored s.heap xs r w) :
    Responds s xs expand (applyShape s.heap xs red blue a (.expand p q l m r)) := by
  refine read_branch win args ptr lo low ?_ ?_
  · intro t st
    exact descend_exec 2 (st.body.trans ptr) (st.heap ▸ left) (st.base.trans base) mem (st.heap ▸ one)
  intro t st
  have sec := read_branch (s:=t) (st.heap ▸ win) (args.keep st.toSame) (st.body.trans ptr) hi
    (st.heap ▸ high)
    (fun v m => let keep := st.trans m
      change_base 1 3 (keep.body.trans ptr) (keep.heap ▸ low) (keep.heap ▸ center) lo (keep.heap ▸ two))
    (fun v m => let keep := st.trans m
      change_base 4 5 (keep.body.trans ptr) (keep.heap ▸ high) (keep.heap ▸ right) hi (keep.heap ▸ three))
  rw [st.heap] at sec
  exact sec

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
