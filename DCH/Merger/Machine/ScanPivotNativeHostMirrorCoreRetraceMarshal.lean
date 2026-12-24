module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceFrame
import Mathlib.Tactic

/-! The scalar replay has no abstract initial registers. Copying the slice length, depth and four observed cutoffs and clearing every temporary is a fixed, charged script. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

variable {a b c d : Bank} {x y : ℝ} {n k m j lo hi u z : ℕ}
variable {P Q : Routine R F} {i l : Slot}

variable {first : Bool} {read prev now : Bits}

variable {cur : Replay.Cursor} {st : Mode} {flags : Option (List ℕ)} {acc : List ℕ}

variable {old new : Bits} {c₀ c₁ : ProtectedColoring n}
  {oldTest newTest : Ptr → Bool × Bool} {tree : Tower Ptr 0}

variable {s t v : Mem}

variable {r e q f : ℕ}

def table (n k r e q f : ℕ) : Bank := fun i =>
  match i.val with
  | 0 => n
  | 1 => power (k+1)+1
  | 2 => r
  | 3 => r
  | 4 => e
  | 5 => e
  | 6 => q
  | 7 => q
  | 8 => f
  | 9 => f
  | 10 => k
  | 11 => 0
  | 12 => 1
  | 13 => 1/2
  | _ => 0

structure Cutoffs (s : Mem) (n k r e q f : ℕ) : Prop where
  size : s.reg 177=.scalar n
  depth : s.reg 178=.scalar k
  side : s.reg 171=.scalar (power (k+1)+1)
  oldR : s.reg 179=.scalar r
  oldB : s.reg 180=.scalar e
  newR : s.reg 181=.scalar q
  newB : s.reg 182=.scalar f

def marshal : Code := ops [
  .assignment (.copy 177 150),
  .assignment (.copy 171 151),
  .assignment (.copy 179 152),
  .assignment (.copy 179 153),
  .assignment (.copy 180 154),
  .assignment (.copy 180 155),
  .assignment (.copy 181 156),
  .assignment (.copy 181 157),
  .assignment (.copy 182 158),
  .assignment (.copy 182 159),
  .assignment (.copy 178 160),
  .assignment (.constant (0) 161),
  .assignment (.constant (1) 162),
  .assignment (.constant (1/2) 163),
  .assignment (.constant (0) 164),
  .assignment (.constant (0) 165),
  .assignment (.constant (0) 166),
  .assignment (.constant (0) 167),
  .assignment (.constant (0) 168),
  .assignment (.constant (0) 169),
  .assignment (.constant (0) 170),
  .assignment (.constant (0) 171),
  .assignment (.constant (0) 172),
  .assignment (.constant (0) 173),
  .assignment (.constant (0) 174),
  .assignment (.constant (0) 175),
  .assignment (.constant (0) 176),
  .assignment (.constant (0) 177),
  .assignment (.constant (0) 178),
  .assignment (.constant (0) 179),
  .assignment (.constant (0) 180),
  .assignment (.constant (0) 181),
  .assignment (.constant (0) 182),
  .assignment (.constant (0) 183),
  .assignment (.constant (0) 184)]

def captured (s : Mem) : Mem :=
  ((((((((((((((((((((((((((((((((((s.put 150 (s.reg 177)).put 151 (s.reg 171)).put 152 (s.reg 179)).put 153 (s.reg 179)).put 154 (s.reg 180)).put 155 (s.reg 180)).put 156 (s.reg 181)).put 157 (s.reg 181)).put 158 (s.reg 182)).put 159 (s.reg 182)).put 160 (s.reg 178)).put 161 (.scalar (0))).put 162 (.scalar (1))).put 163 (.scalar (1/2))).put 164 (.scalar (0))).put 165 (.scalar (0))).put 166 (.scalar (0))).put 167 (.scalar (0))).put 168 (.scalar (0))).put 169 (.scalar (0))).put 170 (.scalar (0))).put 171 (.scalar (0))).put 172 (.scalar (0))).put 173 (.scalar (0))).put 174 (.scalar (0))).put 175 (.scalar (0))).put 176 (.scalar (0))).put 177 (.scalar (0))).put 178 (.scalar (0))).put 179 (.scalar (0))).put 180 (.scalar (0))).put 181 (.scalar (0))).put 182 (.scalar (0))).put 183 (.scalar (0))).put 184 (.scalar (0))

theorem marshal_exec (v : Cutoffs s n k r e q f) :
    marshal.exec s=some (fill s (table n k r e q f)) := by
  have ex : marshal.exec s=some (captured s) := rfl
  have fixed_ := bounded_ok (by decide : bounded 150 185 marshal=true) ex
  refine ex.trans (congrArg some (fixed_.filled ?_))
  intro i
  fin_cases i <;> first | rfl | exact v.size | exact v.side | exact v.depth | exact v.oldR | exact v.oldB | exact v.newR | exact v.newB

theorem views (n k r e q f : ℕ) :
    Views (table n k r e q f) k (colors r e) (colors q f) := by
  refine ⟨⟨rfl,rfl,rfl⟩,rfl,fun j => ?_,fun j => ?_⟩
  · dsimp only [sample]
    split <;> change (decide (¬(r:ℝ)<j),decide ((e:ℝ)<j))=colors r e j <;> simp [colors]
  dsimp only [sample]
  split <;> change (decide (¬(q:ℝ)<j),decide ((f:ℝ)<j))=colors q f j <;> simp [colors]

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
