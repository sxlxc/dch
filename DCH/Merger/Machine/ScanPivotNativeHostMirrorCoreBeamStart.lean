module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamLoop
import Mathlib.Tactic

/-! Save the initial descriptor and both contact fingers before the shot loop. The full interface then needs no extra arguments beyond the physical classifier output. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}
open Historical
variable {T : Finset Point} {G : Finset Shortcut} {lo hi : ℝ} {next : Word}
local notation "roof_" => UpperChain (discretize T G)
local notation "ray_" => PointCertificate X T G
variable {cert : PointCertificate X T G} {array : AlignedArray (UpperChain (discretize T G)) lo hi}

local notation "initial_" => InitialEnd X T (discretize T G) G
variable {end_ : InitialEnd X T (discretize T G) G}

variable {V : Finset Point} {tab : CandidateTable X}
local notation "prior_" => SiteEnd X V G
local notation "edited_" => Updated T (discretize T G) G
local notation "old_" => PointCertificate X V G
variable {l m n : SiteEnd X V G} {addr : SiteEnd X V G→ℕ}

variable {left right_ : InitialEnd X T (discretize T G) G}
variable {low high prev front tip rest : Word}

variable {arr : ColumnArray (UpperChain (discretize T G))}
variable {a₀ : Updated T (discretize T G) G l} {b₀ : Updated T (discretize T G) G m}

variable {sites : Sites tab l n} {base : Finset ℕ} {bands : List (SiteBand X T G)}

def hold : Code := .seq (assign (.copy 150 127)) <| .seq (assign (.copy 141 128)) <|
  .seq (assign (.copy 140 129)) <| .seq (assign (.copy 156 130)) <|
  .seq (assign (.copy 143 131)) <| .seq (assign (.copy 144 132)) (assign (.copy 145 133))

def kept (s : Mem) :=
  ((((((s.put 127 (s.reg 150)).put 128 (s.reg 141)).put 129 (s.reg 140)).put 130 (s.reg 156)).put 131
    (s.reg 143)).put 132 (s.reg 144)).put 133 (s.reg 145)

structure Original (s t : Mem) : Prop where
  row : t.reg 127=s.reg 150
  high : t.reg 128=s.reg 141
  low : t.reg 129=s.reg 140
  status : t.reg 130=s.reg 156
  x : t.reg 131=s.reg 143
  y : t.reg 132=s.reg 144
  d : t.reg 133=s.reg 145
  regs : ∀i : Reg,i.val<127 → t.reg i=s.reg i

theorem Original.trans (init : Original s t) (keep : ∀i : Reg,i.val<134 → w.reg i=t.reg i) : Original s w :=
  ⟨(keep _ (by decide)).trans init.row,(keep _ (by decide)).trans init.high,
    (keep _ (by decide)).trans init.low,(keep _ (by decide)).trans init.status,
    (keep _ (by decide)).trans init.x,(keep _ (by decide)).trans init.y,
    (keep _ (by decide)).trans init.d,fun j lt => (keep _ (by omega)).trans (init.regs _ lt)⟩

theorem held (s : Mem) : Original s (kept s) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k lt
  have ne (j : Reg) (hi : 127≤j.val) : k≠j := fun e => (lt.trans_le hi).ne (congrArg Fin.val e)
  simp [kept,Store.put,ne 127 (by decide),ne 128 (by decide),ne 129 (by decide),ne 130 (by decide),
    ne 131 (by decide),ne 132 (by decide),ne 133 (by decide)]

def begin_ : Code := .seq (assign (.clear 134)) <| .seq (assign (.copy 150 135)) <|
  .seq (assign (.copy 60 136)) <| .seq (assign (.copy 156 137)) <| .seq (assign (.copy 140 138)) <|
  .seq (set 142 1) flag

def launch : Code := .seq hold begin_

theorem launch_exec (s : Mem) (none_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (source : s.reg 60=.ptr i) (status : s.reg 156=kind end_) :
    ∃u,launch.exec s=some u ∧ u.heap=s.heap ∧ Original s u ∧ LoadedEnd u i end_ ∧ u.reg 134=.nil ∧
      u.reg 135=s.reg 150 ∧ u.reg 138=s.reg 140 ∧ u.reg 139=reuseBit (s.reg 150) := by
  let a := kept s
  let b := (((((a.put 134 .nil).put 135 (s.reg 150)).put 136 (s.reg 60)).put 137 (s.reg 156)).put 138 (s.reg 140)).put 142 (.scalar 1)
  let u := b.put 139 (reuseBit (s.reg 150))
  have first : hold.exec s=some a := rfl
  have second : begin_.exec a=some u := flag_exec b none_
  refine ⟨u,by simp only [launch,Script.exec,first,Option.bind_some,second],rfl,(held s).trans ?_,
    ⟨none_,zero,rfl,source,status⟩,rfl,rfl,rfl,rfl⟩
  intro k lt
  have ne (j : Reg) (hi : 134≤j.val) : k≠j := fun e => (lt.trans_le hi).ne (congrArg Fin.val e)
  simp [u,b,a,Store.put,ne 134 (by decide),ne 135 (by decide),ne 136 (by decide),ne 137 (by decide),
    ne 138 (by decide),ne 139 (by decide),ne 142 (by decide)]

def shots : Routine R F := .seq 5 (launch.code 5) loop

theorem shots_runs (s : Mem) (none_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (source : s.reg 60=.ptr (addr l)) (status : s.reg 156=kind a₀.current)
    (issued : Issued s.heap loc addr tab sites a₀ arr bands base (s.reg 140) (s.reg 141) .nil (s.reg 150))
    (model : RoofSite X T (discretize T G) G l.point.1 n.point.1)
    (shrink : upperClosure T⊆upperClosure V)
    (valid : ∀x∈Icc l.point.1 n.point.1,arr.Valid x)
    (rank : arr.index l.point.1=arr.keys.first)
    (anchors : ∀p∈l::sites.records,BackedAt s.heap addr p)
    (th : Thread s.heap roof_ loc) :
    ∃t,shots.Runs s t (cost roof_ sites+32) (s.size+3*sites.records.length) ∧
      Grows s.heap t.heap ∧ Original s t ∧
      Refreshed t.heap loc addr tab sites a₀ arr bands base (t.reg 129) (t.reg 128) .nil (t.reg 127) .nil (t.reg 134) := by
  obtain ⟨u,start_,heap,hold,ready,empty,row,cursor,flag⟩ := launch_exec s none_ zero source status
  obtain ⟨t,run,g,keep,data⟩ := loop_runs issued model shrink valid rank anchors th u
    (heap ▸ Grows.refl _) ready cursor row flag
  have both := Routine.seq_runs 5 (launch.sound 5 start_).1 run
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have bill : launch.cost≤31 := by decide
  have old := hold.trans keep
  refine ⟨t,both.mono (by omega) (by omega),heap ▸ g,old,?_⟩
  rw [old.low,old.high,old.row]
  rw [empty] at data
  exact data

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
