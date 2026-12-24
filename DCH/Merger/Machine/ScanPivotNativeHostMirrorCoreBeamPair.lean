module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamGrowth
import Mathlib.Tactic

/-! Run both physical shots consecutively on a descriptor. All arguments for the second shot are read from the previous site's output descriptor on the already extended heap. -/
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

structure LoadedEnd (s : Mem) (i : ℕ) (end_ : initial_) : Prop where
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0
  one : s.reg 142=.scalar 1
  origin : s.reg 136=.ptr i
  status : s.reg 137=kind end_

def position : Code := .seq (assign (.copy 136 144)) <| .seq (assign (.copy 137 147))
  (assign (.copy 138 145))

def take (dir : Bool) : Routine R F := .seq 5 (position.code 5) (refresh dir)

theorem take_runs (ready : LoadedEnd s i end_)
    (th : Thread s.heap roof_ loc) (model : RoofSite X T (discretize T G) G lo hi)
    (station : Retained s.heap i lo hi dir end_)
    (cursor : AtRank roof_ loc (array.store.index (column lo hi dir)) (s.reg 138) next) :
    ∃t,(take dir).Runs s t (1000*(closedColumns roof_ lo hi+4)+8) (s.size+1) ∧
      ShotFrame s t ∧ exitSample t.heap (t.reg 149) (color dir end_) := by
  let u := ((s.put 144 (s.reg 136)).put 147 (s.reg 137)).put 145 (s.reg 138)
  have ex : position.exec s=some u := rfl
  have args : Request u i end_ := ⟨ready.nil_,ready.zero,ready.one,ready.status,ready.origin⟩
  obtain ⟨t,run,post,ans⟩ := refresh_runs args th model station cursor
  have both := Routine.seq_runs 5 (position.sound 5 ex).1 run
  have bound : position.cost≤7 := by decide
  have eq : u.size=s.size := rfl
  refine ⟨t,both.mono (by omega) (by omega),⟨post.growth,?_,post.peak⟩,ans⟩
  intro j lt
  have ne (k : Reg) (hi : 143≤k.val) : j≠k := fun e => (lt.trans_le hi).ne (congrArg Fin.val e)
  exact (post.regs _ lt).trans (by simp [u,Store.put,ne 144 (by decide),ne 145 (by decide),ne 147 (by decide)])

def transfer : Code := .seq (assign (.copy 149 140)) <| .seq (load 135 2 136) <|
  .seq (load 135 8 137) (load 135 0 138)

theorem transfer_exec (ready : LoadedEnd s i left)
    (data : Descriptor s.heap (s.reg 135) prev low high (.ptr j) p)
    (test : read s.heap data.id 8=some (kind right_)) :
    ∃t,transfer.exec s=some t ∧ t.heap=s.heap ∧ LoadedEnd t j right_ ∧ t.reg 138=low ∧
      t.reg 140=s.reg 149 ∧ ∀k : Reg,k.val<136 → t.reg k=s.reg k := by
  let u := s.put 140 (s.reg 149)
  let v := u.put 136 (.ptr j)
  let w := v.put 137 (kind right_)
  let t := w.put 138 low
  have copy : (assign (.copy 149 140) : Code).exec s=some u := rfl
  have guard : (load 135 2 136 : Code).exec u=some v := read_exec data.port data.guard
  have kind_ : (load 135 8 137 : Code).exec v=some w := read_exec data.port test
  have finger : (load 135 0 138 : Code).exec w=some t := read_exec data.port data.low
  refine ⟨t,?_,rfl,⟨ready.nil_,ready.zero,ready.one,rfl,rfl⟩,rfl,rfl,?_⟩
  · simp only [transfer,Script.exec,copy,guard,kind_,finger,Option.bind_some]
  intro k lt
  have ne (j : Reg) (hi : 136≤j.val) : k≠j := fun e => (lt.trans_le hi).ne (congrArg Fin.val e)
  simp [t,w,v,u,Store.put,ne 136 (by decide),ne 137 (by decide),ne 138 (by decide),ne 140 (by decide)]


theorem LoadedEnd.post (args : LoadedEnd s i end_) (k : ShotFrame s t) : LoadedEnd t i end_ :=
  ⟨(k.regs _ (by decide)).trans args.nil_,(k.regs _ (by decide)).trans args.zero,
    (k.regs _ (by decide)).trans args.one,(k.regs _ (by decide)).trans args.origin,
    (k.regs _ (by decide)).trans args.status⟩

def pair : Routine R F := .seq 5 (take true) (.seq 5 (transfer.code 5) (take false))

theorem pair_runs (ready : LoadedEnd s i left)
    (data : Descriptor s.heap (s.reg 135) prev low high (.ptr j) p)
    (test : read s.heap data.id 8=some (kind right_))
    (th : Thread s.heap roof_ loc) (model : RoofSite X T (discretize T G) G lo hi)
    (red : Retained s.heap i lo hi true left) (blue : Retained s.heap j lo hi false right_)
    (start : AtRank roof_ loc (array.store.index lo) (s.reg 138) next)
    (stop : AtRank roof_ loc (array.store.index hi) low high) :
    ∃t,pair.Runs s t (2000*(closedColumns roof_ lo hi+4)+30) (s.size+2) ∧
      Grows s.heap t.heap ∧ (∀k : Reg,k.val<136 → t.reg k=s.reg k) ∧
      LoadedEnd t j right_ ∧ t.reg 138=low ∧ exitSample t.heap (t.reg 140) (color true left) ∧
      exitSample t.heap (t.reg 149) (color false right_) := by
  obtain ⟨u,first,firstFrame,redValue⟩ := take_runs ready th model red (array:=array) start
  have r : Descriptor u.heap (u.reg 135) prev low high (.ptr j) p := by
    rw [firstFrame.regs _ (by decide)];exact data.grow firstFrame.growth
  have id_ : r.id=data.id := Word.ptr.inj (r.port.symm.trans ((firstFrame.regs _ (by decide)).trans data.port))
  obtain ⟨v,move,heap,args,low_,value,k⟩ := transfer_exec (ready.post firstFrame) r
    (right_:=right_) (by rw [id_];exact firstFrame.growth.read test)
  have old : Grows s.heap v.heap := heap ▸ firstFrame.growth
  obtain ⟨t,second,lastFrame,blueValue⟩ := take_runs args (th.grows old) model (blue.grows old)
    (array:=array) (next:=high) (by rw [low_];exact stop)
  have run := Routine.seq_runs 5 first (Routine.seq_runs 5 (transfer.sound 5 move).1 second)
  have cost : transfer.cost≤10 := by decide
  have size : v.size=u.size := congrArg (fun h => h.keys.card) heap
  have peak := firstFrame.peak
  refine ⟨t,run.mono (by omega) (by omega),old.trans lastFrame.growth,
    fun j lt => (lastFrame.regs _ (by omega)).trans ((k _ lt).trans (firstFrame.regs _ (by omega))),
    args.post lastFrame,(lastFrame.regs _ (by decide)).trans low_,?_,blueValue⟩
  rw [lastFrame.regs _ (by decide),value]
  exact exit_grows (show Grows u.heap t.heap from heap ▸ lastFrame.growth) redValue

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
