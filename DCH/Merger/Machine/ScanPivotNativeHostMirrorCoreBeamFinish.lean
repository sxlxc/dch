module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamPush
import Mathlib.Tactic

/-! Advance the pair scan using the already materialized descriptor successor. A nil successor terminates it. -/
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

def flag : Code := .branch (.equal 135 5) (set 139 0) (set 139 1)

theorem flag_exec (s : Mem) (none_ : s.reg 5=.nil) :
    flag.exec s=some (s.put 139 (reuseBit (s.reg 135))) := by
  by_cases at_ : s.reg 135=.nil <;>
    simp [flag,reuseBit,Script.exec,Comparison.target,none_,at_,BridgeCode.set,assign,Atom.exec,Assignment.eval]

def onward : Code := .seq (assign (.copy 149 134)) (.seq (load 135 6 135) flag)

theorem onward_exec (ready : LoadedEnd s i end_)
    (ptr : s.reg 135=.ptr j) (link : read s.heap j 6=some next) :
    ∃t,onward.exec s=some t ∧ t.heap=s.heap ∧ LoadedEnd t i end_ ∧
      t.reg 134=s.reg 149 ∧ t.reg 135=next ∧ t.reg 138=s.reg 138 ∧ t.reg 139=reuseBit next ∧
      ∀k : Reg,k.val<134 → t.reg k=s.reg k := by
  let u := s.put 134 (s.reg 149)
  let v := u.put 135 next
  let t := v.put 139 (reuseBit next)
  have copy : (assign (.copy 149 134) : Code).exec s=some u := rfl
  have hop : (load 135 6 135 : Code).exec u=some v := read_exec ptr link
  have go : flag.exec v=some t := flag_exec v ready.nil_
  refine ⟨t,?_,rfl,⟨ready.nil_,ready.zero,ready.one,ready.origin,ready.status⟩,rfl,rfl,rfl,rfl,?_⟩
  · simp only [onward,Script.exec,copy,hop,go,Option.bind_some]
  intro k lt
  have ne (j : Reg) (hi : 134≤j.val) : k≠j := fun e => (lt.trans_le hi).ne (congrArg Fin.val e)
  simp [t,v,u,Store.put,ne 134 (by decide),ne 135 (by decide),ne 139 (by decide)]

def emit : Routine R F := .seq 5 push (onward.code 5)

theorem emit_runs (ready : LoadedEnd s i right_)
    (ptr : s.reg 135=.ptr j) (link : read s.heap j 6=some next) (point : Sample s.heap j p)
    (red : exitSample s.heap (s.reg 140) (color true left))
    (blue : exitSample s.heap (s.reg 149) (color false right_)) :
    ∃t,emit.Runs s t 52 (s.size+1) ∧ Grows s.heap t.heap ∧ (∀k : Reg,k.val<134 → t.reg k=s.reg k) ∧
      LoadedEnd t i right_ ∧ t.reg 135=next ∧ t.reg 138=s.reg 138 ∧ t.reg 139=reuseBit next ∧
      Record t.heap (t.reg 134) (s.reg 134) (s.reg 135) p left right_ := by
  obtain ⟨u,first,k,row⟩ := push_runs s ptr point red blue
  obtain ⟨t,tail,h,end_,r,head_,low,next_,keep⟩ := onward_exec (ready.post k)
    ((k.regs _ (by decide)).trans ptr) (k.growth.read link)
  have run := Routine.seq_runs 5 first (onward.sound 5 tail).1
  have size := k.peak
  have cost : onward.cost≤11 := by decide
  refine ⟨t,run.mono (by omega) (by omega),h ▸ k.growth,
    fun j lt => (keep _ lt).trans (k.regs _ (by omega)),end_,head_,low.trans (k.regs _ (by decide)),next_,?_⟩
  rw [h,r]
  exact row

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
