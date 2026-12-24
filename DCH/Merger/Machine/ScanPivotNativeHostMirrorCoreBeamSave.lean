module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamCertificate
import Mathlib.Tactic

/-! The successful shot publishes its homogeneous sample, the incident edge and the selected ray's source in a single fresh row. This is the exact optional-parameter format consumed by the color probes. -/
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

def prepareSave : Code := .seq (assign (.copy 146 147)) <|
  .seq (assign (.copy 145 146)) (assign (.copy 144 148))

def save : Routine R F := .seq 5 (prepareSave.code 5) framePush

structure ShotFrame (s t : Mem) : Prop where
  growth : Grows s.heap t.heap
  regs : ∀j : Reg,j.val<143 → t.reg j=s.reg j
  peak : t.size≤s.size+1

theorem save_runs (s : Mem) (out : Output s p 159 160 161) :
    ∃t,save.Runs s t 25 (s.size+1) ∧ ShotFrame s t ∧ t.size=s.size+1 ∧
      (∃r : Descriptor t.heap (t.reg 149) (s.reg 149) (s.reg 145) (s.reg 146) (s.reg 144) p,
        r.id∉s.heap.keys) ∧ exitSample t.heap (t.reg 149) (some p) := by
  let u := ((s.put 147 (s.reg 146)).put 146 (s.reg 145)).put 148 (s.reg 144)
  have exec : prepareSave.exec s=some u := rfl
  have point : Output u p 159 160 161 := ⟨out.values,out.correct,out.x,out.y,out.scale⟩
  obtain ⟨t,tail,size,g,⟨desc,fresh⟩,regs⟩ := push_frame u point
  have run := Routine.seq_runs 5 (prepareSave.sound 5 exec).1 tail
  refine ⟨t,run.mono (by decide) (by change max s.size (s.size+1)≤_;omega),
    ⟨g,?_,size.le⟩,size,⟨desc,fresh⟩,desc.id,desc.port,desc.sample⟩
  intro j lt
  rw [regs j (by rintro rfl; revert lt;decide) (by rintro rfl; revert lt;decide)]
  have a : j≠147 := by rintro rfl; revert lt;decide
  have b : j≠146 := by rintro rfl; revert lt;decide
  have c : j≠148 := by rintro rfl; revert lt;decide
  simp [u,Store.put,a,b,c]

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
