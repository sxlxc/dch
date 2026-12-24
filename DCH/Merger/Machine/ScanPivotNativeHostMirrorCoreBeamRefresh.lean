module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamSave
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReusePass
import Mathlib.Tactic

/-! Dispatch each physical site by its classification word. When a selected vertex survives, follow its stationary shell link, shoot along the incident edge stream and publish a new sample. Other endpoints have an empty shadow. -/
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

def render (dir : Bool) : Routine R F :=
  .seq 5 ((load 144 0 144).code 5) (.seq 5 (castRay dir) save)

def clear : Routine R F := (assign (.clear 149)).code 5

def refresh (dir : Bool) : Routine R F :=
  .branch (.less 142 147) (render dir) clear

def color (dir : Bool) : initial_ → Option Point
  | .fixed (.selected c) => some (SiteInput.exitPoint c dir)
  | _ => none

def SourceAt (h : Storage) (addr : ℕ) (c : ray_) :=
  ∃j,read h addr 0=some (.ptr j) ∧ Direct.Junction.decode h j=some (CandidateWindow.view (rayRow c))

structure Retained (h : Storage) (addr : ℕ) (lo hi : ℝ) (dir : Bool) (z : initial_) : Prop where
  prep : ∀c,z=.fixed (.selected c) → SourceAt h addr c
  inside : ∀c,z=.fixed (.selected c) → (SiteInput.exitPoint c dir).1∈Icc lo hi
  pos : z.point.1=column lo hi dir

structure Request (s : Mem) (addr : ℕ) (z : initial_) : Prop where
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0
  one : s.reg 142=.scalar 1
  status : s.reg 147=kind z
  station : s.reg 144=.ptr addr

theorem render_runs (req : Request s i (.fixed (.selected cert)))
    (th : Thread s.heap roof_ loc) (model : RoofSite X T (discretize T G) G lo hi)
    (station : Retained s.heap i lo hi dir (.fixed (.selected cert)))
    (cursor : AtRank roof_ loc (array.store.index (column lo hi dir)) (s.reg 145) next) :
    ∃t,(render dir).Runs s t (950*(closedColumns roof_ lo hi+4)) (s.size+1) ∧
      ShotFrame s t ∧ exitSample t.heap (t.reg 149) (some (SiteInput.exitPoint cert dir)) := by
  obtain ⟨j,link,decoded⟩ := station.prep cert rfl
  let u := s.put 144 (.ptr j)
  have ex : (load 144 0 144 : Code).exec s=some u := read_exec req.station link
  have input : Input u j := ⟨req.nil_,req.zero,by simp [u,Store.put]⟩
  obtain ⟨v,k,shot,frame,ans,_,_,bill⟩ := selected_runs input th model decoded (cert:=cert) rfl
    station.pos (station.inside _ rfl) cursor
  obtain ⟨out⟩ := ans.1
  obtain ⟨t,saved,post,_,_,value⟩ := save_runs v out
  have run := Routine.seq_runs 5 ((load 144 0 144 : Code).sound 5 ex).1 (Routine.seq_runs 5 shot saved)
  have size : v.size=s.size := congrArg (fun h => h.keys.card) frame.heap
  have low : (load 144 0 144 : Code).cost≤5 := by decide
  refine ⟨t,run.mono (by omega) (by rw [size,show u.size=s.size from rfl];omega),⟨?_,?_,?_⟩,value⟩
  · exact frame.heap ▸ post.growth
  · intro k lt
    have ne : k≠144 := by rintro rfl;revert lt;decide
    exact (post.regs _ lt).trans ((frame.regs _ (.inl lt)).trans (Function.update_of_ne ne ..))
  exact post.peak.trans (by omega)


theorem empty_runs (req : Request s i end_) (flag : s.reg 147=.scalar 0 ∨ s.reg 147=.scalar 1)
    (none_ : color dir end_=none) :
    ∃t,(refresh dir).Runs s t (1000*(closedColumns roof_ lo hi+4)) (s.size+1) ∧
      ShotFrame s t ∧ exitSample t.heap (t.reg 149) (color dir end_) := by
  have no : (Comparison.less 142 147).target s=some false := by
    rcases flag with eq|eq <;> norm_num [Comparison.target,req.one,eq]
  let t := s.put 149 .nil
  have ex : (assign (.clear 149) : Code).exec s=some t := rfl
  have off := Routine.branch_runs (P:=render dir) (Q:=clear) no ((assign (.clear 149) : Code).sound 5 ex).1
  have cost : (assign (.clear 149) : Code).cost≤5 := by decide
  rw [none_]
  refine ⟨t,off.mono (by omega) (by simp),⟨Grows.refl _,?_,Nat.le_succ _⟩,?_⟩
  · intro k lt
    have ne : k≠149 := by rintro rfl;revert lt;decide
    exact Function.update_of_ne ne ..
  simp [exitSample,t,Store.put]

theorem refresh_runs (req : Request s i end_)
    (th : Thread s.heap roof_ loc) (model : RoofSite X T (discretize T G) G lo hi)
    (station : Retained s.heap i lo hi dir end_)
    (cursor : AtRank roof_ loc (array.store.index (column lo hi dir)) (s.reg 145) next) :
    ∃t,(refresh dir).Runs s t (1000*(closedColumns roof_ lo hi+4)) (s.size+1) ∧
      ShotFrame s t ∧ exitSample t.heap (t.reg 149) (color dir end_) := by
  cases end_ with
  | inverted => exact empty_runs req (.inl req.status) rfl
  | fixed z =>
    cases z with
    | equality => exact empty_runs req (.inr req.status) rfl
    | selected c =>
      obtain ⟨t,success,frame,result⟩ := render_runs req th model station cursor
      have yes : (Comparison.less 142 147).target s=some true := by
        norm_num [Comparison.target,req.one,req.status,kind]
      have run := Routine.branch_runs (P:=render dir) (Q:=clear) yes success
      exact ⟨t,run.mono (by omega) (by omega),frame,result⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
