module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverResident
import Mathlib.Tactic

/-! Relate the executed pause and its archived credit to the creation sweep. -/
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

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Historical Ordinary
variable {T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd X T G}
  {ps : PayloadState X} {call : PayloadQuery ps p q} {ix : Ordinary.Index}
  {spent : ℕ} {old : Ptr → Bool × Bool} {s t : Mem}

variable {root cursor : Word} {base : Finset ℕ} {fee node : ℕ}



open EqualityIndex.Pivot.Shared.Incremental
variable {l r : PointCertificate X T G} {table : CandidateTable X}
  {arc : Archived table (.selected l) (.selected r)}
local notation "initial_" => (Ordinary.close (Ordinary.startIndex xs))

/-- The return values of the two construction primitives. The feed
returns a scalar count while the node emitter returns the root. -/
def deliver (s : Mem) (k : Storage) (root : Word) (count : ℝ) : Mem :=
  (mountRoot s k root).put 132 (.scalar count)

theorem Install.selected (i : Install h xs k initial_ root fee)
    (win : Direct.Junction.Window h loc arc.saved.rows xs)
    (init : Initial arc m) (ex : Physical.Extends k s.heap) (port : s.reg 140=root)
    (args : InputsAt s xs (some l.right) (some r.left)) (arg : s.reg 136=.ptr node)
    (live : node∈h.keys) (count : s.reg 132=.scalar xs.length) :
    ∃t out n u,seedStation.Runs s t (1000*n+24) (s.size+1) ∧
      Placed s.heap t.heap node ∧
      Resident t.heap h.keys xs node (.selected l) (.selected r) arc.saved out u ∧
      Ordinary.Start s.heap loc xs arc (.ordinary out) n (credit out u (numericToken arc.saved)) ∧
      (∀j : Reg,j.val<132 → t.reg j=s.reg j) ∧
      1000*n+24+1000*credit out u (numericToken arc.saved)≤
        1000*Dynamic.bank (Ordinary.startIndex xs)+20000000*m+24 := by
  cases init with
  | edge border => simp [Historical.signal] at border
  | pause f v eq =>
    obtain ⟨now,before,paid⟩ := i.valid win ex
    obtain ⟨t,out,n,u,run,ch,res,walk,kept,cost⟩ :=
      i.seed (s:=s) (p:=.selected l) (q:=.selected r) win ex port args arg live count v
    have loaded := res.loaded
    have stop := Ordinary.Stop.ordinary (loc:=loc) before (Ordinary.all_marks _ now.length) walk loaded
    rw [paid] at stop
    have start : Ordinary.Start s.heap loc xs arc (.ordinary out) n (credit out u (numericToken v.saved)) :=
      .paused v eq stop
    refine ⟨t,out,n,u,run,ch,?_,?_,kept,?_⟩
    · rw [eq];exact res
    · rw [eq];exact start
    rw [congrArg numericToken eq]
    exact cost

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
