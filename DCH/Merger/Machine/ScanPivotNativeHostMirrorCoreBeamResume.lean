module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamCell
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverReply
public import DCH.Merger.Machine.ScanPivotDynamicReopen
import Mathlib.Tactic

/-! Resume a resident splitter using the actual prior payload state. Both previous colors follow from its archived normal cell. Current colors are read from the two freshly computed physical ray samples. -/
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

open Direct.Junction OracleArray
variable {xs ys : List ℕ} {sl : Slice (SiteInput X)} {k : Storage}

variable {oldL oldR : PointCertificate X V G}
variable {a₁ : Former oldL T (discretize T G) G} {b₁ : Former oldR T (discretize T G) G}

open OracleArray.ProbeTree OracleArray.ProbeTree.Junction Direct.Junction.Ordinary
variable {ix : Ordinary.Index} {spent : ℕ} {nowL nowR : PointCertificate X T G}
variable {sameL : oldL.origin=nowL.origin} {sameR : oldR.origin=nowR.origin}
local notation "lc_" => SiteEnd.selected oldL
local notation "rc_" => SiteEnd.selected oldR
local notation "cellL_" => Updated.selected oldL a₁
local notation "cellR_" => Updated.selected oldR b₁
variable {saved : Archived tab (.selected oldL) (.selected oldR)}
local notation "ys_" => (segmentOf xs saved.saved.rows)
local notation "before_" => (Direct.Junction.evaluate s.heap (some oldL.right) (some oldR.left))
local notation "deposit_" => (1000*Ordinary.credit ix spent (numericToken saved.saved))

def ask : Routine R F := .seq 5 (player.code 5) Driver.query

theorem CellAt.resume
    (cell : CellAt s.heap xs addr (s.reg 60)
      (.selected oldL (.retains nowL sameL)) (.selected oldR (.retains nowR sameR)) tip (s.reg 134))
    (mem : Direct.Junction.Memory s.heap loc tab xs)
    (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (ready : Loaded ys_ ix spent (numericToken saved.saved))
    (state : Driver.At s ys_ ix.finger)
    (call : PayloadQuery saved.saved (.selected nowL) (.selected nowR)) :
    ∃t n due,ask.Runs s t (1000*n+29) s.size ∧ t.heap=s.heap ∧
      (∀j : Reg,j.val<135 → t.reg j=s.reg j) ∧
      Driver.Reply s.heap loc ys_ before_ ix call t n due ∧
      1000*n+29+due≤deposit_+20000000*call.answer.2+29 := by
  obtain ⟨u,setup,prep,window⟩ := cell.prepared saved mem null zero
  have prior : Marks saved.saved.rows.size (Direct.Junction.row ys_) before_ saved.saved.old := by
    rw [←prep.heap]
    exact window.marks saved.valid.2.2.1
  obtain ⟨t,n,due,scan,frame,ans,bill⟩ := Driver.response (p:=.selected nowL) (q:=.selected nowR) window ready prior prep.args (prep.state state) call
  have all_ := Routine.seq_runs 5 setup scan
  have sz : u.size=s.size := congrArg (fun h => h.keys.card) prep.heap
  rw [prep.heap] at ans
  refine ⟨t,n,due,all_.mono (by omega) (by omega),frame.heap.trans prep.heap,?_,ans,by omega⟩
  intro j lt
  have ne (m : Reg) (hi : 135≤m.val) : j≠m := fun eq => (lt.trans_le hi).ne (congrArg Fin.val eq)
  exact (frame.regs _ (.inl (by omega))).trans (prep.regs _
    (by simp [ne 135 (by decide),ne 136 (by decide),ne 137 (by decide),ne 138 (by decide),ne 142 (by decide),
      ne 148 (by decide),ne 149 (by decide)]))

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
