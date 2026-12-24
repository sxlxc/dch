module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamResume
import Mathlib.Tactic

/-! Loss of a selected ray forces a real search hit. The finite driver detects the hit on the retained payload state and the remaining retry, surgery and child credits stay charged to this same call. -/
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

open Dynamic OracleArray.ProbeTree.Replay
variable {ps : PayloadState X} {op : StoredOpening a₁ b₁ ps}

def Opening (h : Storage) (xs : List ℕ) (old : Ptr→Bool×Bool) (ix : Ordinary.Index)
    (o : StoredOpening a₁ b₁ ps) (t : Mem) (n due : ℕ) :=
  ∃out j b i,t.reg 141=.scalar (-1) ∧
    Retry ix.tree ps.rows.size old (Direct.Junction.evaluate h a₁.red b₁.blue) 1 i b ∧
    Dynamic.AtRank ix.tree ps.rows.size i out j ∧
    Invoke ix.tree ps.rows.size (Direct.Junction.source h xs) ix.finger old
      (Direct.Junction.evaluate h a₁.red b₁.blue) (.split out) (n+b+j) ∧
    out.Valid (xs.map Ptr.cell) (o.i+1) ∧ due=1000*(b+j+out.bank)

theorem reopening {old : Ptr→Bool×Bool} (win : Direct.Junction.Window s.heap loc ps.rows xs)
    (ready : Loaded xs ix spent (numericToken ps))
    (prev : Marks ps.rows.size (Direct.Junction.row xs) old ps.old)
    (args : Driver.InputsAt s xs a₁.red b₁.blue) (state : Driver.At s xs ix.finger)
    (o : StoredOpening a₁ b₁ ps) :
    ∃t n due,Driver.query.Runs s t (1000*n+4) s.size ∧ Driver.Same s t ∧
      Opening s.heap xs old ix o t n due ∧
      1000*n+4+due≤1000*Ordinary.credit ix spent (numericToken ps)+20000000*o.work+4 := by
  obtain ⟨seq,len,hist,res⟩ := ready
  obtain ⟨ans,k,run,spec⟩ := invoke (Ordinary.ordered seq len) win.mapping prev (win.marks o.bits)
    res hist o.history (ps.rows.oracle _ o.colors o.bits)
  have hit := reply_split (sl:=ps.rows) o.observed
  rw [hit] at spec
  rcases ans with finger|out
  · contradiction
  obtain ⟨ok,cost⟩ := spec
  rw [seq] at ok
  cases run with
  | split path find cut_ =>
    obtain ⟨t,run,same,signal⟩ := Driver.query_runs win path args state
    refine ⟨t,_,_,run,same,⟨out,_,_,_,signal,find,cut_,.split path find cut_,ok,rfl⟩,?_⟩
    rw [StoredOpening.work,clock]
    simp only [Ordinary.credit,numericToken]
    omega

theorem CellAt.lost
    (cell : CellAt s.heap xs addr (s.reg 60)
      cellL_ cellR_ tip (s.reg 134))
    (mem : Direct.Junction.Memory s.heap loc tab xs)
    (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (ready : Loaded ys_ ix spent (numericToken saved.saved))
    (state : Driver.At s ys_ ix.finger)
    (o : StoredOpening a₁ b₁ saved.saved) :
    ∃t n due,ask.Runs s t (1000*n+29) s.size ∧ t.heap=s.heap ∧
      (∀j : Reg,j.val<135 → t.reg j=s.reg j) ∧
      Opening s.heap ys_ before_ ix o t n due ∧
      1000*n+29+due≤deposit_+20000000*o.work+29 := by
  obtain ⟨u,setup,prep,window⟩ := cell.prepared saved mem null zero
  have prior : Marks saved.saved.rows.size (Direct.Junction.row ys_) before_ saved.saved.old := by
    rw [←prep.heap]
    exact window.marks saved.valid.2.2.1
  obtain ⟨t,n,due,scan,frame,ans,bill⟩ := reopening window ready prior prep.args (prep.state state) o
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
