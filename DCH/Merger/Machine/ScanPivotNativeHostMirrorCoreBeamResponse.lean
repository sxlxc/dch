module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamRoot
import Mathlib.Tactic

/-! Pay the complete resumed probe on a selected pair with the exact historical cell's expense. If either endpoint was lost the same program returns the forced split signal. -/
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

local notation "win_" => sharpWindows X (discretize T G)
local notation "ev_" => PhaseEvent X T G
local notation "result_" => StoredBand X T G
variable {events : List (PhaseEvent X T G)} {result : List (StoredBand X T G)}
  {calls : ℕ} {st ed : SiteEnd X T G}

variable {expense : Expenses}
local notation "route_" => (Direct.Junction.evaluate s.heap (some oldL.right) (some oldR.left))

inductive Response (h : Storage) (loc : Point→ℕ) (xs : List ℕ) (ix : Ordinary.Index)
    (ps : PayloadState X) {oldL oldR : old_} :
    Former oldL T (discretize T G) G → Former oldR T (discretize T G) G →
    List (SiteBand X T G) → Mem → ℕ → ℕ → Prop
  | retained {c d : ray_} {ep eq events result calls t n due}
      (log : RecordedEvents win_ (.selected c) (.selected d) ps events)
      (call : PayloadQuery ps (.selected c) (.selected d)) (root : RootOf log result calls call)
      (reply : Driver.Reply h loc xs (Direct.Junction.evaluate h (some oldL.right) (some oldR.left))
        ix call t n due) :
      Response h loc xs ix ps (.retains c ep) (.retains d eq) ((result.map StoredBand.band).map .ordinary) t n due
  | reopened {a : Former oldL T (discretize T G) G} {b : Former oldR T (discretize T G) G}
      {v : initial_} {F J t n due} (inv : a.red=none ∨ b.blue=none)
      (o : StoredOpening a b ps) (cl : Classification (ps.rows.get o.i o.bound) v)
      (l : PayloadInitial win_ a.endpoint v (ps.rows.left (o.i+1) o.bound) F)
      (r : PayloadInitial win_ v b.endpoint (ps.rows.right (o.i+1) o.bound) J)
      (reply : Opening h xs (Direct.Junction.evaluate h (some oldL.right) (some oldR.left))
        ix o t n due) :
      Response h loc xs ix ps a b (F++J) t n due

theorem CellAt.answer
    (cell : CellAt s.heap xs addr (s.reg 60) cellL_ cellR_ tip (s.reg 134))
    (mem : Direct.Junction.Memory s.heap loc tab xs)
    (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (ready : Loaded ys_ ix spent (numericToken saved.saved))
    (state : Driver.At s ys_ ix.finger)
    {run : ResumeRun win_ saved.saved a₁ b₁ bands} (paid : ResumeExpenses win_ saved.saved run expense) :
    ∃t n due,ask.Runs s t (1000*n+29) s.size ∧ t.heap=s.heap ∧
      (∀j : Reg,j.val<135 → t.reg j=s.reg j) ∧ Response s.heap loc ys_ ix saved.saved a₁ b₁ bands t n due ∧
      1000*n+29+due≤deposit_+20000000*expense.rounds+29 := by
  cases paid with
  | retained c d ep eq run es log ord output =>
    have less : (SiteEnd.selected c).point.1<(SiteEnd.selected d).point.1 := by
      change c.origin.1<d.origin.1
      rw [←ep,←eq]
      exact saved.valid.2.1.1
    obtain ⟨call,root⟩ := root_of output.output less
    obtain ⟨t,n,due,work,h,k,reply,bill⟩ := cell.resume mem null zero ready state call
    have le := root.2.1
    exact ⟨t,n,due,work,h,k,.retained log call root reply,by dsimp;omega⟩
  | reopened inv o v cl l r _ _ =>
    obtain ⟨t,n,due,work,h,k,reply,bill⟩ := cell.lost mem null zero ready state o
    exact ⟨t,n,due,work,h,k,.reopened inv o cl l r reply,by dsimp only [Expenses.reopen,Expenses.join];omega⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
