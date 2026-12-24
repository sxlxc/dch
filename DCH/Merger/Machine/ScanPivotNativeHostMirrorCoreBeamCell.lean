module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamLoad
import Mathlib.Tactic

/-! Every refreshed cell has its own predecessor pointer, descriptor and endpoint evidence. A selected pair determines its old splitter window and both current color arguments, including a newly inverted endpoint. -/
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

variable {root head_ : Word}

def Link (h : Storage) (xs : List ℕ) (addr : prior_→ℕ) (l : prior_) :=
  ∀c,l=.selected c → Anchored h (addr l) xs c

structure CellAt (h : Storage) (xs : List ℕ) (addr : prior_→ℕ) (root : Word)
    {l m : prior_} (a : edited_ l) (b : edited_ m) (tip top : Word) : Prop where
  left : Link h xs addr l
  right : Link h xs addr m
  data : ∃front prev low high p,
    Nonempty (Descriptor h front prev low high (.ptr (addr m)) p) ∧
    Record h top tip front p a.current b.current ∧ LeftAt h root prev (addr l)

inductive Survey (h : Storage) (xs : List ℕ) (node : prior_→ℕ) (tab : CandidateTable X) (root : Word) :
    {p q : prior_} → (s : Sites tab p q) → edited_ p → List (SiteBand X T G) → Word → Word → Prop
  | done (p : prior_) (a : edited_ p) (tip) :
      Survey h xs node tab root (.done p) a [] tip tip
  | step {p q r : prior_} {cell : Historical.Cell tab p q} {tail : Sites tab q r}
      {a : edited_ p} {b : edited_ q} {front back tip middle last}
      (head : Historical.Step (sharpWindows X (discretize T G)) cell a b front)
      (here : CellAt h xs node root a b tip middle)
      (rest : Survey h xs node tab root tail b back middle last) :
      Survey h xs node tab root (.step cell tail) a (front++back) tip last

theorem Refreshed.survey
    (ref_ : Refreshed h loc addr tab sites a₀ arr bands base low high prev front tip head_)
    (links : ∀p∈l::sites.records,Link h xs addr p) (left : LeftAt h root prev (addr l)) :
    Survey h xs addr tab root sites a₀ bands tip head_ := by
  induction ref_ with
  | done => exact .done ..
  | step _ _ data _ _ _ head shots _ ih =>
    exact .step head ⟨links _ List.mem_cons_self,links _ (.tail _ List.mem_cons_self),
      ⟨_,_,_,_,_,⟨data⟩,shots,left⟩⟩ (ih (fun _ m => links _ (.tail _ m)) (.inr ⟨_,data.port,data.guard⟩))

local notation "lc_" => SiteEnd.selected oldL
local notation "rc_" => SiteEnd.selected oldR

theorem CellAt.prepared (cell : CellAt s.heap xs addr (s.reg 60)
      (.selected oldL a₁) (.selected oldR b₁) tip (s.reg 134))
    (old : Archived tab lc_ rc_) (mem : Direct.Junction.Memory s.heap loc tab xs)
    (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let ys := segmentOf xs old.saved.rows
    ∃t,(player.code 5).Runs s t 24 s.size ∧
      Preparing s t (addr lc_) (addr rc_) ys a₁.red b₁.blue ∧
      Direct.Junction.Window t.heap loc old.saved.rows ys := by
  obtain ⟨front,prev,low,high,p,⟨data⟩,record,left⟩ := cell.data
  exact player_runs s data record left null zero mem (cell.left _ rfl) (cell.right _ rfl)
    old.valid.1 old.valid.2.1.1.le old.frame.backing

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
