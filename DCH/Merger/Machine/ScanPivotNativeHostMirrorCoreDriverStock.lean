module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverShift
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSession
public import DCH.Merger.Machine.ScanPivotDynamicBoot
import Mathlib.Tactic

/-! Thread the station builder through one ordered stream of creation headers. -/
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


open EqualityIndex.Pivot.Shared.Incremental
variable {rays : prior_ → Word × Word} {batch : List prior_} {fee peak remaining seed : ℕ}

/-- The directional sweep emits one station handle, a crossing bit
and two sample ports per site. -/
structure Entry where
  index : ℕ
  border : Bool
  red : Word
  blue : Word

def entry (addr : prior_→ℕ) (rays : prior_→Word × Word) (a : prior_) : Entry :=
  ⟨addr a,(Historical.signal a).crossing,(rays a).1,(rays a).2⟩

def pairCall (h : Storage) (a b : Entry) : Mem :=
  ⟨fun j => if j=136 then .ptr a.index else if j=135 then .ptr b.index else
    if j=148 then a.red else if j=149 then b.blue else if j=19 then .scalar 0 else .nil,h⟩

/-- Advance by one header. An equality does not carry a suspended
selected-pair search. A selected pair reads two adjacent headers and
runs the physical station builder. -/
inductive Fill : Storage → List Entry → Storage → ℕ → ℕ → Prop
  | stop (h : Storage) (a : Entry) : Fill h [a] h 1 h.keys.card
  | skip {a b : Entry} {rest h k m n}
      (border : a.border=true ∨ b.border=true)
      (tail : Fill h (b::rest) k m n) : Fill h (a::b::rest) k (m+4) n
  | put {a b : Entry} {rest h k m n xs t f p r}
      (live : a.border=false ∧ b.border=false)
      (build : Stage xs (pairCall h a b) t f p r)
      (tail : Fill t.heap (b::rest) k m n) : Fill h (a::b::rest) k (f+12+m) (max p n)

structure Supply (h : Storage) (xs : List ℕ) (addr : prior_→ℕ) (rays : prior_→Word × Word)
    (batch : List prior_) : Prop where
  unique : (batch.map addr).Nodup
  clear : ∀u∈batch,addr u∉xs
  given : ∀c : old_,.selected c∈batch →
    Anchored h (addr (.selected c)) xs c ∧
    exitSample h (rays (.selected c)).1 (some c.right) ∧
    exitSample h (rays (.selected c)).2 (some c.left)

theorem Supply.tail {rays : SiteEnd X V G → Word × Word} {batch : List (SiteEnd X V G)} (v : Supply h xs addr rays (l::batch)) : Supply h xs addr rays batch :=
  ⟨(List.nodup_cons.mp v.unique).2,fun u m => v.clear u (List.mem_cons_of_mem _ m),
    fun c m => v.given c (List.mem_cons_of_mem _ m)⟩

theorem Supply.ports {rays : SiteEnd X V G → Word × Word} {batch : List (SiteEnd X V G)} (v : Supply h xs addr rays (lc_::rc_::batch)) :
    Found (pairCall h (entry addr rays lc_) (entry addr rays rc_)) (addr lc_) (addr rc_) oldL oldR :=
  ⟨rfl,rfl,(v.given _ List.mem_cons_self).2.1,(v.tail.given _ List.mem_cons_self).2.2,rfl,rfl⟩

/-- Each installed cell is backed by its own physical search record. -/
inductive Stock (h : Storage) (xs : List ℕ) (addr : prior_→ℕ) (tab : CandidateTable X) :
    {p q : prior_} → Sites tab p q → ℕ → Prop
  | stop (p : prior_) : Stock h xs addr tab (.done p) 0
  | skip {p q r : prior_} {cell : Historical.Cell tab p q} {tail : Sites tab q r} {n}
      (border : (Historical.signal p).crossing=true ∨ (Historical.signal q).crossing=true)
      (rest : Stock h xs addr tab tail n) : Stock h xs addr tab (.step cell tail) n
  | save {a b : old_} {r : prior_} {arc : Archived tab (.selected a) (.selected b)}
      {sound width base_ ix spent n} {tail : Sites tab (.selected b) r}
      (head : Driver.Resident h base_ (segmentOf xs arc.saved.rows) (addr (.selected a))
        (.selected a) (.selected b) arc.saved ix spent)
      (rest : Stock h xs addr tab tail n) :
      Stock h xs addr tab (.step (.forward _ _ arc sound width) tail)
        (1000*Ordinary.credit ix spent (numericToken arc.saved)+n)

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
