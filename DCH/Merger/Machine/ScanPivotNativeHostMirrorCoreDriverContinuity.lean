module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverStock
import Mathlib.Tactic

/-! Frame all other selected stations and the remaining input to the sweep on each store. -/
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
variable {rays : (SiteEnd X V G) → Word × Word} {batch : List (SiteEnd X V G)} {fee peak remaining seed : ℕ}

theorem widen_frame {b : Finset ℕ} (sub : base⊆b)
    (fr : Driver.SweepFrame base h k i) : Driver.SweepFrame b h k i :=
  ⟨fun j live off => fr.private_ j live (fun hit => off (sub hit)),fr.slot,fr.sample⟩

/-- Installation protects the entire book during later writes outside
its stations and private rows. -/
def Durable (ground : Finset ℕ) (h : Storage) (xs : List ℕ) (addr : prior_→ℕ)
    (tab : CandidateTable X) {p q : prior_} (sites : Sites tab p q) (n : ℕ) :=
  ∀k : Storage,(∀c : old_,.selected c∈p::sites.records →
    Driver.SweepFrame ground h k (addr (.selected c))) → Stock k xs addr tab sites n

theorem Durable.current (v : Durable base h xs addr tab sites remaining) :
    Stock h xs addr tab sites remaining :=
  v _ fun _ _ => .extend (Physical.Extends.refl _)

theorem Durable.shrink {b : Finset ℕ} (v : Durable base h xs addr tab sites remaining) (sub : b⊆base) :
    Durable b h xs addr tab sites remaining :=
  fun k fr => v k fun c m => widen_frame sub (fr c m)

structure PassFrame (addr : prior_→ℕ) (batch : List prior_) (h k : Storage) : Prop where
  keep : h.keys⊆k.keys
  safe : ∀(b : Finset ℕ) (i : ℕ),
    (∀c : old_,.selected c∈batch → addr (.selected c)∈b) →
    i∉batch.map addr → Driver.SweepFrame b h k i
  source : ∀{X₁ : Finset Point} {t : CandidateTable X₁} {loc ys},(∀u∈batch,addr u∉ys) →
    Direct.Junction.Memory h loc t ys → Direct.Junction.Memory k loc t ys
  fields : ∀i (f : Fin 9),f≠1 → f.val≤5 → ∀w,read h i f=some w → read k i f=some w

theorem PassFrame.refl (h : Storage) : PassFrame addr batch h h :=
  ⟨Finset.Subset.refl _,fun _ _ _ _ => .extend (Physical.Extends.refl _),fun _ => id,fun _ _ _ _ _ r => r⟩

theorem PassFrame.skip (ch : PassFrame addr batch h k) : PassFrame addr (l::batch) h k :=
  ⟨ch.keep,fun b i m off => ch.safe b i (fun c mc => m c (List.mem_cons_of_mem _ mc))
    (fun mem => off (List.mem_cons_of_mem _ mem)),
    fun free => ch.source (fun u m => free u (List.mem_cons_of_mem _ m)),ch.fields⟩

variable {middle final_ : Storage}

theorem PassFrame.prepend (first : Physical.Extends h middle)
    (ptr : ∃a,read h (addr lc_) 0=some (.ptr a))
    (put : Driver.Placed middle k (addr lc_)) (rest : PassFrame addr batch k final_) :
    PassFrame addr (lc_::batch) h final_ := by
  refine ⟨first.keys.trans (put.keep.trans rest.keep),?_,?_,?_⟩
  case refine_3 =>
    intro i f ne small w r
    apply rest.fields _ _ ne small
    have a := SourceSplice.Extends.read first r
    have off : f≠1 ∧ f≠6 ∧ f≠7 ∧ f≠8 := by revert small ne;fin_cases f <;> decide
    exact (put.frame _ (SharedHandle.Retained.read_live a) f (.inr off)).trans a
  case refine_2 =>
    intro Y t loc ys away mem
    obtain ⟨i,link⟩ := ptr
    have g := Driver.grow first
    have ch : Shift middle k (addr lc_) := ⟨⟨i,g.read link⟩,put.frame⟩
    exact rest.source (fun u m => away _ (List.mem_cons_of_mem _ m))
      (ch.memory (away _ List.mem_cons_self) (memory_grows mem g))
  intro b i m off
  simp only [List.map_cons,List.mem_cons,not_or] at off
  exact (Driver.SweepFrame.extend first).trans
    ((Driver.SweepFrame.placed put (m _ List.mem_cons_self) off.1).trans
      (rest.safe _ _ (fun c mc => m c (List.mem_cons_of_mem _ mc)) off.2))

theorem Supply.live (v : Supply h xs addr rays batch) (c : old_) (m : SiteEnd.selected c∈batch) :
    addr (.selected c)∈h.keys := by
  obtain ⟨_,_,link,_⟩ := (v.given _ m).1
  exact SharedHandle.Retained.read_live link

theorem Supply.progresses (v : Supply h xs addr rays (lc_::batch))
    (mem : Direct.Junction.Memory h loc tab xs)
    (first : Physical.Extends h middle) (put : Driver.Placed middle k (addr lc_)) :
    Supply k xs addr rays batch ∧ Direct.Junction.Memory k loc tab xs := by
  have g := Driver.grow first
  obtain ⟨a,_,link,_⟩ := (v.given _ List.mem_cons_self).1
  have change : Shift middle k (addr lc_) := ⟨⟨a,g.read link⟩,put.frame⟩
  have away := v.clear _ List.mem_cons_self
  refine ⟨⟨v.tail.unique,v.tail.clear,?_⟩,change.memory away (memory_grows mem g)⟩
  intro c m
  obtain ⟨at_,red,blue⟩ := v.tail.given _ m
  obtain ⟨j,hit,ptr,row⟩ := at_.grows g
  exact ⟨⟨j,hit,change.read_ ptr (.inr (by decide)),change.decode_ (fun e => away (e ▸ hit)) row⟩,
    put.exits (exit_grows g red),put.exits (exit_grows g blue)⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
