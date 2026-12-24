module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverStage
import Mathlib.Tactic

/-! Show directly from the pointer and coordinate tags that station updates preserve the source table. -/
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


/-- The only destructive writes are in the new left station. Its
source link rules out coincidence with any coordinate base. -/
structure Shift (h k : Storage) (node : ℕ) : Prop where
  ptr : ∃a,read h node 0=some (.ptr a)
  same : ∀i∈h.keys,∀f,i≠node ∨ (f≠1 ∧ f≠6 ∧ f≠7 ∧ f≠8) → read k i f=read h i f

theorem Shift.read_ (ch : Shift h k node) {f a} (r : read h i f=some a)
    (ok : i≠node ∨ (f≠1 ∧ f≠6 ∧ f≠7 ∧ f≠8)) : read k i f=some a :=
  (ch.same _ (SharedHandle.Retained.read_live r) _ ok).trans r

theorem Shift.payload (ch : Shift h k node) (data : payloadAt h i=some p) : payloadAt k i=some p := by
  obtain ⟨a,ptr,base⟩ := has_payload data
  refine payload_at (x:=⟨i,a,p⟩) ⟨ch.read_ ptr (.inr (by decide)),base_copy base ?_⟩
  intro f _
  obtain ⟨_,live,x,_⟩ := base
  have off : a≠node := by
    rintro rfl
    obtain ⟨b,ref_⟩ := ch.ptr
    simp [FingerTree.Code.read,live,x] at ref_
  exact ch.same _ (Finmap.mem_of_lookup_eq_some live) _ (.inl off)

theorem Shift.flank (ch : Shift h k node) (off : i≠node) (data : payloadAt h i=some p)
    (side : edge h i right adj) :
    Direct.CandidateRead.flank k (.ptr i) (field right)=some (p,adj) := by
  have key := ch.payload data
  cases adj with
  | none =>
    have empty : read k i (field right)=some .nil := ch.read_ side (.inl off)
    simp [Direct.CandidateRead.flank,key,empty]
  | some v =>
    obtain ⟨j,r,point⟩ := side
    simp [Direct.CandidateRead.flank,key,ch.read_ r (.inl off),ch.payload point]

theorem Shift.decode_ (ch : Shift h k node) (off : i≠node) {value} (data : decode h i=some value) :
    decode k i=some value := by
  obtain ⟨p,l,r,key,low,high,rfl⟩ := Shadow.unpack data
  have left : Direct.CandidateRead.flank k (.ptr i) 8=some (p,l) := ch.flank off key low
  have right : Direct.CandidateRead.flank k (.ptr i) 1=some (p,r) := ch.flank off key high
  simp [Direct.Junction.decode,left,right]

theorem Shift.links (ch : Shift h k node) {f : Fin 9} {stop} (off : node∉xs)
    (path : Links h f xs stop) : Links k f xs stop := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    simp only [List.mem_cons,not_or] at off
    exact ⟨ch.read_ path.1 (.inl (Ne.symm off.1)),ih off.2 path.2⟩

theorem Shift.memory (ch : Shift h k node) (off : node∉xs)
    (mem : Direct.Junction.Memory h loc tab xs) : Direct.Junction.Memory k loc tab xs := by
  obtain ⟨⟨nd,⟨a,left⟩,⟨b,right⟩⟩,labels,names⟩ := mem
  refine ⟨⟨nd,⟨a,ch.links off left⟩,⟨b,ch.links (by simpa using off) right⟩⟩,Eq.trans ?_ labels,Eq.trans ?_ names⟩
  · apply List.map_congr_left
    intro i m
    have hit : decode h i∈xs.map (decode h) := List.mem_map_of_mem m
    rw [labels] at hit
    obtain ⟨v,_,key⟩ := List.mem_map.mp hit
    exact (ch.decode_ (fun e => off (e ▸ m)) key.symm).trans key
  apply List.map_congr_left
  intro i m
  have hit : read h i 2∈xs.map (fun j => read h j 2) := List.mem_map_of_mem m
  rw [names] at hit
  obtain ⟨v,_,key⟩ := List.mem_map.mp hit
  exact (ch.read_ key.symm (.inr (by decide))).trans key

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
