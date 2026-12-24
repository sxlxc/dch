module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverPackage
import Mathlib.Tactic

/-! Prove the linear sweep producing the concrete pair of sample ports at every selected station. -/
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

private theorem prepend_supply (supply : Supply h xs addr rays batch)
    (head_ : Linked h xs addr (l::batch))
    {red blue : Word}
    (first : ∀c : old_,SiteEnd.selected c=l →
      exitSample h red (some c.right) ∧ exitSample h blue (some c.left)) :
    let new_ := Function.update rays l (red,blue)
    Supply h xs addr new_ (l::batch) ∧
      (l::batch).map (entry addr new_)=
        ⟨addr l,(Historical.signal l).crossing,red,blue⟩::batch.map (entry addr rays) := by
  have other (u) (m : u∈batch) : u≠l := by
    rintro rfl
    exact (List.nodup_cons.mp head_.unique).1 (List.mem_map_of_mem m)
  refine ⟨⟨head_.unique,head_.clear,?_⟩,?_⟩
  · intro c at_
    rcases List.mem_cons.mp at_ with e|mem
    · refine ⟨head_.known _ (List.mem_cons.mpr (.inl e)),?_⟩
      rw [e,Function.update_self]
      exact first c e
    rw [Function.update_of_ne (other _ mem)]
    exact supply.given c mem
  simp only [List.map_cons]
  apply congrArg₂ List.cons
  · simp [entry]
  apply List.map_congr_left
  intro u m
  simp only [entry,Function.update_of_ne (other _ m)]

theorem Linked.package (v : Linked h xs addr batch) :
    ∃k rays fee,Package h (batch.map (selection addr)) k (batch.map (entry addr rays)) fee ∧
      Grows h k ∧ Supply k xs addr rays batch ∧
      fee≤66*batch.length+1 ∧ k.keys.card≤h.keys.card+2*batch.length := by
  induction batch generalizing h with
  | nil =>
    exact ⟨_,fun _ => (.nil,.nil),_,.nil _,.refl _,⟨v.unique,v.clear,by simp⟩,by simp,by simp⟩
  | cons u batch ih =>
    have keep {j} (g : Grows h j) : Linked j xs addr (u::batch) :=
      ⟨v.unique,v.clear,fun _ m => (v.known _ m).grows g⟩
    cases u with
    | equality e =>
      obtain ⟨k,rays,cost,run,g,sup,time,space⟩ := ih (v.shorten (.refl _))
      obtain ⟨out,eq⟩ := prepend_supply sup (keep g) (red:=.nil) (blue:=.nil) (by intros;contradiction)
      refine ⟨k,_,cost+8,?_,g,out,?_,?_⟩
      · rw [eq]
        exact .boundary _ run
      · rw [List.length_cons];omega
      rw [List.length_cons];omega
    | selected c =>
      obtain ⟨a,red,g₁,sz₁,left⟩ := component_save h c.right
      obtain ⟨b,blue,g₂,sz₂,right⟩ := component_save a.heap c.left
      obtain ⟨k,rays,cost,run,g,sup,time,space⟩ := ih (v.shorten (g₁.trans g₂))
      obtain ⟨out,eq⟩ := prepend_supply sup (keep (g₁.trans (g₂.trans g)))
        (red:=a.reg 149) (blue:=b.reg 149)
        (by intro z same;cases same;exact ⟨exit_grows (g₂.trans g) left,exit_grows g right⟩)
      refine ⟨k,_,cost+66,?_,g₁.trans (g₂.trans g),out,?_,?_⟩
      · rw [eq]
        exact .pair _ (.ofCertificate c) red blue run
      · rw [List.length_cons];omega
      rw [List.length_cons]
      unfold Store.size at sz₁ sz₂
      omega

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
